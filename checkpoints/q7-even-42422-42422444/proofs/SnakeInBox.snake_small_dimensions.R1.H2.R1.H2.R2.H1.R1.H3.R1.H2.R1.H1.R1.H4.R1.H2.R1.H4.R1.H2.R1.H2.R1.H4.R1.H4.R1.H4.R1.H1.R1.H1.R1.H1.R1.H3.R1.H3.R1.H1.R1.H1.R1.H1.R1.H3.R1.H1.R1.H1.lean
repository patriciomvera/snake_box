import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s26002 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100061598367784) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 139646433312858) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040714443) (lf 16443228222) (lf 16040714443) (lf 16040714443)) (lf 3195149)) (node (node (lf 900799099506311300) (lf 9371981911925203976236) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 1103489670241091596) (lf 7449600047) (lf 7449600047)) (node (lf 8120901705) (lf 107761266884616) (lf 8120901705) (lf 8120901705)) (lf 3195211)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 1130491477735243802) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 12349341728) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506559)) (node (node (lf 18143888236565) (lf 139654083887216) (lf 18143888236565) (lf 18143888236565)) (node (lf 8486466157489772093574) (lf 1130496976098770982) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2007269) (lf 13556645962) (lf 2007269) (lf 2007269)) (lf 774704900767809564))) (node (node (node (lf 1204359) (lf 7114063912) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1103458883646619656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107586579) (lf 134703731048522) (lf 6107586579) (lf 6107586579)) (lf 3227927)) (node (node (lf 95118293049477) (lf 15435874356) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405331) (lf 1103469879568367636) (lf 3691405331) (lf 3691405331)) (node (lf 14832803997) (lf 792710505600253964) (lf 14832803997) (lf 14832803997)) (lf 3359067)) (node (node (lf 1237015) (lf 963870381855916086) (lf 1237015) (lf 1237015)) (node (lf 55531042021443) (lf 1130522264061280282) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826572574823) (lf 11006623780) (lf 69826572574823) (lf 69826572574823)) (lf 4295393287)) (node (node (lf 990878240020267148) (lf 1026937269984591936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119310502125705) (lf 1130500274902138922) (lf 119310502125705) (lf 119310502125705)) (lf 16712130743) (lf 1035913683047710748))) (node (node (node (lf 2483134469) (lf 1080990361923141672) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 134702523547656) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307415701) (lf 138003205570648) (lf 119311307415701) (lf 119311307415701)) (lf 3309863)) (node (node (lf 1695889) (lf 918844280247222324) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 134700107169812) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859683) (lf 891794095449096212) (lf 1859683) (lf 1859683)) (lf 3539301)) (node (node (lf 12416458903) (lf 15435874368) (lf 12416458903) (lf 12416458903)) (node (lf 125908377215173) (lf 1130512368859136032) (lf 125908377215173) (lf 125908377215173)) (node (lf 139654017630414) (lf 104465953439806) (lf 139654017630414) (lf 139654017630414)) (lf 13691347020)) (node (node (lf 12819095707) (lf 7896161336625625464904) (lf 12819095707) (lf 12819095707)) (node (lf 927853687049044106) (lf 1103489672657010736) (lf 927853687049044106) (lf 927853687049044106)) (lf 1121531563521802424) (lf 85767947288604))) (node (node (node (lf 188423) (lf 112161729380396) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 1130484879725854732) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804116066455) (lf 7305586267904576503816) (lf 135804116066455) (lf 135804116066455)) (lf 3424567)) (node (node (lf 5436088337) (lf 1080981565829988404) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 134702523662358) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 107762206408726) (lf 125909316706469) (lf 125909316706469)) (lf 3506547)) (node (node (lf 972865490509791368) (lf 139652204838996) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 56630151028807) (lf 138001058660388) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056437) (lf 891817186132803646) (lf 2056437) (lf 2056437)) (lf 963880280480464968)) (node (node (lf 11208532131) (lf 9150548947436481200212) (lf 11208532131) (lf 11208532131)) (node (lf 112713499443340) (lf 138002266783818) (lf 112713499443340) (lf 112713499443340)) (lf 3219847) (lf 1035922479140667432)))) (node (node (node (node (lf 155659) (lf 14362001448) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 8855473108646722584676) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436448841) (lf 134703328395332) (lf 5436448841) (lf 5436448841)) (lf 3162383)) (node (node (lf 352267) (lf 954863182198259764) (lf 352267) (lf 352267)) (node (lf 62126769446957) (lf 134699570298892) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564384969) (lf 108860778528776) (lf 14564384969) (lf 14564384969)) (lf 3490125)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 1130494776270176282) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 104464342564896) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85766202163207)) (node (node (lf 18143888187405) (lf 109957203165248) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 1130507971215212582) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147495) (lf 14496284760) (lf 8121147495) (lf 8121147495)) (lf 1026906483658653724))) (node (node (node (lf 1335435) (lf 954875276826345512) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 1103464381204840456) (lf 126455045701766) (lf 126455045701766)) (node (lf 14430134467) (lf 138002266046538) (lf 14430134467) (lf 14430134467)) (lf 3162395)) (node (node (lf 7526974222789667537028) (lf 17046683700) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187621) (lf 1103473178103300116) (lf 3557187621) (lf 3557187621)) (node (lf 6376087631) (lf 107761535320076) (lf 6376087631) (lf 6376087631)) (lf 3318163)) (node (node (lf 10256777044239291965446) (lf 1144014369366687798) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 55531042086981) (lf 1103472079396962336) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438324271) (lf 108862791794726) (lf 69826438324271) (lf 69826438324271)) (lf 136348502523956)) (node (node (lf 2214846487) (lf 1117010363385823296) (lf 2214846487) (lf 2214846487)) (node (lf 110514207752328) (lf 1130511270018580522) (lf 110514207752328) (lf 110514207752328)) (lf 16577781975) (lf 100066027552796))) (node (node (node (lf 9463472261) (lf 1144046255204073512) (lf 9463472261) (lf 9463472261)) (node (lf 11544125578) (lf 1130512367248523272) (lf 11544125578) (lf 11544125578)) (node (lf 9002984002601856041108) (lf 2007134) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195179)) (node (node (lf 1695879) (lf 1117002666804314164) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925142) (lf 16442884116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 9932767252) (lf 15504023779) (lf 15504023779)) (lf 3457383)) (node (node (lf 14564139159) (lf 17046683712) (lf 14564139159) (lf 14564139159)) (node (lf 117111747289221) (lf 137999447359520) (lf 117111747289221) (lf 117111747289221)) (node (lf 202317723713584) (lf 13154844740) (lf 202317723713584) (lf 202317723713584)) (lf 1138794)) (node (node (lf 4362346527) (lf 9150548940839411433544) (lf 4362346527) (lf 4362346527)) (node (lf 113263322349706) (lf 138000521101360) (lf 113263322349706) (lf 113263322349706)) (lf 2007261) (lf 1116978477548437532))) (node (node (node (lf 1237127) (lf 139649520484396) (lf 1237127) (lf 1237127)) (node (lf 96768634470540) (lf 1103469879031496716) (lf 96768634470540) (lf 96768634470540)) (node (lf 9076770979996205891734) (lf 7305631303900850290696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567)) (node (node (lf 11879456909) (lf 7114276916) (lf 11879456909) (lf 11879456909)) (node (lf 11732417495893667069982) (lf 1130511268676403222) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 134155788124324) (lf 10066984982) (lf 134155788124324) (lf 134155788124324)) (lf 3424633)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 1103490771363348516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056439) (lf 12751339582) (lf 2056439) (lf 2056439)) (lf 112159514902604)) (node (node (lf 11476983971) (lf 9371981933915436531796) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 16443179102) (lf 1695823) (lf 1695823)) (lf 3285391) (lf 100059182432296)))) (node (node (node (node (lf 548883) (lf 868392) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 9372026978707803340900) (lf 1368103) (lf 1368103)) (node (lf 5436416017) (lf 1130514570432561222) (lf 5436416017) (lf 5436416017)) (lf 3293455)) (node (node (lf 1400971) (lf 1080963973643681844) (lf 1400971) (lf 1400971)) (node (lf 91882494649641645491159056) (lf 137998105296908) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711885013) (lf 9127460872) (lf 16711885013) (lf 16711885013)) (lf 3375445)) (node (node (lf 10182981046450943836164) (lf 9150485880549023481910) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14161600707) (lf 138001058578458) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 972865486348484640) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 116557292929064)) (node (node (lf 121506840682651) (lf 963882476215304256) (lf 121506840682651) (lf 121506840682651)) (node (lf 48933166964745) (lf 134701315129382) (lf 48933166964745) (lf 48933166964745)) (lf 8523800663) (lf 8412490002516081475612))) (node (node (node (lf 1597603) (lf 1080976068271767592) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 1130491476527284232) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734814781461) (lf 134704670638160) (lf 46734814781461) (lf 46734814781461)) (lf 3178785)) (node (node (lf 253969) (lf 117653516058676) (lf 253969) (lf 253969)) (node (lf 34638307680279) (lf 1130500273425743892) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825364451415) (lf 82473304375316) (lf 69825364451415) (lf 69825364451415)) (lf 3473761)) (node (node (lf 14429642899) (lf 1144014369366818870) (lf 14429642899) (lf 14429642899)) (node (lf 97926681079912863791333380) (lf 1103475377931894816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203907735783) (lf 96768432144426) (lf 140203907735783) (lf 140203907735783)) (lf 100059853537291)) (node (node (lf 6375596059) (lf 136347495645248) (lf 6375596059) (lf 6375596059)) (node (lf 58829040083011) (lf 1103500667370799146) (lf 58829040083011) (lf 58829040083011)) (lf 206716307161176) (lf 109961632350236))) (node (node (node (lf 10000375941) (lf 94564040212524) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1103500665089097736) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 16846274670) (lf 52232775721031) (lf 52232775721031)) (lf 3178801)) (node (node (lf 1140957193) (lf 1117004865827602484) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 1103469879702585366) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 87970996813846) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 12416360585) (lf 136352864600136) (lf 12416360585) (lf 12416360585)) (node (lf 7822338331541218279556) (lf 137999447474208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175186096) (lf 13557497930) (lf 16175186096) (lf 16175186096)) (lf 109955995140107)) (node (node (lf 10805829789) (lf 963882476483821644) (lf 10805829789) (lf 10805829789)) (node (lf 42336231399437) (lf 16845766704) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884563640414) (lf 9150611967044938924060))) (node (node (node (lf 40134925950981) (lf 1116987273641459756) (lf 40134925950981) (lf 40134925950981)) (node (lf 3288719399) (lf 1103473177566429196) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 91268592222216) (lf 5973401685) (lf 5973401685)) (lf 3211591)) (node (node (lf 1204243) (lf 1144039658134208564) (lf 1204243) (lf 1204243)) (node (lf 17047216310) (lf 137998776270870) (lf 17047216310) (lf 17047216310)) (node (lf 13208400242012121219110) (lf 87971265249306) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075)) (node (node (lf 10404368998033204142090) (lf 16107044954) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 118211393167559) (lf 134701180911652) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056419) (lf 130854635290686) (lf 2056419) (lf 2056419)) (lf 117656804606038)) (node (node (lf 15235113123) (lf 9372062998708729348180) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 138004682702958) (lf 7449747535) (lf 7449747535)) (lf 3383707) (lf 116553870114856)))) (node (node (node (node (lf 1138821) (lf 112155286831144) (lf 1138821) (lf 1138821)) (node (lf 30239724199971) (lf 9372063008604333998182) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107603027) (lf 138001997611078) (lf 6107603027) (lf 6107603027)) (lf 3227925)) (node (node (lf 80999653353768227677749252) (lf 14227767348) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131953275011216) (lf 1103464382010146836) (lf 131953275011216) (lf 131953275011216)) (node (lf 1558297154224275530) (lf 82472767504396) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490133)) (node (node (lf 10537312389) (lf 8855355989767643299894) (lf 10537312389) (lf 10537312389)) (node (lf 8338874188302428700867) (lf 1130514567479771162) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929895) (lf 93469494558756) (lf 62129856929895) (lf 62129856929895)) (lf 900814492534374444)) (node (node (lf 121506572181645) (lf 1080976068271767616) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852041) (lf 137999850127398) (lf 48933703852041) (lf 48933703852041)) (lf 7986667575) (lf 918820090991247388))) (node (node (node (lf 1409359877) (lf 131948912263208) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880732508196) (lf 1130494775062216712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531270608053633044) (lf 2007120) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309861)) (node (node (lf 81605370723245044590002182) (lf 7114063924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 1103489670777962516) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973352481) (lf 891813891221798932) (lf 5973352481) (lf 5973352481)) (lf 3391845)) (node (node (lf 10805764245) (lf 14227767360) (lf 10805764245) (lf 10805764245)) (node (lf 125907840311491) (lf 138001058627616) (lf 125907840311491) (lf 125907840311491)) (node (lf 139654084813030) (lf 12349472816) (lf 139654084813030) (lf 139654084813030)) (lf 1035927978913873974)) (node (node (lf 10805829787) (lf 1080990361923141696) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 16845717546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 136905775325369) (lf 126454307012636))) (node (node (node (lf 13221666949) (lf 1116987273641361452) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 16442785800) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 7305577260705321746440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3473717)) (node (node (lf 2214731785) (lf 1080980466318344244) (lf 2214731785) (lf 2214731785)) (node (lf 532509) (lf 1103473178237517846) (lf 532509) (lf 532509)) (node (lf 195719848542244) (lf 12349259798) (lf 195719848542244) (lf 195719848542244)) (lf 3506545)) (node (node (lf 14563942537) (lf 136353133035596) (lf 14563942537) (lf 14563942537)) (node (lf 8412670172896167501956) (lf 1130494776941264932) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 811059) (lf 1507422) (lf 811059) (lf 811059)) (lf 9328869440)) (node (node (lf 2617548835) (lf 9371981929517390020684) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920055308) (lf 134703329247300) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 140204511772862) (lf 94561490010152))) (node (node (node (lf 79791760605864921497911300) (lf 9150611975841031946284) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 1130500272888872972) (lf 4228243499) (lf 4228243499)) (node (lf 8120901719) (lf 972878683709308936) (lf 8120901719) (lf 8120901719)) (lf 3342663)) (node (node (lf 10134659219) (lf 1144046255204073524) (lf 10134659219) (lf 10134659219)) (node (lf 4362592305) (lf 16442900502) (lf 4362592305) (lf 4362592305)) (node (lf 135805726941351) (lf 118757591285786) (lf 135805726941351) (lf 135805726941351)) (lf 3383707)) (node (node (lf 86871888846986) (lf 15435907174) (lf 86871888846986) (lf 86871888846986)) (node (lf 127008023109831) (lf 137999715909668) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859763) (lf 111063962566726) (lf 1859763) (lf 1859763)) (lf 1144031962157006934)) (node (node (lf 29140078370853) (lf 126450951569498) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989319) (lf 138001460625470) (lf 6375989319) (lf 6375989319)) (lf 3260681) (lf 126450682724392))))) (node (node (node (node (node (lf 286725) (lf 1026920777309929512) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1144046255204073562) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 16845881406) (lf 16040714439) (lf 16040714439)) (lf 3244301)) (node (node (lf 1138699) (lf 9372026947921477763116) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 1130511268005314572) (lf 1450033) (lf 1450033)) (node (lf 119311441764553) (lf 891787498379329544) (lf 119311441764553) (lf 119311441764553)) (lf 3260747)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 1103472078994309146) (lf 5033730115) (lf 5033730115)) (node (lf 1071983720075411622) (lf 855771895499833376) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 117656804573195)) (node (node (lf 18143888236557) (lf 918844280247222336) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466157489704943750) (lf 1130500274633703462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007253) (lf 118760812511306) (lf 2007253) (lf 2007253)) (lf 85765396955164))) (node (node (node (lf 1335431) (lf 918844280247222312) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1130480481410842632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430150867) (lf 138002265931850) (lf 14430150867) (lf 14430150867)) (lf 3277079)) (node (node (lf 112710479093893) (lf 868404) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 1130491477332590612) (lf 12282388643) (lf 12282388643)) (node (lf 14832738461) (lf 96766418878476) (lf 14832738461) (lf 14832738461)) (lf 3391835)) (node (node (lf 10256632915856606773254) (lf 9371909859828724056118) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 46734412161093) (lf 137999044821018) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574799) (lf 130852890460196) (lf 69826572574799) (lf 69826572574799)) (lf 109960223064116)) (node (node (lf 990879889489035404) (lf 1080980466318344256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 119310502109321) (lf 134702523826218) (lf 119310502109321) (lf 119310502109321)) (lf 17114783975) (lf 1080949679992504348))) (node (node (node (lf 4630618117) (lf 1144040757645852712) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 138001058430984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 16443441240) (lf 121510330671253) (lf 121510330671253)) (lf 3408169)) (node (node (lf 1302667) (lf 954873077803057204) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 137998642053140) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 7969885233938512265236) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 14563942551) (lf 868416) (lf 14563942551) (lf 14563942551)) (node (lf 117111478853765) (lf 1103492970118201376) (lf 117111478853765) (lf 117111478853765)) (node (lf 1974385) (lf 12752191550) (lf 1974385) (lf 1974385)) (lf 1106010)) (node (node (lf 12819095703) (lf 9150539933640156676168) (lf 12819095703) (lf 12819095703)) (node (lf 927853687049044106) (lf 1130512369932877872) (lf 927853687049044106) (lf 927853687049044106)) (lf 136905573990584) (lf 1026906483658850332))) (node (node (node (lf 319495) (lf 11543461932) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 1103464381473275916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108004270019068102) (lf 82472499068936) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3244351)) (node (node (lf 5436219409) (lf 1117010363385823284) (lf 5436219409) (lf 5436219409)) (node (lf 35738356211759) (lf 138001058545686) (lf 35738356211759) (lf 35738356211759)) (node (lf 134155788370116) (lf 108861718052886) (lf 134155788370116) (lf 134155788370116)) (lf 3252619)) (node (node (lf 972878685320429716) (lf 14362034262) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 56630687899719) (lf 1130507971080994852) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007267) (lf 108864402407486) (lf 2007267) (lf 2007267)) (lf 1035937874518523976)) (node (node (lf 11476967587) (lf 9150611997831264501844) (lf 11476967587) (lf 11476967587)) (node (lf 120960038027404) (lf 16443179088) (lf 120960038027404) (lf 120960038027404)) (lf 3227907) (lf 1080958476085461032)))) (node (node (node (node (lf 286731) (lf 737320) (lf 286731) (lf 286731)) (node (lf 125355869642914) (lf 9371981942711529554020) (lf 125355869642914) (lf 125355869642914)) (node (lf 62127843418185) (lf 1103500669115629636) (lf 62127843418185) (lf 62127843418185)) (lf 3211535)) (node (node (lf 614411) (lf 963870381587218484) (lf 614411) (lf 614411)) (node (lf 62126769446953) (lf 137998105182220) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711885015) (lf 909801896888844296) (lf 16711885015) (lf 16711885015)) (lf 3178833)) (node (node (lf 1220629) (lf 12214681654) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 1130496975293464602) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 107762877497376) (lf 61030076801099) (lf 61030076801099)) (lf 963856091224653852)) (node (node (lf 2214830101) (lf 1080973869248479296) (lf 2214830101) (lf 2214830101)) (node (lf 40136939708425) (lf 1103489671985922086) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147479) (lf 130856380121176) (lf 8121147479) (lf 8121147479)) (lf 774704901304713244))) (node (node (node (lf 1597579) (lf 963882476215304232) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 1130485978969063432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134419) (lf 16443326538) (lf 14430134419) (lf 14430134419)) (lf 3195163)) (node (node (lf 7527046280383705464964) (lf 109955995140148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557072917) (lf 1130494775867523092) (lf 3557072917) (lf 3557072917)) (node (lf 8523604059) (lf 108861046964236) (lf 8523604059) (lf 8523604059)) (lf 3375457)) (node (node (lf 84023517546408279781031942) (lf 1035927976967716918) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530505150469) (lf 1130493677161185312) (lf 55530505150469) (lf 55530505150469)) (node (lf 69826438291535) (lf 11140726822) (lf 69826438291535) (lf 69826438291535)) (lf 139647037456436)) (node (node (lf 6375612447) (lf 125351037190208) (lf 6375612447) (lf 6375612447)) (node (lf 118760746303624) (lf 1130512369530224682) (lf 118760746303624) (lf 118760746303624)) (lf 16577781943) (lf 7822239228152575868956))) (node (node (node (lf 10000343173) (lf 819749693805723692) (lf 10000343173) (lf 10000343173)) (node (lf 94569476931722) (lf 1130514566271811592) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002017000365523092) (lf 2056286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244331)) (node (node (lf 1695903) (lf 1144024264971190324) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 16845537300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789635) (lf 118757188632596) (lf 15369789635) (lf 15369789635)) (lf 3391851)) (node (node (lf 10805747849) (lf 112163608428616) (lf 10805747849) (lf 10805747849)) (node (lf 125907840311429) (lf 1103500666699710496) (lf 125907840311429) (lf 125907840311429)) (node (lf 1657386792661942320) (lf 108863999836230) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 17046790270)) (node (node (lf 4362346525) (lf 9371909869724328706120) (lf 4362346525) (lf 4362346525)) (node (lf 1679437) (lf 1130522265537675312) (lf 1679437) (lf 1679437)) (lf 16779215068) (lf 1144000075715313692))) (node (node (node (lf 1368199) (lf 918828887084367916) (lf 1368199) (lf 1368199)) (node (lf 95119165653132) (lf 1130491476795719692) (lf 95119165653132) (lf 95119165653132)) (node (lf 1108004270018969750) (lf 720650712538939400) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3227973)) (node (node (lf 10805715081) (lf 136347495645236) (lf 10805715081) (lf 10805715081)) (node (lf 11732696719620923834398) (lf 1130512368188047382) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1892455) (lf 972859989193064470) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 50029725442067) (lf 139652339056726) (lf 50029725442067) (lf 50029725442067)) (node (lf 98531217821735768226848774) (lf 1130512369127571492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023651) (lf 972881979425620030) (lf 2023651) (lf 2023651)) (lf 963886877550231636)) (node (node (lf 12013854883) (lf 1080980466318524500) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 16845832286) (lf 5436465227) (lf 5436465227)) (lf 3318163) (lf 426024)))) (node (node (node (node (lf 548899) (lf 16107044904) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 1117019159479009382) (lf 30239321546787) (lf 30239321546787)) (node (lf 101553901283135817486237712) (lf 134703462613062) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326223)) (node (node (lf 1663115) (lf 524340) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 16442818572) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885001) (lf 118756383326216) (lf 16711885001) (lf 16711885001)) (lf 3391829)) (node (node (lf 10537312403) (lf 7896125297933001785398) (lf 10537312403) (lf 10537312403)) (node (lf 15235342531) (lf 1130507970409906202) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098538) (lf 10738073632) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 117656804573224)) (node (node (lf 86322065875085) (lf 1026932871938015296) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852101) (lf 137999850012710) (lf 48933703852101) (lf 48933703852101)) (lf 8523800631) (lf 10469408796))) (node (node (node (lf 7158066364012550996100) (lf 1026937269984591912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1103472077786349576) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972254741) (lf 138003205521488) (lf 48933972254741) (lf 48933972254741)) (lf 3211553)) (node (node (lf 385041) (lf 6040322100) (lf 385041) (lf 385041)) (node (lf 34638307581975) (lf 134702523645972) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376071249) (lf 84672327663636) (lf 6376071249) (lf 6376071249)) (lf 3490145)) (node (node (lf 14429708439) (lf 9372026953419035902006) (lf 14429708439) (lf 14429708439)) (node (lf 112713432342723) (lf 1130496975696117792) (lf 112713432342723) (lf 112713432342723)) (node (lf 132507192058063) (lf 12349423658) (lf 132507192058063) (lf 132507192058063)) (lf 900819990092513334)) (node (node (lf 4228112407) (lf 139646433181760) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 1130522265135022122) (lf 58829979623499) (lf 58829979623499)) (lf 25233924214) (lf 112160655638556))) (node (node (node (lf 11074117765) (lf 1026915279751774252) (lf 11074117765) (lf 11074117765)) (node (lf 3288703019) (lf 1130522262853320712) (lf 3288703019) (lf 3288703019)) (node (lf 52232775720983) (lf 7305541231908302716936) (lf 52232775720983) (lf 52232775720983)) (lf 3309873)) (node (node (lf 2214731789) (lf 963886874261880884) (lf 2214731789) (lf 2214731789)) (node (lf 16644513974) (lf 1130491477466808342) (lf 16644513974) (lf 16644513974)) (node (lf 1035953273856082082) (lf 91269531746326) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408241)) (node (node (lf 14563844233) (lf 139651399532616) (lf 14563844233) (lf 14563844233)) (node (lf 8412634141899923931268) (lf 16442982432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175186096) (lf 118759604551760) (lf 16175186096) (lf 16175186096)) (lf 112155286831111)) (node (node (lf 10805813393) (lf 1144026463994593356) (lf 10805813393) (lf 10805813393)) (node (lf 44535388872717) (lf 1130534360165761072) (lf 44535388872717) (lf 44535388872717)) (lf 1720444884563640382) (lf 1035913683316555804))) (node (node (node (lf 40134926016521) (lf 918828889097732140) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228259887) (lf 1130494775330652172) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 882806691161735176) (lf 48934106603593) (lf 48934106603593)) (lf 3227975)) (node (node (lf 1543675923) (lf 1080990361923141684) (lf 1543675923) (lf 1543675923)) (node (lf 17047216286) (lf 1103500666028621846) (lf 17047216286) (lf 17047216286)) (node (lf 13208400238163494748198) (lf 12349292570) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3219847)) (node (node (lf 10404368998033136959498) (lf 16643981402) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 127007486189767) (lf 137999715794980) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056403) (lf 108864805060676) (lf 2056403) (lf 2056403)) (lf 1035945571099918422)) (node (node (lf 8338730055520019054755) (lf 1035945568885227606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 1130511271360757822) (lf 5302214727) (lf 5302214727)) (lf 3178761) (lf 117653515960360)))) (node (node (node (node (lf 1204357) (lf 116553870213160) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1117024657037197418) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5704933443) (lf 16443293766) (lf 5704933443) (lf 5704933443)) (lf 3277077)) (node (node (lf 81000833945388945089052676) (lf 14362001460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16107577488) (lf 1130485979774369812) (lf 16107577488) (lf 16107577488)) (node (lf 1558297154224275482) (lf 87970325725196) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359063)) (node (node (lf 14295474325) (lf 9150503894947532996662) (lf 14295474325) (lf 14295474325)) (node (lf 1613893) (lf 134700509823002) (lf 1613893) (lf 1613893)) (node (lf 69826572574827) (lf 96768029491236) (lf 69826572574827) (lf 69826572574827)) (lf 94567328989228)) (node (node (lf 720662262378037388) (lf 1117004865827602496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12101460473106039095364) (lf 16443031590) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 17114800375) (lf 963856087936040988))) (node (node (node (lf 2483101701) (lf 1117018059967332392) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 1130496974085505032) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1531272257522401300) (lf 2056272) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162407)) (node (node (lf 1187979) (lf 131948912050228) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 1130512368053829652) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520355442768) (lf 101165002522644) (lf 193520355442768) (lf 193520355442768)) (lf 3424613)) (node (node (lf 10134659209) (lf 14362001472) (lf 10134659209) (lf 10134659209)) (node (lf 125908377182403) (lf 1103486373048336416) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957436235982) (lf 11811815472) (lf 131957436235982) (lf 131957436235982)) (lf 1144014369970962486)) (node (node (lf 10805829783) (lf 1144040757645852736) (lf 10805829783) (lf 10805829783)) (node (lf 99740291179273090748661770) (lf 1130534359763107882) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 136905708437720) (lf 10469851164))) (node (node (node (lf 13221798021) (lf 1144008871808237612) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 16845438984) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 666607517010395144) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3506485)) (node (node (lf 3288473609) (lf 1117009263874179124) (lf 3288473609) (lf 3288473609)) (node (lf 434221) (lf 1130494776001740822) (lf 434221) (lf 434221)) (node (lf 1603336999258325028) (lf 7305766419586253045782) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 14564139169) (lf 139651667968076) (lf 14564139169) (lf 14564139169)) (node (lf 1630279) (lf 1130496975964553252) (lf 1630279) (lf 1630279)) (node (lf 679987) (lf 15973417070) (lf 679987) (lf 679987)) (lf 126452897726528)) (node (node (lf 2885984291) (lf 9372026965513663807564) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 134703463465030) (lf 112713566560397) (lf 112713566560397)) (lf 3162371) (lf 819749693805658152))) (node (node (node (lf 9740205152082650513412) (lf 9371972904725949218860) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449468971) (lf 134702523580428) (lf 7449468971) (lf 7449468971)) (node (lf 5973385289) (lf 12349145096) (lf 5973385289) (lf 5973385289)) (lf 3424585)) (node (node (lf 10403094675) (lf 12214337590) (lf 10403094675) (lf 10403094675)) (node (lf 35738356162593) (lf 16845553686) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 90170691190816) (lf 131407143297191) (lf 131407143297191)) (lf 3408255)) (node (node (lf 85772310036618) (lf 131956831289446) (lf 85772310036618) (lf 85772310036618)) (node (lf 7896134315035445444742) (lf 16443015204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1728691) (lf 13288210502) (lf 1728691) (lf 1728691)) (lf 126450683035659)) (node (node (lf 55528357437477) (lf 1080990361923141722) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731143) (lf 1103500668712976446) (lf 7449731143) (lf 7449731143)) (lf 3293449) (lf 136347495333928))))) (node (node (node (node (node (lf 548869) (lf 524328) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1144050653250650202) (lf 125905692565667) (lf 125905692565667)) (node (lf 130855776895174) (lf 1130534361105285182) (lf 130855776895174) (lf 130855776895174)) (lf 3293453)) (node (node (lf 106507) (lf 12214255668) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 1130512367516958732) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564384981) (lf 7969885227341442498568) (lf 14564384981) (lf 14564384981)) (lf 3391821)) (node (node (lf 14161207443) (lf 12214550582) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 1130493676758532122) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 7969849211738563002400) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 85765396856839)) (node (node (lf 2214830107) (lf 954873077803057216) (lf 2214830107) (lf 2214830107)) (node (lf 1646665) (lf 134702523793446) (lf 1646665) (lf 1646665)) (node (lf 2023543) (lf 14496235600) (lf 2023543) (lf 2023543)) (lf 10469310492))) (node (node (node (lf 1597575) (lf 954873077803057192) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 1103463281693196296) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 1103500669518282826) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 112711552966797) (lf 16107044916) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 1103472078591655956) (lf 12282388627) (lf 12282388627)) (node (lf 121510263619740) (lf 882806691430170636) (lf 121510263619740) (lf 121510263619740)) (lf 3440987)) (node (node (lf 10256777031044682629126) (lf 1035927976699183158) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55530505183301) (lf 16845586458) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438324327) (lf 12349390886) (lf 69826438324327) (lf 69826438324327)) (lf 117656804573236)) (node (node (lf 1302559) (lf 1117009263874179136) (lf 1302559) (lf 1302559)) (node (lf 118760746303684) (lf 138001058709546) (lf 118760746303684) (lf 118760746303684)) (lf 17114783959) (lf 1116978477548339228))) (node (node (node (lf 4630683653) (lf 131948912394280) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783114616842) (lf 1130507969201946632) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 9003002018649834406084) (lf 16846094424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3457321)) (node (node (lf 1695883) (lf 963880277192015924) (lf 1695883) (lf 1695883)) (node (lf 7010591510958326464662) (lf 1103500665894404116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 108861583835156) (lf 7181475939) (lf 7181475939)) (lf 3408231)) (node (node (lf 12416376969) (lf 16107044928) (lf 12416376969) (lf 12416376969)) (node (lf 125907571875973) (lf 1130514567882424352) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856716849) (lf 891820490707484740) (lf 62129856716849) (lf 62129856716849)) (lf 1138778)) (node (node (lf 855771900802187414) (lf 9371900862525073948744) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 113263389532298) (lf 1130514568956166192) (lf 113263389532298) (lf 113263389532298)) (lf 2089211) (lf 1035913683047809052))) (node (node (node (lf 581639) (lf 126455380754476) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 1130485979237498892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 972895731106496662) (lf 7305604282303086018568) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277119)) (node (node (lf 9731940489) (lf 1144031961552699444) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956087) (lf 1130507970141470742) (lf 69823350956087) (lf 69823350956087)) (node (lf 134155788370084) (lf 111060741341206) (lf 134155788370084) (lf 134155788370084)) (lf 3375481)) (node (node (lf 972878684649324680) (lf 126458199326806) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 56630687883331) (lf 1103489671851704356) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007251) (lf 972881979022901310) (lf 2007251) (lf 2007251)) (lf 1117002667811340360)) (node (node (lf 12013838499) (lf 1035944469642133588) (lf 12013838499) (lf 12013838499)) (node (lf 990904631520952460) (lf 16845832272) (lf 990904631520952460) (lf 990904631520952460)) (lf 3252619) (lf 1116987273641295912)))) (node (node (node (node (lf 548875) (lf 15301640232) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 1080989262411546724) (lf 125355399856260) (lf 125355399856260)) (node (lf 7583965261) (lf 16443277380) (lf 7583965261) (lf 7583965261)) (lf 3244303)) (node (node (lf 1155211) (lf 1026920777309929524) (lf 1155211) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 1103500665357533196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136903762026697) (lf 972852292208951304) (lf 136903762026697) (lf 136903762026697)) (lf 3244369)) (node (node (lf 46732801187861) (lf 139650191573046) (lf 46732801187861) (lf 46732801187861)) (node (lf 15235326147) (lf 1130500273828397082) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801067) (lf 108862389141536) (lf 61030076801067) (lf 61030076801067)) (lf 1116978478555529244)) (node (node (lf 88521223397525) (lf 1117002666804314176) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933703852103) (lf 1130512369261789222) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121147447) (lf 15972810846) (lf 8121147447) (lf 8121147447)) (lf 774704902110019612))) (node (node (node (lf 1335443) (lf 1026932871938015272) (lf 1335443) (lf 1335443)) (node (lf 126456052375686) (lf 1130488177992351752) (lf 126456052375686) (lf 126456052375686)) (node (lf 963886882651390098) (lf 16845979722) (lf 963886882651390098) (lf 963886882651390098)) (lf 3244315)) (node (node (lf 7527046286980976582794) (lf 112155286831156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387137825643986964) (lf 1103475377126588436) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8523604055) (lf 9395896332) (lf 8523604055) (lf 8523604055)) (lf 3408225)) (node (node (lf 10671546515) (lf 9371981917422762115126) (lf 10671546515) (lf 10671546515)) (node (lf 55531042021381) (lf 1103473178908606496) (lf 55531042021381) (lf 55531042021381)) (node (lf 110621361578709332567638062) (lf 972868785286086694) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 12214919222)) (node (node (lf 2080595991) (lf 126450683035712) (lf 2080595991) (lf 2080595991)) (node (lf 118760746287240) (lf 1130514568553513002) (lf 118760746287240) (lf 118760746287240)) (lf 16577650871) (lf 8412535038512355262492))) (node (node (node (lf 11074084997) (lf 11543150636) (lf 11074084997) (lf 11074084997)) (node (lf 11476942986) (lf 134699301863432) (lf 11476942986) (lf 11476942986)) (node (lf 9003002018649834291348) (lf 138004682096734) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260715)) (node (node (lf 927828394321723526) (lf 954875276826345524) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9076653869361651826838) (lf 1130534358286712852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789603) (lf 130851816718356) (lf 15369789603) (lf 15369789603)) (lf 3441003)) (node (node (lf 12416458901) (lf 13422510152) (lf 12416458901) (lf 12416458901)) (node (lf 125908377182341) (lf 1130522264463933472) (lf 125908377182341) (lf 125908377182341)) (node (lf 202317723467824) (lf 108863999950918) (lf 202317723467824) (lf 202317723467824)) (lf 109955995140103)) (node (node (lf 4362346513) (lf 1144024264971337800) (lf 4362346513) (lf 4362346513)) (node (lf 44535388921925) (lf 138000521216048) (lf 44535388921925) (lf 44535388921925)) (lf 2089087) (lf 8412670146501176623132))) (node (node (node (lf 1630343) (lf 1026915279751872556) (lf 1630343) (lf 1630343)) (node (lf 96768634421388) (lf 1103472078054785036) (lf 96768634421388) (lf 96768634421388)) (node (lf 1108003719927611542) (lf 87970057289736) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3342661)) (node (node (lf 11879456905) (lf 139646433181748) (lf 11879456905) (lf 11879456905)) (node (lf 11732696719070564040734) (lf 1130514567211335702) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 61029808365639) (lf 118757322850326) (lf 61029808365639) (lf 61029808365639)) (lf 3473785)) (node (node (lf 10404098780955983101962) (lf 15435874394) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 98531217821735768159698950) (lf 1103492970386636836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 118760007204926) (lf 2023635) (lf 2023635)) (lf 1035944471588290644)) (node (node (lf 15235080355) (lf 1144030862041235540) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 2007224) (lf 5436465223) (lf 5436465223)) (lf 3350935) (lf 4295393320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046683688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 1144040757645885542) (lf 56628003282983) (lf 56628003282983)) (node (lf 1728595) (lf 138001997496390) (lf 1728595) (lf 1728595)) (lf 3178773)) (node (node (lf 1155085) (lf 13422362676) (lf 1155085) (lf 1155085)) (node (lf 11879678096) (lf 16845471756) (lf 11879678096) (lf 11879678096)) (node (lf 1117012018962530504) (lf 9127575560) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3424597)) (node (node (lf 14295408787) (lf 918834385582129206) (lf 14295408787) (lf 14295408787)) (node (lf 14161633475) (lf 1130511268944838682) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 118757993938976) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 125353386082344)) (node (node (lf 88521223348365) (lf 1035940071326974016) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120437257) (lf 1103500667102363686) (lf 44535120437257) (lf 44535120437257)) (lf 7986798679) (lf 85766202359836))) (node (node (node (lf 1089541) (lf 1117009263874179112) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 1130493675550572552) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522516036) (lf 16442441808) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3359011)) (node (node (lf 385055) (lf 125351036977204) (lf 385055) (lf 385055)) (node (lf 11437512784544503578662) (lf 1103486372243030036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376071201) (lf 87970862596116) (lf 6376071201) (lf 6376071201)) (lf 3514795)) (node (node (lf 14429905047) (lf 13422362688) (lf 14429905047) (lf 14429905047)) (node (lf 125907571876035) (lf 1130500274231050272) (lf 125907571876035) (lf 125907571876035)) (node (lf 140203907735759) (lf 108863060230186) (lf 140203907735759) (lf 140203907735759)) (lf 954863185621057590)) (node (node (lf 6375596055) (lf 125351439925312) (lf 6375596055) (lf 6375596055)) (node (lf 58829979639883) (lf 138000118562858) (lf 58829979639883) (lf 58829979639883)) (lf 206716307161176) (lf 116558702215196))) (node (node (node (lf 13221601413) (lf 1035922479140732972) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 134699301978120) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 630578719991365640) (lf 48934106488855) (lf 48934106488855)) (lf 3375413)) (node (node (lf 3288473613) (lf 116554273030196) (lf 3288473613) (lf 3288473613)) (node (lf 532533) (lf 1103472078725873686) (lf 532533) (lf 532533)) (node (lf 1876069) (lf 93468555034646) (lf 1876069) (lf 1876069)) (lf 3457393)) (node (node (lf 14564139157) (lf 13690945612) (lf 14564139157) (lf 14564139157)) (node (lf 8412670170696942895236) (lf 16845635616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1974448) (lf 1507408) (lf 1974448) (lf 1974448)) (lf 112155286831115)) (node (node (lf 88521290514576) (lf 1035940071595622476) (lf 88521290514576) (lf 88521290514576)) (node (lf 1495239061920104516) (lf 134702926594110) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1720444884563509310) (lf 8855473069064303984668))) (node (node (node (lf 9740061023700435124228) (lf 94565114265644) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 1130496974353940492) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 891813890416492552) (lf 66526426882133) (lf 66526426882133)) (lf 3260743)) (node (node (lf 1812111379) (lf 1144040757645852724) (lf 1812111379) (lf 1812111379)) (node (lf 139650796011678) (lf 1130522263792844822) (lf 139650796011678) (lf 139650796011678)) (node (lf 131407143526567) (lf 108861986488346) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 87421711769747) (lf 17046683738) (lf 87421711769747) (lf 87421711769747)) (node (lf 127008023060679) (lf 1103500666968145956) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056371) (lf 13153992772) (lf 2056371) (lf 2056371)) (lf 1035945568885194763)) (node (node (lf 1351717) (lf 117654858448982) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1130512370872401982) (lf 6375989323) (lf 6375989323)) (lf 3211529) (lf 6040223784)))) (node (node (node (node (lf 1335429) (lf 125351036977192) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1144050653250650218) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5704933395) (lf 16845946950) (lf 5704933395) (lf 5704933395)) (lf 3162391)) (node (node (lf 81000834017446539126980612) (lf 737332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1103466581033435156) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 90169349013516) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424599)) (node (node (lf 14295408773) (lf 8412670160794827784246) (lf 14295408773) (lf 14295408773)) (node (lf 46734412128323) (lf 137999044706330) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129856929871) (lf 12349374500) (lf 62129856929871) (lf 62129856929871)) (lf 1105972)) (node (node (lf 990879889489084564) (lf 1144026463994478656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119310502125765) (lf 16845684774) (lf 119310502125765) (lf 119310502125765)) (lf 16712130791) (lf 85767947190300))) (node (node (node (lf 4630585349) (lf 1144039658134208552) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732491784) (lf 1103478674856214536) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119311307530437) (lf 138004682096720) (lf 119311307530437) (lf 119311307530437)) (lf 3227943)) (node (node (lf 1187975) (lf 136347495432244) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 1103492969312894996) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520355442720) (lf 12349243412) (lf 193520355442720) (lf 193520355442720)) (lf 3457381)) (node (node (lf 12416376981) (lf 737344) (lf 12416376981) (lf 12416376981)) (node (lf 117111747322053) (lf 1130507970812559392) (lf 117111747322053) (lf 117111747322053)) (node (lf 139654084813006) (lf 882809992917844030) (lf 139654084813006) (lf 139654084813006)) (lf 1105984)) (node (node (lf 12819112095) (lf 131948912394304) (lf 12819112095) (lf 12819112095)) (node (lf 99740291233317385855918090) (lf 138001058758704) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 136905708437688) (lf 131951865233436))) (node (node (node (lf 1105927) (lf 8412535047308448284716) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 1130534357481406472) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441649815) (lf 7969660047360073564168) (lf 119311441649815) (lf 119311441649815)) (lf 3359031)) (node (node (lf 5435957257) (lf 117653784674356) (lf 5435957257) (lf 5435957257)) (node (lf 434205) (lf 1130496975025029142) (lf 434205) (lf 434205)) (node (lf 1603336999258325028) (lf 7969849206241004863510) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859)) (node (node (lf 14564139145) (lf 14227947604) (lf 14564139145) (lf 14564139145)) (node (lf 47833655337027) (lf 1130500274499485732) (lf 47833655337027) (lf 47833655337027)) (node (lf 1666396739890462770) (lf 107764890763326) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 139647037456448)) (node (node (lf 2886000675) (lf 9372062994310682837068) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 138001998348358) (lf 121509793800333) (lf 121509793800333)) (lf 3187075) (lf 94562295316520))) (node (node (node (lf 9740205152083120300038) (lf 1035922479409578028) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228243495) (lf 138001058463756) (lf 4228243495) (lf 4228243495)) (node (lf 8120901717) (lf 104462731952136) (lf 8120901717) (lf 8120901717)) (lf 3457353)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (node (lf 4362477601) (lf 1130534358420930582) (lf 4362477601) (lf 4362477601)) (node (lf 135805189808295) (lf 91270202834976) (lf 135805189808295) (lf 135805189808295)) (lf 3441023)) (node (node (lf 86871821664394) (lf 139653412798566) (lf 86871821664394) (lf 86871821664394)) (node (lf 8486430125394151096454) (lf 16845668388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224480056518695862450) (lf 118760544075846) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1144040758250029158)) (node (node (lf 55528894308389) (lf 1144040757645852762) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449862223) (lf 1130522266477199422) (lf 7449862223) (lf 7449862223)) (lf 3326217) (lf 139646432870440))))) (node (node (node (node (node (lf 548871) (lf 13422362664) (lf 548871) (lf 548871)) (node (lf 125905692565637) (lf 1035953265735155812) (lf 125905692565637) (lf 125905692565637)) (node (lf 62127843434569) (lf 1130512371275055172) (lf 62127843434569) (lf 62127843434569)) (lf 3326221)) (node (node (lf 221195) (lf 100059853537332) (lf 221195) (lf 221195)) (node (lf 62125695672361) (lf 1130514566540247052) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043081) (lf 891787499318853640) (lf 136903762043081) (lf 136903762043081)) (lf 3457357)) (node (node (lf 14161240211) (lf 125356540198966) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 1103473178505953306) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720617126) (lf 855771896439357472) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 85771235524636)) (node (node (lf 15944730714125) (lf 963880277192015936) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 138001058676774) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523817079) (lf 770128) (lf 8523817079) (lf 8523817079)) (lf 85766202261532))) (node (node (node (lf 1204363) (lf 1026930672914726952) (lf 1204363) (lf 1204363)) (node (lf 100066766635142) (lf 1130484879457419272) (lf 100066766635142) (lf 100066766635142)) (node (lf 14295916691) (lf 1130522267282505802) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 6346382602072256233604) (lf 16643981364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100067571941522) (lf 1130493676355878932) (lf 100067571941522) (lf 100067571941522)) (node (lf 6376087639) (lf 12349177868) (lf 6376087639) (lf 6376087639)) (lf 3473755)) (node (node (lf 10256777044238822162438) (lf 1116992771199811638) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55531042054213) (lf 1130534358689366042) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076833871) (lf 104464745218086) (lf 61030076833871) (lf 61030076833871)) (lf 126452897726516)) (node (node (lf 2214846491) (lf 1026938369496236096) (lf 2214846491) (lf 2214846491)) (node (lf 972888033719779464) (lf 1130507971483648042) (lf 972888033719779464) (lf 972888033719779464)) (lf 17114783927) (lf 1144000075715215388))) (node (node (node (lf 4630814725) (lf 139646433312808) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 1103490769484300296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834406036) (lf 1130534362850115672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522857)) (node (node (lf 1302663) (lf 1080973869248479284) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925158) (lf 137998642167828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 972858889278717972) (lf 7181492323) (lf 7181492323)) (lf 3424615)) (node (node (lf 14563860617) (lf 16643981376) (lf 14563860617) (lf 14563860617)) (node (lf 125908377247941) (lf 134700912476192) (lf 125908377247941) (lf 125908377247941)) (node (lf 202317723713616) (lf 107764488208452) (lf 202317723713616) (lf 202317723713616)) (lf 868359)) (node (node (lf 1318945) (lf 963880277460566088) (lf 1318945) (lf 1318945)) (node (lf 112163810721930) (lf 134701986218032) (lf 112163810721930) (lf 112163810721930)) (lf 2056413) (lf 85769021030428))) (node (node (node (lf 1122439) (lf 11543593004) (lf 1122439) (lf 1122439)) (node (lf 96768634470564) (lf 1130488178260787212) (lf 96768634470564) (lf 96768634470564)) (node (lf 1108004270019068054) (lf 828750301493461000) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3350935)) (node (node (lf 10805715085) (lf 126450683035700) (lf 10805715085) (lf 10805715085)) (node (lf 69823216672799) (lf 1103489670912180246) (lf 69823216672799) (lf 69823216672799)) (node (lf 1099004218327990436) (lf 972859988790345750) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408249)) (node (node (lf 972878685320429704) (lf 14362165334) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 98530627489893313900199942) (lf 1130511269615927332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007219) (lf 104459913527358) (lf 2007219) (lf 2007219)) (lf 1144024265575612488)) (node (node (lf 15235063971) (lf 8855473099850629562452) (lf 15235063971) (lf 15235063971)) (node (lf 120960037978252) (lf 134704671424600) (lf 120960037978252) (lf 120960037978252)) (lf 3260675) (lf 1144008871808172072)))) (node (node (node (node (lf 286739) (lf 15435874344) (lf 286739) (lf 286739)) (node (lf 125355869642884) (lf 1144039658134257764) (lf 125355869642884) (lf 125355869642884)) (node (lf 7583965257) (lf 1130534361507938372) (lf 7583965257) (lf 7583965257)) (lf 3260687)) (node (node (lf 1269899) (lf 1035927976698888244) (lf 1269899) (lf 1269899)) (node (lf 91882494582086001678942224) (lf 134699570413580) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564368585) (lf 74773099577352) (lf 14564368585) (lf 14564368585)) (lf 3342673)) (node (node (lf 10182836931262867980292) (lf 1026920777310011446) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 13624729795) (lf 134702523695130) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 111061412429856) (lf 61030076604459) (lf 61030076604459)) (lf 109960223064104)) (node (node (lf 88521223397517) (lf 1144024264971190336) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120453641) (lf 1130514568285077542) (lf 44535120453641) (lf 44535120453641)) (lf 8523800679) (lf 774704903854850076))) (node (node (node (lf 1597587) (lf 1035940071326973992) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 1103469878763061256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1744981) (lf 1130534361910591562) (lf 1744981) (lf 1744981)) (lf 3277083)) (node (node (lf 7527046286980775231620) (lf 116553870213172) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 1130496974890811412) (lf 1499191) (lf 1499191)) (node (lf 6376054815) (lf 118756651761676) (lf 6376054815) (lf 6376054815)) (lf 3440993)) (node (node (lf 12282159251) (lf 1080963973644107830) (lf 12282159251) (lf 12282159251)) (node (lf 97926090784102505085681668) (lf 1130494776672829472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 110621361578709332299202606) (lf 11140841510) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 12214951990)) (node (node (lf 4228112411) (lf 131948912263232) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 138000118448170) (lf 1663051) (lf 1663051)) (lf 2039929) (lf 10469507100))) (node (node (node (lf 13221568645) (lf 94562295382060) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 137997836746760) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 16443621486) (lf 1761367) (lf 1761367)) (lf 3309867)) (node (node (lf 1187857) (lf 1080976068271767604) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1130488178931875862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007363) (lf 84672461881366) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 14563942549) (lf 131954818023496) (lf 14563942549) (lf 14563942549)) (node (lf 8412670172896167502018) (lf 134700912590880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974510) (lf 13289062470) (lf 1974510) (lf 1974510)) (lf 109960223064128)) (node (node (lf 10625612834976808796176) (lf 9372062992111659581512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535388921869) (lf 16443113520) (lf 44535388921869) (lf 44535388921869)) (lf 69826438225983) (lf 1035913683048022044))) (node (node (node (lf 1122313) (lf 94565114052652) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1130493675819008012) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 747672310303211528) (lf 1777753) (lf 1777753)) (lf 3162439)) (node (node (lf 11879587985) (lf 1117018059967332404) (lf 11879587985) (lf 11879587985)) (node (lf 12819284126) (lf 134700241387542) (lf 12819284126) (lf 12819284126)) (node (lf 61029808136231) (lf 10067099670) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 85232590831888008332066826) (lf 868442) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127007083520195) (lf 1130514568150859812) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023603) (lf 12751454270) (lf 2023603) (lf 2023603)) (lf 1117009264881107028)) (node (node (lf 12013887651) (lf 9372026969911710318676) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 2056376) (lf 6376005711) (lf 6376005711)) (lf 3482023) (lf 112155286732840)))) (node (node (node (node (lf 1106053) (lf 109955995140136) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 9150666050922397696102) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839167571) (lf 1103500669249847366) (lf 5839167571) (lf 5839167571)) (lf 3195157)) (node (node (lf 42334217805837) (lf 13690830900) (lf 42334217805837) (lf 42334217805837)) (node (lf 16107577516) (lf 1130534357749841932) (lf 16107577516) (lf 16107577516)) (node (lf 52232909840411) (lf 81373255860236) (lf 52232909840411) (lf 52232909840411)) (lf 3473749)) (node (node (lf 117108525670547) (lf 8486421108292781178934) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235375299) (lf 1130512368456482842) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 10738188320) (lf 1957999) (lf 1957999)) (lf 126452897726504)) (node (node (lf 121506840682637) (lf 112157300195392) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166948361) (lf 134701315244070) (lf 48933166948361) (lf 48933166948361)) (lf 7986798647) (lf 900805692213329948))) (node (node (node (lf 872488965) (lf 117653784674344) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 1103473177297993736) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522515988) (lf 16845094992) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195173)) (node (node (lf 647215) (lf 126450682822708) (lf 647215) (lf 647215)) (node (lf 11437512780695877238806) (lf 1130507970007253012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376005665) (lf 91269397528596) (lf 6376005665) (lf 6376005665)) (lf 3375461)) (node (node (lf 7896026205551422750854) (lf 13690830912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111747289283) (lf 134702523744288) (lf 117111747289283) (lf 117111747289283)) (node (lf 140203773452495) (lf 972870984309342250) (lf 140203773452495) (lf 140203773452495)) (lf 963870384875814966)) (node (node (lf 6375858207) (lf 1144039658134208576) (lf 6375858207) (lf 6375858207)) (node (lf 58829979607107) (lf 16443064362) (lf 58829979607107) (lf 58829979607107)) (lf 25233924184) (lf 10469720092))) (node (node (node (lf 11074183301) (lf 94565113954348) (lf 11074183301) (lf 11074183301)) (node (lf 3020251173) (lf 137997836861448) (lf 3020251173) (lf 3020251173)) (node (lf 52232641372183) (lf 828743704423596040) (lf 52232641372183) (lf 52232641372183)) (lf 3391797)) (node (node (lf 5435957261) (lf 1035944469373550644) (lf 5435957261) (lf 5435957261)) (node (lf 532525) (lf 1130493676490096662) (lf 532525) (lf 532525)) (node (lf 195719848542276) (lf 96767089967126) (lf 195719848542276) (lf 195719848542276)) (lf 3482023)) (node (node (lf 12416458889) (lf 131955086458956) (lf 12416458889) (lf 12416458889)) (node (lf 8412670172895966150788) (lf 1130534359092019232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811091) (lf 14497022040) (lf 811091) (lf 811091)) (lf 117656804573248)) (node (node (lf 1335331) (lf 8855473095452583051340) (lf 1335331) (lf 1335331)) (node (lf 1495239061920104460) (lf 138001461477438) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 140204511772910) (lf 9371981903129110954012))) (node (node (node (lf 9740205138888510980100) (lf 1080958476085837868) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 1103478675124649996) (lf 3154468903) (lf 3154468903)) (node (lf 5973401673) (lf 101164197216264) (lf 5973401673) (lf 5973401673)) (lf 3293511)) (node (node (lf 1812127763) (lf 139646433312820) (lf 1812127763) (lf 1812127763)) (node (lf 139650796011678) (lf 137998776385558) (lf 139650796011678) (lf 139650796011678)) (node (lf 127008828350631) (lf 972862188216320026) (lf 127008828350631) (lf 127008828350631)) (lf 3359103)) (node (node (lf 711654513434574986) (lf 139653278580836) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 118211393151171) (lf 134701181026340) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859795) (lf 118760409858116) (lf 1859795) (lf 1859795)) (lf 1117010364392734806)) (node (node (lf 55528088969251) (lf 9372026971011221946454) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449731147) (lf 1130514569895690302) (lf 7449731147) (lf 7449731147)) (lf 3227913) (lf 125351036878888)))) (node (node (node (node (lf 1597573) (lf 126450682822696) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 9372063014101892137072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107619411) (lf 1130534361642156102) (lf 6107619411) (lf 6107619411)) (lf 3211543)) (node (node (lf 81000834017453136398098442) (lf 15301640244) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3691405347) (lf 1130488178797658132) (lf 3691405347) (lf 3691405347)) (node (lf 14832804045) (lf 93467883945996) (lf 14832804045) (lf 14832804045)) (lf 3490135)) (node (node (lf 954848892909928580) (lf 9150539923744552026166) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505150531) (lf 1103500666297057306) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129856929839) (lf 11006509092) (lf 62129856929839) (lf 62129856929839)) (lf 425995)) (node (node (lf 990879889489084556) (lf 963886874261880896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 110514274869385) (lf 1130534359494672422) (lf 110514274869385) (lf 110514274869385)) (lf 16712130775) (lf 1026906483658752028))) (node (node (node (lf 1409392645) (lf 126450951569448) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1130500272620437512) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 134704670687320) (lf 121510599237829) (lf 121510599237829)) (lf 3260711)) (node (node (lf 1302673) (lf 139646432968756) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 1130514567077117972) (lf 101717107859607) (lf 101717107859607)) (node (lf 193519952724000) (lf 107762072190996) (lf 193519952724000) (lf 193519952724000)) (lf 3506533)) (node (node (lf 10805764233) (lf 15301640256) (lf 10805764233) (lf 10805764233)) (node (lf 125907840344261) (lf 1103489671583268896) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144046262788341966) (lf 891817192172601406) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 524299)) (node (node (lf 10671579287) (lf 139646433312832) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 1130507971886301232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1121531563521802424) (lf 918820090991345692))) (node (node (node (lf 73735) (lf 11543248940) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 1103463281961631756) (lf 97318390292621) (lf 97318390292621)) (node (lf 118211661586583) (lf 81372987424776) (lf 118211661586583) (lf 118211661586583)) (lf 3408183)) (node (node (lf 3288604689) (lf 1026938369496236084) (lf 3288604689) (lf 3288604689)) (node (lf 368669) (lf 1130500273559961622) (lf 368669) (lf 368669)) (node (lf 195719848296484) (lf 855766398881218582) (lf 195719848296484) (lf 195719848296484)) (lf 3424627)) (node (node (lf 828750302433935496) (lf 136353669906516) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 47834058006599) (lf 134702523777060) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023669) (lf 7969885257028256448574) (lf 2023669) (lf 2023669)) (lf 954873081225707592)) (node (node (lf 87650737709102135901454371) (lf 963886874530332756) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 120960038027460) (lf 134703731900490) (lf 120960038027460) (lf 120960038027460)) (lf 3195139) (lf 1026915279751708712))) (node (node (node (lf 13490004101) (lf 8855473077860397006892) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 1130507969470382092) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 7305793433487435923464) (lf 66526426865737) (lf 66526426865737)) (lf 3162443)) (node (node (lf 14161191059) (lf 112162400469046) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 1103469879971020826) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846534) (lf 891813892027105312) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473791)) (node (node (lf 1286173) (lf 17046683754) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 1130534359360454692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2040053) (lf 13288325190) (lf 2040053) (lf 2040053)) (lf 1144040757645852683)) (node (node (lf 55528894341157) (lf 131948912394330) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 138001460740158) (lf 13893198023) (lf 13893198023)) (lf 3178765) (lf 12214255656))))))
set_option maxRecDepth 524288 in
private def p26002 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3a733cb09163213bc6da8b169bff15746ff86b69ccb014c053487f90fe38fa731c6f30c913916722863c9cc3146c4fe4e5f8c121bc42ff4e5d80aa02aa71fc08d0092029a3ebc51b0fad22062e2897d0a3625e243fc5c7027e04ec0ce46778b8e012402581a08c77220428d887e8bdb0fdc1fd8c108bd719e405c85ed0c25177631d86410bba17ac2f986771c7d396e2f28e598c1a02e24bdcbaf0a8a25ea72bc0b90c1218342ee85e50be619cc71fce3f00f1395637186729ca7018c0328b8c9ca3075c1264e4f83ba0872726c30508ae0db271cc02d049938767128b349c330fdc1fd8bef978a36d45e1478f8a1e0c1424b83be8bc336d460c436f86de38746fe8c510bc21e3c5d24a7d8c42048a43bc0f101ee3824585478f8f1e31441b785e11c3a21dc53e4bbd80ea0004091487784aa17142a88be50a8a2fac44184ab10ed1e3e628836f177a178670e8dfd00d6171c2e282bb1c1a0bdc11380c3019606940e0803103ae07840cf83c917de178459a8b0d14f22d745d08bcd178a060c24b82590f1d17860308e371c3238e42f0825104aa29ba71cc275168a2a1c58c8c2901be060c1fe8e0a9c33171c0cf8a7516b62c2c5998bad176a096c0c184970f1d2fbe0e180c31bfa38e456e436f80d60dbc0f08e1917dd392e72380b89c87390c05c4e498dc61882723c6211c8b1b8c3064e438bd2183a329c5eb0ca539060d681b115ed38fe00283689c7b13fc1144e37810e0224585487581c6036c527436f8b8a0dbc1794195811a06546f6480f8de218721b7c80f011a38cc133806b18a2171c2b88569017e06940e181c1037a21d4044827b1c7e38dc1138229057638f40248081014e0674089803306de13fa71fcb5d15ae2c145958b7901be0ff4705808d02fe06040538051154d38de628808d1c66203c43a827b011206f40e081c3034a02fc1338e37166a2c3456f8bcd07fa38fc51f8049014e05fc70580e11791382e0308e0a9c7f018401d80d900ea02e46f8cdf10be538de628808d1c66203c43a81bd0386069403582511c3238dc06f80e3169138ee22b812a9c6f09ec0448e370ca217743048ae317d601841fe80b89c6f09ec147854517c938d60358e198576089a43ac06b044e0aec5d2480f811a38cc1338c510b8e007401680311c12203c70a80bf019606940de80ab014e0f240ce83cb02fe21d40e18e3690eb00b470481d71c66099c044827b1c76018471a8875161a2f345e280f707fa125c28783bd1c3205ba43ac23704a217845f081511495178613d808907ee143c43a82430c92178430580b901be2c0424b8b509c6b2d745828b2b16f22dbc07b80df1c6938f65de8237148538ee71982670b8a38e417b82bb05862b8a71cc02d1c1200c406581c307922b7c56b8acf15da2bdc128850f092e21d271bce3715b9203e6288e39044a203c2e2883f108e14842a8884496cf2d9c51a838b16d5203e2e288150a4a203a71cc5c505e138de5998ba116162ed45d680df04ea021c07b8e3587fa125c0034e3383d20932718c4eb06d938be2e282bb05e138b631f85e98bd2188c0914e2b84e2018c2e280b90c1a1794178863d055e086a714c2af05e13806700863a9c4f06b40914e25831e3842711cdeb18993886378863a9c3f03dc24b816e9c3b09a41368e1b8122078c12646839b6a0f6c60f8c0f187a0c041c3862f189919be378866e8c5f0fb403281b1017218342f28673094e0d9a003c16f0c5618bc2f085e90c161a0c05c80070771386631786cf0d05385e06f8e129c2b17141794e13839e02e46f886309c23023c0bc4def9bde060c0468a969c1f02fc14a4e0d8b8a06f41794e0b81ee02e4305860d0bc21794315862102de129c0924e098382377a703c6230d9e18fa702c12300ea380e30e8e018de217ca30bc6f30c2d37fe37c86da9bfb02441244dfb9b6a11b2365c6f50d95083e32080b90bd61842105c20b003a083a6fbc08f1bed37e60ee821a9bef04040be4df5851a37ce05c86511be31bc43044def82fe06040c18acd152e37b602880a69bd70fe41fa8de9983e36d46174de78dfe2dfa6f2c0bf05ed378e03586ff83c2089a36ac6ff0a9217be2f786d49bc300c41044ddf811e05f26eec481081e36fa6edc583067a127c2224dd983d607b42be46f78afe12342dd45f18be21bda6ebc1350595195e37a86568be317c437285b49bab16541b184589ba7161c2da465d8df219726e8c4bb0d261bd43564dcf83a6046c0ce4dcd8b06108c24284a10236111a429c2d510a5372e37b86f90ca9372620c84369b8f167c2458dc09b8b0a7410b82b48dbf1b7c2ae46958dd61a52350c6f90d41370e07782949b8315fc2dd469b8df21a6a6dfc5b1097636f637486eb0d5d138e2c084e29b7711cc6dcc417086936de00d802f06a10f0618783c09b6b024c1ff830f079136ce1c68c889b6304946d7c6751b5b1b3c31141e7818a032401941e583ca079c2be4dab80da0ffc1bd4da980da16ec2ce859f070517062ce85c08b8715fc2e14da78b8a25fa6d2c06701da0202235c0ef05350f0604983ff07811196235856d08c9368e525849714ad368625185ca9b3f16cc26c8d9d8dce1ae637a86b8893b0ecc24e4d9b8dca366637c86f69b2f16342da4427884a109c0194d9583d208ba6c9c4a7083e12626c8c4790902261a6c7c2170471) (q (ReplayFast.packedGroup 6 0x313477dc4fb0a811cc63988c4a9df3143c61447318e62084e1098b9c9ca300dc01c8a731d4a2aaa398c0cb0b8a1cc4718c3fd07de0fe46f5854109f63052398c1c118063b943988bb89c5b0a045dd47318e6219cc371860d0372069402f808904f23b1405c4e0585f60a425b3c0cb0186017c0378b6f1b6a0f245b582ff0612115c5b383669bcf3b945de8b5a8e631cc46f3422f8196031c0618bf71b6a0f245fa803105fe115c718822e9bcf0abc06580c70186089c01883c918591cc67728ecf0e62143c5dc4bbd818e1bfa398c2af0e620ec2400c2af018e379a398c0c700be08b42758e4d18a213ec60e464189d608a21d8cdf715f5084e0dc81c11bee0694065805f0aea15a42e28211059e084c3208ad315ca2bdc06c827d1df20ec477d80b90c1a1b8c31e873104662b5c7708add03ba088c275854115fa173c4864731818637e410d8e5115b90ec66fb81c10c822b9413e81b915a6036410985750ad20844167805f15be08d417d8731076119060dc806f1002190406c8e6f1669190640082131bee07042ba856904220b3c76781a50196017c320823504662f345ae85270d9e3c04482464184260694782827d0c4b017c31286a90c82086c00780031c09200610981a50186017c7818f0504fa38b440086250d5219046fc821b1ca22ed2312c05f0bf618945de4e2d9e063c1413e82130372069402f80d901a229ac7528eeb15462ccc0798e2d1bf120067818f0504fa084c0d280cb00be171440086cf0c1e18fc10d8221001613ac05c85411e0f0ff46f5480184263c044004e459c8a0882400cf03042637dc0e085750ad2084416788009e0b084c6fb81c10aea15a410882cf0372069402f85c51d4e2cf45ff80d900ea17cc2fc86f10d9e18747808129095a24a2781c1b904663b141098df7038215d42b48211059e3b3c0d280cb00be3bfc29386cf120a312c780c623034a017c25381289dff2df477bcee117713b1606c8b549c470694061805f0246073c0788ef68427070410982b31805084e0dc81c11bee017c5698ae501b209f41098eb9046a0bec39f83b19bee06e456981c115ca0bec57b8ef9034a171405c86090de2194414885431d8a2522109cdf71c46299401b8af71df20704572827d03722b4c06c81a500be3bec05c860b0de6177c30486f10be617fc76780bf018601d410983b102f605fc04c8efd849e0a521d8cdf703722b4c06580c3005e03c407d83c9002a2a6c57683b10312026a711cdf715ee3be40e08ae504fa06e456980d9034a017c77d80b90c121bc42f98ea5153600e403a823315ae388c7324efb8112021456e8eeb14c93be61fa83f915da36d45754ef782fe05ea77ac3f501713bce1fa83ef07f239c275ccbbf05662b7a711cdf71d722b5a293c27703ba02242e2860f0c7e02e411184eb0a4e15047114ef181ee06b404482b302da3b7470dce490c592d765ae8e1b17413b860f18ee09ddf0f245b7466b8dc619aa776c6670cf13bae046825f0491397e72f80b89dd3014c13081e304113b9e30580b89d233a44091808f01e205ea772c0911c653b8e07482949dc3024412e824a9c6b078471a4aa780be03447704a61806e00e45538a611cca2ac2770c09900ee3b7e2fb86029dbb03dc091449b883e129c24d4ed581de3b5276dc1c105e53b560dc8ddf004200b46fb808f0aea15a47068ed5059d3b6620c84349daf02241204ed5853603341148ed38a66153a768c1c11c2905e604785c7052a02fc07481791bbe03ec0d14ecf91463b3616a89429d971a3c327c6670c0d181632786a90c093b265828ec781d2098c14a4e65811a03a41318e649d8b37dc2e280cb0a7a3b0e57b85cf15f9191636b86449d8315a42b9846d0286118a75fc38f1be302e46f880769d67006c02481a302f53aa67548eb312853af645182dd0f753ab66de84bc9d533aa44b78da709562ffa754c5c51d5a25bc7548da69d73171c05f81b91d720a5275dc5870b653ae613181a28d471bd435146e98dd61ba275bcb131bee2b92349c6f50d253ad61268ba69d67369c172890a9d63150c29c45d58b2212b42ea4e719ce22fda757c08f04913ab60e082f69d57075c1254ea989562c8a6fbc1bf1bed3a960478ea49d4f023c01b803914fe2adc752c0fb032605ea0cac0e703293a8e585850f16313a8605f8e149b47368c5164e9f8b8a38ee2aa853c90ef01845da8bab10ee06d471d4e7b87f20fd473d4b59846e2d6274ec0fb1c113a6e0f082089bdb02fc0618dec9d33029c056801f00aa0f241ef4e979d2e3a64530818114cd3a660c48183153d3a5e5518b01030e29aa74ac2d105e13a4e5a281a915d924c64988acf034e2b4a2f4c1a51666069c0d48b0b1bee2b72295c5e90a553a4609180f701e62a7a295c0630c1e18fc05c852b04453a3e1fd83f707e239c46114e8d975a36d45d54e2b812209340eb8e2a9d17077427782229d1339146fc4e878dc618f2742c12315b93a0e06d80d514453a061188235146939fe2e281c3057a0bda2fbc6e30bed39b603182351cd939f61b78b9c94fb05fc0e745e58bca29f273dcb8f1b6a2e3273cc0610172391c0954e7788ae2e6273ac0e3017139ce2778c1c9ce336d460a4e6f81be036c5184931835206b4580492f8b8a24c44978521125539b601c80749cd72e3c2778c109cd31bcc3004df39be6) (ReplayFast.packedGroup 6 0x29bc75a8240830b084c10f8ee51c6e3a3c0d2805f177a38b405c86090de217cc0c28b49071e01da79ecadd14ca2b5c6f68f1583b63c5279dc05f02492cae0c18b331656076c12c82409e73032c05f80c3078a02a4543849715213cde10f8ee5177a38b4747822f042638dc0d280bf018e01640288a751e622a0a79ac309079138f610f835b018e15c42b481e11c793cce707822e9e63017c05c860d0dc619cc30586f30c920e2c180836909d608a40eb8efd04813ca657b8ac7152203dc0c3816c9e2715cc2b4835b08da17144ba896b092e3c4622b8aec9e0b087c77282131d473b3c7518b26877f143c1df4e2d84f238b277dc60d0dc619cc17f803100be0e2c32083689ddf0abc1134e8f977a0fec1f68c3c977b2ef4738c3f91e092ef606585c50a7a150c2a084eb043e084c7728e37034a030c02f8bbd177230ec13c838f0172184c30684130dc60f2c33983c506d20c14616468d84f22ed2309c68d0d1e1b8c33386730c260da405c82ff060a09e41e48bac9caf12dc58e4bbd843e084c5de8b131c5e2c425dec0cb0b8a150427581a5180630ec0e1838f15f62ef46254deb97fe06f45a84de79c5e2faa5dec0f700be115c0928daf06d5091e2878247048a003c16f816c9003171477d466384f200440098173076e091a117c22f17a10be6018822685d3115c2e7896a845f032c2e28e3b045d0a1602f8e56845f0a14109821f1dca38dc0d2805f06de3c9c1748b3d162630145ff81bb1d1e2b9405c80f70c1608bc37984970c5605ca174c2f9043e3b941b78f2710023a3c10f836f1dca3c9c17c8801042638dc0d2805f0172182430786f10d9e19443328de70b9e2ed417482af177a198c5bc4de78426087c7728e3706de3c9c0d2805f0172183c367866505f20baa400c213043e3b9471b81a500be2eec6268deb0172182430786f10d9e194433282e91002198e11b825105190be602f8213043e0a141b78ee51e4e0be43314bf19b6a30a2331cee51c6e069459e8b1317fe06ec7798ae5017203dc30586f30c5608bc24b8f10845f069477980b90c1a1b8c3398bf7045e36d41578bf50513115c73c4285843e032c2e285550a7a0dbc14282fb18050a162aa821f0196171429e836f050a0a247728f271e52379c795826703c2087c1098b27034a031c02f822717e20abc15f82e915fa3c4c3314de78426087c7728e37034a032c06380c300be39c46fa82371e62089c6f38943006207842878eee9e63084c10f8ee51c6e069402f8e710172183c3678665055e0ba2794c213043e3b9471b81a500be2c4c6028e7101723ca46fa4e718b8a147429189be85130a1c1448804850b1554738828512893cbe2e78bb4850b0a144094e71843e3b9406585c50aaa14f41b78f27128a0bec6028f2f07e20fdc1fd8e709e5f0bec1098b13043e3b9471b81a500be37cc05c8f29846e18345b18f290dc62ef45728621055e3b722f6c5ed183e0fcc6174f2d8c1202e2795c2fb10bd3ca65b18bd7057e2ef2793cec504e62e9a10fc21f18953c9671b8b0b03ba3c72791c3f51845087e10f81bb16aa12dc61d4f219e4209fc1408b889e432e7c13e8c048bc317846144f198be63c6278fcb450a1e125c4b74f1d841e087210fc21f15f53c6e287896e9bf7030c0eb81dd049a2b7210fcdfb043e300c7068b549e330df41c280789e230b640b746dd8dea1b742ae4dfb9bf604842ba856905c20b3c7888c4a9e2f077478ac24f04813c4e37186211db93c4615989050b8a12ac4864dfb843e048410985750ad217142b98b09165e38341678b89173237ec7878497171e36d45c6846d08ae240c172896a9e1f171448282e512e937ee5cc812104262c242b485c50ae6252449e849709622e3c6fd893a9e1b17142e789489d932f3425b8bc89d6b093c6f64e7b97d612dc5f24e1980be08cc01d8074843f171410f82af05e23862711c0c303ae077475a4e19838e048410981c4843f087c5ce463f9cf62e6210fc213164a06943268e2301b2017c0438edd0c3a188c37886cf0be6183c31f821f14f2386401b823300e9193606c823504e2189210fc05f034a3b7431186cf0c7e187437885f301b2032c2e2864d1d92189403a827f000600ec718821f1dff13ac2a04ec984663bfa718cbbb1dc22dfa326c05f034a3b7431186cf0c9a021c06c80cb017e077413b8295049e149c1214e2381b2069402f8e23010e3b7430e86230de21b3c2f9860f0c7e38c411a82331c323b1c5be4e19834a032c2e28b5d03ba09dc05c82231c3213ac2a08bd29c6303640d280cb00be1714312807504e209dc13f800300762d7410f8eeb09d615045dd4e2381b2084c0d28e230c4a09c413b8b0d1dd62c2a711c213046a08cc7648b0c8763125c5cc4213842606e406585c51dca388c7858e3107613c2e0448f0a8763388c0dc83b11dca3c2e5998f01896e2eba762c27904de2efa1d8ce23037207040d2805f1d8a0ec405c82790e632cf425b8bf887631cc41d881a500be1714306860f0dc61b3c31081291e023c2625689749d8b06e47624e239dca1cc41d881b90382069405f80c300be2ffc5a88bb501b2022413c8f090172182430686f10dc617fc31886211c46048c17d80f1000203cc5e6817b158e0a540bf8ea5049e02645484f099e0630a46da8c191e0b0fb461b4f03819617141f983f71832))) (q (ReplayFast.packedGroup 6 0x3741c7862e9c7b09cc066824d01d22e826f7c05f168a2eb461180d9012238cc602c24d071e2e3c0f1827d16de2fc605c823300762ea630685f700f10be67728bae85d3200460a4245989a115c57e422f8b8a0ba210fc45712c506160c2821381ba30ea0c2c21f0426032c0c2822f162e36d44008f04845f0614109821f1dca38dc0d280cb00be091411781bb037a30145f880b90c161bcc31586490d0237bc4008def1b6a38f47328ba905f139965d48afc9c7b2ea456e4def95d62ea607b817296cf001403b42f995ca2bb433183be845f087c772822f1752032c0c28c0518a209ec7178ba4845f2ea410f822f030a2fc412282131dca38dc0d2805f01720be471781c318a2084c10f8ee51c6e069402f80b90c161bcc340824516ce37bc6da8e3d002203dc1df8aec9c7b37bc5b38db50426087c7728e37034a017c05c860d0dc6188430586f30d02182437885f3048a2b8c79d844f1c7a0efc5f04e3d8196031c02f82ff000a0dec1c280769bdf06145ee4b67843e3b945d242f98c161bcc34086490c5638dc0d282f902e10ef67808bb485f3069405f80c302fe0be46f78b6717ea2cf46da818103062fdc55b8a7f0a1e01441de83cb01512d9e2e28b6712ea25bc6da85cf1df137be5ab8def049e2d6e0b9800f04810be62e28ba716662ed45dd85cf039626ca122c1850426087c7728e37034a032c06380c300be2d6c0dd81bd13ea30143c78bf10172182c30786f30d9e18ac324866517520be46da8e0b1c52091407b816c848b091461485cf05b20baa122c50f05be0912714caf7092e2bb2705cc4d092e37a217ccc1f1832125c2e78c1105da0f2415782f8980b382c13c827b17ea20046024e0b9dca2e9c5d588011c5937b61f58c3c977b1b8c2f14b6b9c5a3b0a5b3c17f168206040c18abb150a39946f68f1516d52d6e0c28213043e3b9471b81a500be17143c78bf116b607145de8c5104f602e430686e30c422d9c7148af696cf2d9c10f8ee5030a1e3c1098b5b177a314413d8bf11c6e069424b8e3d1b6a382c5764e3d830a084c10f8ee51c6e06947058aea96cf084c10f8ee51c6e06145f881a500be1e3c5ad8bbd18a209ec05c860b0de619240bf8b671c7a30625b3c17f0426087c7728e37045e06145f881a500be1e3c5ad8bbd18a209ec05c860d0dc61884339860b0de6192424b8eb51b6a2d14576818103062afc5438e651bda093c5b34eb582d6069457584a71e752ef610f8213038a38bc0c280cb10022f725adc21f030a2fc4772878f042638dc0d2805f038627d413c80b9177a2d6a5f8c0cb1d1e3c1c60c8f0317e13a3e4008c1907de30525dec17f043e3b940c2878f038627d413c82131c6e069402f80b90c16183c37986cf0c9219945d48bbd1832313471ecb511b6a06040c18c29158e2a442878ded049e09125dec9f504f2125c6f485cf05d6072c5a08db51e3d2ea60c2821f01962ba64008c1c93eb2fd45ff8db5092e2fda3c7ce8d092e2ed20c2c213043e3b9471b81a500be2ef47478185164e2c2c71e827b017106160c2896f0b8a25d45de835b0ae215a4628852509fe25b20c2c78f1d1e2ef4109821f1dca38dc0d2805f18a2061405c827b175203dc56e418595d21e3c0c28bbd06b6087c77285690ae6071c0de8deb174e301475a8ae508da115c5fb850f092e27d2761cba704f630125d4c21f1dca069406580c300be314413d8add176a115c24b8f3b175a188c1e486cf05fe0c2433a836707162ea2574c60d0dc618843c78213034a017c2e281c515d238a67148edc95d31e3c747821f0196031c0618af7092e2bb41e48efb06122ba23c7c1851d1e2ef4109821f1dca38dc0d2805f03862ffc5d38c0504f602e430586f30d023ad43c78bf69d6b084c10f8ee51c6e3a3c0d2805f030a2ef46028ba704f602e406580c701862a0e1e48efb06122fca0c2ce8f177a084c10f8ee51c6e0694063805f05c238b405c860b0de618ac3248e3d030a06ec74c8a8302da3ccc00780f501ee090454d824f1d6a065456b825914c93a6671b85c512ea05cc07b8ec2950705fc109821f1dca38dc74781a500be2ef471680b91c7a06140dd860f0d9e199430686e30ce6182c37986490c5608bc0638f3315063cc479a8f291d32093c1208b6703b62b5a74cc0cb017e030c2e38e989e5315cc2b4835b08da17147948a9705d2299279acee51c5a399437f8f29152e0abc2e782ec9e6315cc2b4835b08da171404a81871e522b341748a9a9507031c05f81a5043e084c7728e37045e3a3c5de8e2d00be02e471e818503763ccc798860d0dc619cc30586f30c920b8406580c30b8e3ad479f8f371e7a3ce45b3824f1bda2a0c79a83e296cf084c10f8ee51c6e090412281db16fe2de42878b669e7f087c5de82131dca38dc74781a500be38b405c8e3d030a00dc79f8391071e053c6194f3f8426087c7728e371d1e069402f8bbd1c5a37c2799c5730ad20d6c23685c517762b741748bb49d6b15d42b486ff029a0b2271ece8f177a087c10980cb018e030c78283c91df60c2458a4185843e3b9459581850426087c7728e371d1e069402f8bbd1c5a02e45adc60b0de61924315816d001e09041278f3296572ebc59984b7176906160bf8213043e3b9471b8e8f034a017c5de8e2d0172182c3798649045e0a0c71e8b2b030a000c01d8a6116b6) (q (ReplayFast.packedGroup 6 0x1d2c608898187d630523a5c3f307da308a332c27304fa2e0a294c05f171a2eac5e18091049a08d40eb821c874f03dc14bc2b31cf10a165cc8c4d0ae215a460c850909de25e2056cc4b015a1d2c1428529052e396c1d3452d89561514175852c874f02b4783808703620a143a58529052e314413d805f0172183437186730c121bc434583a71b6a1714255897f1e020bae049805f071e3c5428c82ea874f2fe4176ce2f17c90bae20984a707960d9c17f83c6852f06c40438db5052e037461e85cf05d60374068809300d62a2c06c8b491b6a01bc2e284eb045220540188073078e254c1ed83a702b62f92175c5710ad2171427f897c852f09e411f8f0700be02e4306860f0dc61b3c3398665052e3cd42e782eb130217142a882ed179126062e2897f1b6a3c1c02f8551130214642a28f0517853cd6783827900be02e430786cf0cca17145e984ab0aa20bac176c9810516205214bcf0700be02e430886a90da2183c367866500d63cd42e782ed055e3cdc035852f0a860a6c07486ff04d60a5a79acf0700be02e430786cf0cca01ac6da8c1f187a12ac17682af1e6a3cde275822c9e6b017c799c0b90c1a1b8c3398f1e8c5f030414d45298a5218bc72dc0d901ba2fe47068b488c5f02b4783808703620a142948c5104f6017c05c860d0dc618f42b4874b1b6a15c428485c50c5e12ac4be8e5b1e032fd47068b41896e2d0272dc4ef096e2e247068b2e8c5f305413d818500be17145c98bf903ba13bc17b82af044514a605685690e9636d42b88509050a06c404385c504f218bc2e7897d0a52037479a45298b9e3c1c02f80b90c1e1b3c332852905d92dfe18480e907cd14a62e785c50ad236d42b8850912fa14a42778b7f172514a62e2852917192dfe2e284ef096e129c5978ec112d518be31780dd187918be5cf82790ad236d42b885091e0e017c05c860f0d9e1994255862e92cf3c041e4462f8b8a25f41768529842e2052142c74b1b6a02b478381b1010e06142b485c50ae618bc62882851dca1e3c5d382f716fe0abc1618add08da03dc22b8e7912ce14a44b542859cb602b4628874b030a17145bf828505e63c82142c093049a00c41e383cb03c6092412785691b6a15c42848f070362021c02f80b90c121bc42ff8a6f050a3bac2558f329e6b2e4c2778c149cb718bc3a58db5015a3c1c0d8808700be2eec5c08ba704fe2dfc72d8621030a171417b82af10ee2b7473f8ba49e6717142a8897f12fa14644c0468380be2e7c60f8bd3181e08d401e838b00f118be3a580ad16fe1a0c772878f1dca38b40498baf1e6603043174f339dca2ebc5dd85cf0b8a3c642a88f3717413c662a7829a96ff036c06880dd175e2f247758a8a8d0702b41708f210ad21d2c6da85710a12024c78381b1010e017c2e280b90c121bc42ff86830b9e2dfc124824d049e00c40f183c7079625fc4be851913021544775828514df00dc04e4285951629cc5428a6f071e13bc119828496ff173c05685690e9636d42b885090b8a1e3c5c084ef12f91a0e049808717760924126824f0062078c1e38b7f07961a0c01d809d152d3bee61785710ad217142848e6b12f91d2e24b8c2301ba02b46178f070362021c0c2805f0b8a3ccc78c8bad04f602e4305860d0c1e1bcc37186cf0c9218843328f3500d61d2c5fb82f7055e3bea3a5cc23185e17142e7874b019a3ad40778551178a3cde2a289809d6b3ad46114f35830a171479a82f317ed3cd65c781dd04f606c404385cf04820b5c1754f1980be0244719824d171e008c01881d703c609fc5b780b9046600ec3048f1d0de213ac78c8e6a9e6702b40c285c5018210141ad8f3305e627d2799c497185e308c2e7854f0b8a26042a2829b17893cc60a08be0815b02b46254f1387d6017c1828f129e53017c789c38f06d13bee1618edd1c5139761278e5c97e3017c719824d1732078c13e8bf116f13be606d80d114f1094e12982408c5f0f2417f862e97532ea405c4def8d16104a320c2351e3902b60c285c70b8a37bc29e80ad01260f1432083c8815b02b424b8bf71846383475ac4b7168937be0568497080610046088ef909563c4a056c1850b8e1714056809308020f141e4853d0c8300941848efb019902b66f782791e52125c0d8808700be17147148c2301ee03741f780b90c16183437986e30c561924339863d02da02b42a084eb1e3e30444008b8f0566077411140ad98460fbc06280c90182100c608838f0c8202b41204def892e06c40438eb51bde024c200802507913cae12a8f2a9e5301a40c285c70b8a3ca40498401078a0f24066853d06123bee77d83e69e53125c6164f1f87de3c5602f8f05871e129c1b54ec3800201da320c05f03ae004c0ee83690c822e3a056c17f0b8e093c76180a7015a01541ef4ec38b8e17141f18a87012e12ac4ad4def892e06c40438eb51d8637bc7464eb598462eb41f780911c66093460281d703c63ad2780c02501993bee07485549df32fdc73f8be09d870244126803108020f2275ac05f0b8a30446118b8f16de100c06e83ef04fa08cc2a084eb1e3937be6f783f9092e021c0c285c7180a024c20083c507920c241f380e70199301602f8bad1846024471980dd180938f628285409bdf0fe424b8087030a171c6f7809308020f141e4803105fe0c241f38e3d0c5e09345d7462f810e) (ReplayFast.packedGroup 6 0x1b8c3108edd15c52f762018bdc877f0c141df412b86ce0044182812b15d93d7634680131c5e2fac2b9868d002606142e282f7058615a41ad846d015a3d3e2e28975095a258a74cc45702491a367a68f4f00263b9434680ad1d323d5e5d38bf518a236d478d8bf69d33004c772868d16d6021c02f80b91e9e02b42e28e9912de25d428d854f12e13d562e28a849e9f3d340098ee50d1a3b0e5b5808700be02e430586f30c56182437885f3071e02b4761468d80263b94056808700be100c7a6868d17ea2eac782c2790172182c379862b0c9205c40b9800f1e093d360d781b117fd1a36043805f1e9a02e43468f4f04f22f5a7a7c0131dca1a345d24f4d8d1a2fac1c78bd71e1302b42e28f091eb51a3620080c100263b94043805f0d1a02e45dc827918053d2e59e827916651a363468013071e01ac0568087030a182c79486f309d618ac11682bf1e9607540bf81709e972cf45a88ad308ae3d6a346c0131dca021c02f8f4b017212dc3468bfe9e97004c035805f0c1a1b8c3108f2909d608b415782bf096e3d1676e8af69e53183437186730c161bcc3158f131e523d345fb4f239e0e30da1b2c3ed06c93c5e0c28e14802706142e282f30025391672280b89ccb09dc6fc4e31896e2d52555cdb51e4630da54acf0502e1004e0098c3a93a70244066413981260f12009c13906ca004c601436587de0fac2f0401386ca04e405680131e422aac6da8087035e017c05c860b0de61a0405685c51e2e0e647a289d312ea2a540d78087015a182c379862b180a39940a18c4693a7182c3798681015a021c4e98e309e8b021c0d7805f0172182c379862b015a3d2a78bc60b0de618ac30486f10be606bc77bc0ad010e017c761cec302e52a561df8e8c8027171471e854100da36d42758013173a06bc0568087030a017c13e80b90c161bcc3408c2d07720f3c54a874501d20332603c05f0172182437885f300f2000c78e401380262e725f8c09104922df614980cc8027004c0d7808700be09f405c8f1d0c1608cc3798c2d16fa18ac32486631ded0d9609c80ad010e017c1f4836517fe2fd40d88db508062fdc7908c510172182c379862b0d023d2c1df83b9174e0f3c7758a7e86cb0fa409c80ad010e017c2e281af06ca3c8405c860b0de61a046038db517e23a6478b89d3077e25d4746c5cf1851274e2e385c51e8a173c20483b913a63a3477583e29e8b30a45da83b91dd60f3c5484f178272017c056836507d2021c0d78f210172182c379862b1e953a6630586f30c9218ac0d780871bd238c43318f1697e336d430586f30d0202b42e28e991e2e2fc42e78a01139a0dcc4fe85190a9e280a5f8c1af07d20314056808717e13c5e30586f30d0218ac0d783e90182031405680871bd20ee41e583cd079e05c46078a9702fe01540544bf197e230a41df8bb49d33182437885f316cd301e0568aab8b8a306460f8a858b9e25d21b2c1af07d203140438401080630445c6827d0172182430586f10de617fc31586490d020d941dc80050cc62eac7758249150a093c04e436584fa0304062808707960f341e78c07150a3bac02a8bab1e2e02aa09cc0ad010e017c2b885690b8a0d6c1f6838f027238f4790850906ca2ffc5c48c51036213bc05c89fd0c1a1b8c33984ad15550d961ad81391c7a3c841c783ed010e061402f81af01721834371867315563a64077836512cf024c4b343658c1a1b8c339860b0de61a042b4835b0ae214241f680ad010e0d947948c511cd613bc1dc83bf079e2e047758a7286cb17141828365185230bc2e789fc9d330d6c71e860d0dc619cc30486f10be630141c783ed16ce3ca42778f58980b313425b8b5695570d6c1b3836b05fe0c144228e6b185d04e609c8c0294c319c433986f30dc61a0430683b901720f3c13b864f94fe3bac5d34139871e0fb4141808700be06bc3278f2101721824305860d0de21bcc37185f30c5619cc602844f1d32298409c8077000a00e47948acd09de2aaa530c0c9015a05a40c2805f0b8e15d42b48f4f026e0b1c09e8077033a00ec5304e99810e06bc02f80b90c161bcc31580c5015a05a474c824517e23b84126845715ae075c7198ada980b183437186730c121bc42f9838f07da19e602f8f448c9f193c7ab838f06b602b40378f5302863d52327c401035e03141c783ed010e017c7ad80b904f209f46028b81060a3bac124836714e6093c33c83cf0c9e29ba7adc05f0c16183437986e30c5619cc7a683669eaf06bc1f6808700be3d5c05c827d1eb32e6425b8b2e9eaf0e3c1f6835b015a061402f806f0c16183437986e30c5619cc7a68367089e3d4c7a88f55875625327a9cc4b08ae2bea7a8c0c90aea15a47a7813702920b1a7a7c1af010e03c40b94f4d835e02b40438f4b802205ca7a4c1850b8a20041798bf49e8f02e472381249e8b01dc00283669e8705a42e281a712622cf47a0c2c305ed3cfe7068bf8908b024c1e4484190822114292884884ff09d413f8b8292f72e845c084ef12f53cf603580cc9e6f2a2c7758bae9e6b2eec7758a969c7b15c42b485c51c79091e3158649048d3c562e283f11c7637a21d3c1af010e0e9a782c2df04812d9e02f8b66848f09e40d78087048d3c0616a828c9c67017c27782331e3938c630486f10be62eec0488e33173e38647184e5b846a189615986248e97)))) (q (q (ReplayFast.packedGroup 6 0x17c05c86090de217cc056812b0026154413f829100da258c6f48b9f046a001403c838507320e546238c0f060e0dec227845d074e2bf2002c08700be02e430586f30d0218ac0568035000a00040018037077205bc4bd8a97079605fc12780ae8d07094c790868304fd258e13f801304a6154409580ad13fa0a1e7728b6b0a5e06bc143452f98a22fd45d385451b6a258a143c08700be02e430586f30d02192431586090de217cc772801304a6154409580ad15d23d546f48bbb0cc614bc14349fd9e9a02b409582530026154413f82911b6a3c84062808700be27f46288b8917ee151411a89ff1be6143c1278249174d27f60568253002615440628683049a09240eb824f12f62e7c2948b9892f7021c02f80b90c1a1b8c31e80ad046a37d410d82af1e1d1a0e043805f0172182c37986810c9218ac30486f10be6004c1298551025602b457485291bd22eec3318ef70a5f25c420583b88a5317142a285cf14050a462b88569183e14244fd427f8026094c2a8812b015a17145df8bc317a636d45e28bcd0b9e09fc0d7808700be0a0405c86110d521b4430586f30d02182437885f3015a173c297840f081a2d9c1dc427f9402146450142538256004c0c285c504a60bdc13f8e9f05762f7213fc01304fe3a7c0c285c505ee0abc043805f08062e3460c823504e206c471580b91d122eaa129c12b002602b4043805f0d060a447728e9f1e4e100c7a68bab0172182c379862b0c9205cc00782528523004c2aa85c502561a0c29e8013015a021c02f85c5018a100c7a68b8d17ea09f411a80b90c12183437886e30ca218f429484eb0a72150c6f98291049e3c3c12482af1bf22eaa294cb8d00be393c2944683802609fe5e184031d3d04ae00980ad0ae215a42e2835b0256154413f836f18a214244fd8683170613bc73089f884ff3d34095827f1dca3b0a13fc013025615441ad80ad010e017c2b885691e42142413f80b9035e31444fd8bbe84ff0d6c2b485710a1215441c786090de217cc4bd827f13f71514341427f80be09fc5cf497b86b615a42b885090b8a2efc5c18bd3179a0bb62e784ef13f904ae009812b1d3d09fe11a807c8257004c13f812b06de3d34176496397ee143c4ff42ed815a004c13f8ee502560dbc2a8896316d60e3c043805f0172182430586f10de617cc315864905da0a1e056808700be05cc4b88001001e01e4143824092c717145e9896f12ea21de28d897085db15442e28ba717422eec2a28f2f140504ae13f81850b8a04ac7a68f411c8104ae200827f1dca0e3c1ad8013015a061402f85690b8a15cc17682f7055e0aec161846d10ee04ac137896d12c504ae1c7808700be02e430686e30ce618840958beb17523c424b6cbcd08ae2b7a43bc35b176a2eb456e830510ee115c3138eed06cd0bb62008013010e017c2e282ed1d8a2e92176c40104fe3b94009808700be17145d38ba104e62e9213fc35b002602b42b8856905da1544284827f03623144341854517991a0e2e28a0313fe14944fd427f80260bb413f8087030a017c2e280b90d061834371863d12da0bdc62882af1d1639f24b6c01305da09fc1c780ad12f625b45ae8b9892db0d6c2b485710a122e0c5e984ef12d925ee009827f015a25ec5ae8b891eaa2e7a5aec087046a301c2778c5092f72efc7aa8bd284ff09fc628468380260314176897b049209340f1826d00620d6c043805f0172182437885f30d162d74202838f06b60f1c1e583db08261514341497b86b615a42b885090aa225ec5dd4b5d97062d745e981d91c650bb60c285c505da0bcc7a64ba9810e017c05c860d0dc619cc1c780ad060a0d9c2278f4e85db06142e282f305d9202e2758eb085db004c05682ed17322f34346c23510150bb620080c5071e004c043805f0d1a0bb412681e317e62e245df8b6304e208d401d8ba897e7004c043805f0b8a19945d2c0b91e5213ac541c5550a711a3620080c1018a0e3c009808700be171476280b90c123ca437884eb0d1614e42a184131e120f2c5c48bf7177e0f3c1e682351be629fc72e8bf285db004c0568087030a017c5d08ba704e602e43058f5b0de6113c22b84510c562b747a88bb28027004c17683e906ca39c41748f22877f0fe461b42ed802606141df82ed035e3cfc7a142ed877e004c17683bf00263b94056805f010e2fe47828bae877f004c0c283bf035e3d0c7068f4c877f1a340098ee5030a17141df82e105ee0abc1618a83174a3d24628808700be2ed47a2827b1c952e9654183bf002606142e282f705860abc7178e0d0d1a3b945d28c5110022d02541c3bf0026379c1df835b002606142e282f7058602b42b48573129b11b47a743bf8d1a004c1df894d15063b940568ae998322ed46268db51e3630a2541c8011831253600983bf1dca02b44a68c051ead25363468ae900250efe625868d00263b9403580ad010e017c4a68b6b0172182c3798681180a2e9c62883bf17ee024c5414c058d1a004c03580ad030a3d740568a858b8a2a146024769879e1da24a6c0130d1a17142a084eb1dca01ac0568185129a3d760778745019925361c7835b015a021c02f806f096e3d2c05c8f290e8a25341e283c906660ea2346c0131dca06142e2868d05c2383417b8e2f1e860abc1618f5d17ba2e946284f4580be3d125d2c08700be2e9413d80b90c1a) (q (ReplayFast.packedGroup 6 0x2c8c0ec823301a2173c78e851910910e9e2b4821f0ae20d6c2848f210d0200140c2805f0b8a06dc1d383af01260f2401782ff0612377c58a8b271646399c1c583fb0b9e0da43bf86730dc6183410980b8874f1a040c283a70d0625ea4fdc08f030a05f40788df7000a06dc57e8245173e0acc73c852b81b2034429543a7843e00140db8f210d02061434180dd06b617b40028b2716122c6427783a68d07171c34149f9800a3a8a4bdc00516391a362b4857106b614245da88390d191796113860d055e17924b1c05f15fa0bac5cf452f87d2031402f852f17022b7404582b30172391c742492d871e03741f480c500be0e9c2978abf011200e46f84681843e1a023a1c1b315fa2bb4202c50f15b90bae1598122852f37dc2ba8569059e0d6c062818502fa00b412680f101ba0fa40028573036e101423682eb052e3d3a295cb571c4a2a5a175c005036e0d6c2b485710a1238b402f85c5189a2ed45cc8af7011213bc0ee82b30a5624b214bce2d01ba3b3c02f87431072022405c86090c1a1bc4371868b0ce60bac2538afd052e2e7a41ccbbb09de2e023a1c35b0ad215c42848e2d01ba017c34680891e651a362e28bbb17022b742e782b312591a060608f18876f00145938b0909de0d6c2b485710a120a0406e83e900be17140db8b230b9e1dfc799421f800a06142e38213043e2c4c5fc808f1c2205f401080fb0bd6001475b8b131d4e017c1f4840108062fdc5ff8bf5060a1d0a10fc005030a171c10f8963043e0edc002868d0d0220e42e2853d000a06144008f3d162e03bc149817890730edc00285750ad209fc1678df716491a062e2853d06b61a0471e468d8b8e023c046809314ce0f8c3b48b188d0300140c28f3d01de0a4c0bc83b99646395c580421f876e00142b4857308061a041dc8b1d186e37dc10f8af08d0300140db840307d203240628213030a017c3408b17011209e46fb817d01722bac078860d0dc61884091897b05662e321dcc005080610041db85690ae60ee458c8c291bee2bb410fc46d043d0ee63468ee5000a06dc1f480c9018a084c0c2805f077237dc0be802d01e208a42758f13074e19d413c86cf176a2b743118e988d1b00140db840107d20314109818510722e3c2978b19185209f4044868c907300140db83e9018a06141dc8df702fa00b4126883904f225c613e8b8090730c14045838f0426017c05c860d0dc619cc7a983668773001459243b7842600140c285c7076e2c4c5fc808f1c2205f401080fb0bd6001475b8b131d4e3b3c02f83e90802100c5fb8bff10722fd21dbc213000a06142e383b70772258e58e8683811e38440be802101f617ae4b180cc8773084c1db8005030a171c1dc85eb10022c5c0478e1102fa3cf407d89628bd700142f5808f164917ae10983b71c7a01b40c280cd01de38c462543b98b8a084c1db853d0a86150427585eb04f20224002805f07da0e3c0db80b90772182430686f10dc61a2c3398f1f08262c8c61483cb011e0f121dbc005036e100c20083e9019203142f582790112061402f80b90c1a1b8c31083b712f625c458e8c371bee05f43418af092f700140c2805f162e37dc0be8aeb005a03c4777812292e300140c2805f07722c646148df702fa2bb4341c0f11d310ede2f5808904f200140db83e900be02e430586f30bbe100c20080c5076e21dc3418c22876f02240028ecf030a017c58b8b8d182205f40ee83b701e203ec00a8039157521de00281b708020fa4062818507722c646148b8f0d1b37dc0be8aed01e20a2615982888bd700140c285c70d1a17ac7728baf16160d940478e1102fa03ec43b8f3d12c703a407781a290ef00145858df715ba023c0c2817d01f62abc01c8ecf00be1004201852f176a1a0441cc3b70e870e3c22b807706ce19be33785f2877f00140c28b13174e023c1df45eb830a17142f58e3d0a7a01b45f88bb88bd71a3400280c50802100c2f586810a5e06dc13e86828d1b034406e8f368d070fa41dc8c3a8d0300140c28b17077e2eaa2f5c005030a2c241df8b808a5f00140c28b19175a0efe71c817c87733b3c1d983b8836f06cc0db8af71bee2c8a1dcc08b071e017c2e283a7017213ac30485390de2150c6f743a780be022c2f58f12800b3c5c00242f9971231442b885690a122fd427789f8815b05041674005815a001406e82f917f230f47aa8c3685f3001406e80d1019e02b40c28a8b011a1d0c0668403186e001406e80d9169202b47608f4e80270bec49e40058026001417c8aab18290be60098005077d09fe787893c84a70fa474f40af9b6a1422009cf17015e001400980ad0b8a25d44b7855110ee30f2057c00504fe021c02f80af0026094c7728f270172182c37986490c560be40028013015a021c3a2817302e2003c07a817f0482093c12a825115862a2c5b98e9f00ae03040534291812202e430486f10ca2391478e82af03ae3c3c125824f05190a1e125824f1be509fe0d78bf884a702bc00280ad0d1a2e4a002c365000904ae1598904800b004c05682530aa2001462880af0a8a20e411a8e7c815f004c5e840058026094c2a8812b015a09fc1438f4d04a63c8413f80130aa204ac056808700be00146288b890a5e15144fd8235012213ac6f98f1d049e3aaa002c25304fe004c2a880ad000a15144b840058d0602441298f21010e) (ReplayFast.packedGroup 6 0x9345b58c5117fe02240da82970171002e00280031d6e2c4c047818502fa03c4010802d043e0f14767808b00162e247728ba70d02143c6288213044206d45ff422180be098405c421387d20fcc4008bf48017022c00280031d6e2c4c047818502fa03ec55b8e1102fe087c1e28ea7177e39b42fa86f30c02002c0d48b3d17f2389453f83cf0135002e10f8003177e0014589808f030a05f407d8ab7078a39b42f986f10c1209c4045805f01720fd45ff4003843e0014001800b1dca1a0410981b71b6a0ebc00285690b8a15cc1108de917de2c5c6fb8c150aa2178423685450a52173c25389f6844336d4049818500be15a42b98287044205f41e2802f01e203ec1e483c707d20f2c236822f051e0a5c05c8089010a2ed453a8e251e150a5e02f86090c1a1bc4371868b0c420a5c5788e99186d0a5e1c7854508250a3e02f8bbb159a30f404480391d7d08be5e68adf045e2f4a110c00500be0882143c00500be37dc110cb0d1c6e2c9c06d83fb0172182430686110de21b8c354868b0ce61b440028b2707f62c3406d8b1d0aa22c8c29685288427100474f400b800a06dc10f8665000636d41d7800500162fbc58b8b8d01b637dc3bf400b843e000c1098db5012606142ba85690b8a15cc0058df702fa0b3c01783c9052e2bc45c98c3d186e11b415985cf08ae248a005c66504260ebc002805f164e2c345848e6707f6036c11a8f25044221141848b150716301c2ee800b043908860028b2707f60ebc7338b091b6a15a42b8850910ee2c741db877a842700140c28401108a00bc6ef8b2480073b3c10980031dca27e46fb87430426000c77289f9011e06140be80f1005a087c1e28df71c5a0e9c02f822115da2eb4044828701720fa478a8c22850f01ac130c05f0bc9088610980031dca27e4047818502fa03c4016821f078a37dc716805f0116098411080b884c33b3c772806b00be1834371862118a2143c7778e84800700140db821f04260e9c7908287078a37dc001868317dd000e1098f21043e0e9c1438df70aea15a4167852f000608861fb8dec80073abc127808b011e06140be80f11c2205fc1e28df700be02e4304860d0de21b8c2ff85f30c42258c17580031ca20264539807504c22d62001c08b00be02e430686e30c7a182437886510bfe093c7678235051e37d428c8f0f1e3a08841d9800303b20acc04e8ad704c22992175c05f15be0bac5c1452f90923142143c005164e27e45868b19162e2c2404583f7036e08d406d8091000a3b3c02f80b90c12183437886e30be618f42978acf0566391410d851903ae0a1a297c23501b6001429780f91cda2a7a297c06d0122001402f8e1900ea2c1401a803d03c600cc1838b14874f084c10f8ecf074e3b944fc8df7078a1d0c71689f9011e06140be80f11bee0d6c2f68ecf00be14bc04580b90c1a1b8c31084050c82143c12281248c83017c74c8bb4880b101457e452f80be2eb45768c290112115c7a3452b978a2e842878bd2874f00140db82131e42087c421808f1bee0f140c2817d01e20d6c2f6805f0d1a02e430686e30c4214bc109821f1e42210c6fb868d011e06140be80f10aea15a416783c506b617b41d3852b1d5e093c320468d8ae615a41ad846d0ae214240458c2f15da30a473584570ee9190611a835b0ad215c4284805f13f637cc27788808a572f1475c8adf12da022c73c43a7908637dc1e2835b0bda017c1d3868d0a562f1404481dd1cd61902421c35b0ad215c42848005164e2c242778005161a08d42e28b230b9e210a43bc091000a017c12681d7036e3c723bfce5b15d5084e109821f1d3d1a0e5c78e5b15d90f160c280d901b6387477c43a7860a0fcc0458665011e06140be80f11bee017c05c86090c16183437886f30dc617cc2ef86210c7a0e9c1e2852f95b639dc09243c5811e06140be80fb01e237dc02f81dd002a00e45588a9b046a0acc6fc43a7811e06140be80fb17422abc7368b808427087c002818500be031406483e90806084c0db83a71bee05f401680f101f6093434083c5178630445758abb011602e4304860d0de21b8c2f986211cda048c7778b8c878b087c0628185074e05f4016824d0d0203ec00281b701920f1411484eb0a5d1a067628f27174114be4968c3a878b03140c2821f074e05f4016824d01f603c46fb8005036e084c1f4805f0cca14bc04480b90c121bc42f983c504262e4c5618e6d17910f1610f8665000a06dc10980c5030a0e9c0be802d049a37dc078852f011215d42b482cf10ee09fa1d3c005036e084c20183e900be2c3458c8b1d16462c5c139808b071e0c1405c860d0dc619cc1b384b308ae2c8456781491621087e0028ecf030a017c10f83a716263adc628808f02fa3a9c01783c5011209ec2878bf71b6a0f245fa83e904262fe45ff838f036a37c21e2c3bf074f087c0c285c70d020e9c772868313f2024c1e283c916fe3cf21d3c681000a06141d3877f012636d41e48b17005e05f23bfc3a7043e3c8434081850d061dfa424c08f030a05f40788df71d9e017c04583f70a1e2e0456e82b30246188c367860f017203640688b331c4a29d2295c005036e023c0c2817d01e237dc02f8bbb189a258c0448f070c461b3c307852b01711dfe0028ecf030a017c2e28b17164e2c2458c89f900da022c1fb8ee11dd62fc45828a67036e))) (q (q (ReplayFast.packedGroup 6 0x38a21b9c36d17922d2461b80df1de90db61f580b901c6038459a428781ca21fa04bc00b0b8e0f8c0cf8269050e125c3db8955127a218c04b81cb14d5029e33281af010e000c51c8a4f147628fc03180e307d6077405c860b0de618ac3248241049e09541288a23146a02340298247032a039c51380a701ea05fc0b6400b80162c9217cc3cf163904ce02480bf018e030c2e3813285db000c175ca4502ae2f5a005c00b180508860318ef0843f000c52e8da31eaa295a0e2c4971eaa0e9a005c00b185904ce11080a8801715d42b48133059e087c00580cb018e000c2e38573038a09fc6d18289048a0f7c1cf830702b2119c1bd413380160bac24b81331e9d0a1e5488b51186e060c1e787b2848f000c52b8a4f096e28c2122c90b120a0ecc47f421f810e002c0d280cb1ca638f42f68f21048a2fdc5c48c5117ea388c18284ef048e2b9407b821f0a1e2e9c3278ee116c6010400a85df0de6182c33880b91c9a034c6f5421f819638f410f428582a20672123cb89019638f46288bf509de15a42b885090b8e06ec5ff8b3d092e0be42878ba70c9e3bac0c1819f0f9d09160058245019638f414242458aea15a412382cf0016032c71e836d0489091e2b4800b019638f42ba82ed028a0b1c095c18504fd002e5928c03010e0a1c0058091049a008c00e8249049e3bac770823f0aea15a40d7812b06b6091c07683c9019a0b3c1b98c2d0a9e171c1f183c507ee0edc1598b9c876f17141db892f0a4a146449943f7973e0acc1fb437381da0dcc04043f7987a3cd470583cf1229091e001824714950f260058091049a008c095802d003a15d42b480ed028a0334163813706e20202123c00314ba0fdc51c8063048d0ede492892b0766245a122c5690ae214245ce85730ad211b41db8925124239cc1228c1e876f125c6268e7312110bb62b485710a12000c2e28a3914ba29246d182ed14ad0a1e0058091049a3bac00185c70aea15a42b983e3076e100c1e48b23162e2c4c58c8a2d16122c745338287079e0b3c567846d0566115c48943c980160edc20185c71dd60f8c048824d047e000c2b48573025629145fb8bf90c9e2ffc5fa8287079e125c572846d08ae27421dbc091049a008c2e28bf10a7904ae043812b00160244124824f049a3bac7708e530e960edc14383c9171e2bb46088c23150e30a413e82b301ee104622b80d71cf10f262b48575059e394c0438eeb012209340eb8249049e3b841e280f70792125c13f43c9986e30645bc8a91060a01041e780d7013a00545de8602878b171c1f18e2915e229941dfc3cf12a90ede001824714950a1e01680230aea15a42b98145058e0a1c09b4247800628e45278a35144609f402083cf01ae05ce72f809c8017002c095cf4d036e2c4a005c003001604ac5928173048e29145eb8157052d091e2ba8569059e17141238b8f15da30bc1598e8d1219091e2ba8569059e091c1db896f080a143c1598b9e876f0a24123436d84fe0a2624b8e2905662e62123c905121608be24b850f1899087e17c849717fd05ce0958b250aea15a400582cf174e2e0456e8bbb056605cc1ad821e84430f7c1cf8080843f17145da878f0b9e24a20b9c5710ad22eac2848839121104ae592800b02e601b41ad84030aea15a416785c7025603b4066808d07c6087c5fb89f517f21da453f421f8e5e1d143a487411c520ecc1598b8e82e715d42b482cf042638dc2b98e531c7a0fa4236812b02e62fdc5c48bf517fe2b945fc830508ae125c4908837042e0db44f98a610a6611ac11741738ae615a42368e3d02e6087c7148221171e304461482b308ae240a110c5730ad211b4714849717323064159890308aa056462041738ae615a423683e91ca6087c714817301ee2e3c6088c29051e0a2210fc9051e9e2e641598af682e70fa424b8e2917322d4461b80f705660384721412b8aea15a41678003147228ac5228da30255002e10f800b02e604fc10f800b164a08841098247052f1cc45ff424786b62c9471b83b7048e3ad42f0424787ee143c3a3896f092e091c5a886f30c160a5c05c43b786b6382c1d3c3a7189908862b485710a1208845fb8b8917ea3144277850f12f108861108285985e3a3477d42218b8a0884287897f0b9e0a12110cc4d092e08821d3ca851879098675a8c2884433d5462841738006292c52e850f1b4625ba005c06902e603bc00580cd027e000c6d18744801705cc001800b027e28b2005c17300063cc4005813f14ad002e2018e5307d205cc10f82131c6e002c379860b0ce202e409f84970806394c1f480030b8a293c524830512ea12b4130400b8c9218ac24b800a82e72c940b98e3d04420bae0018a57028a2faa110c221092e3ad2110c06900061d147a780cd08ba03b452984b3149d05ce109840302e60a3c1108b51052f038461b428f984603845a24221844215a42b984971e9e0a1e0a3846284c310441b3422f97f2038459e400b80162a52110c00314620384527421f800628ec09f8b2a8427084c13c82771711084e4b88ba682e738dc0b98b2a830b125c5f54173964a0fa42018e530172182c37986490c56030414a824f0482002e00781dd02e60ec45c740058d9e186a001cf17000a061402f821f00062c4c5df8eb7011e37dc0be83c5005a00bc078800b17ee36d41e483c717ea0fa420083cb077e) (ReplayFast.packedGroup 6 0x5440bc8e93175a2bb455f827900c203cc09186230d9e183c6fb8aed00c23b945d680891d260a3c6118365017105e612380ed053605e42a741b7896e0ee20bcc24700160c64007806b01da05740a88081070a0abc0b48171074a06dc0bc800f1dca09e45dc41798b8a171c6fb857302e209840458561088e05e42b8821f1d8e139412280cb0a8213ac1098061076202941ab82ff076e1b8c30680b9077a2d341b98b48877b038461b83b9896a30ca1dbc0610ce618841b4812301e62aea1d8c06102e209840458e910c461b3c307867501720bac0708b4d06e712cc5a842eb80c217142a084eb02e209841748e4d186d09160478e1102fa02940178356843f37dc2e381a30512084c0308e4b1d21084e5698af5096a2bda007c00b011e003c0dc817d005a0934005800f1bee15d42b482cf0006084c175808f037205f407880ef1c4a05a47548df706e60bb412281850b8e0f8c10f8bad185e2bb46118a87011206cc09183f101ae392a122c08f02fa03c401081691bee171c06683e307d2100c0db8245175a2bb46118a8718523044044841085db0bb457143a78006290a1b9c1570006171c51c8a4b14560acc129c3e30489003e14b800f04a50c66025831884a7094c1234319811e171c759421f880a09141598b810a1e2e7a007c00b1bee15d42b482cf048e023c2e3800f1dd609341f1802d02f6068c0a88be1012f2b8c1768244801f002c6fb85750ad20b3c12380ed00ce06140b485c70ae215cc109800f0112025c0f9821f052a09ac752804902c602041d183a106320f7c0db8e3d03ce0fa40788afb05da048c31186cf0c1e02e4122828e85db0acc5c342c78b760b4a124cb45045f308c25c8c2682e707f46cf4097801637dc2ba8569059e091c0768213001e02240b48ea9009a36941c2821f05360a547638543049e2f84144827f030a0ed41d98ae3036602e404b860900021bc40b9868b08262a2a10fc2470ad205746e082d2830b01840318ada812f02e4304860d0de21b8c34586210826048c1598b92801f37dc5d68b81166617a456e8baf0116018c15983eb01c202e430686e30c4218f409180630b8a03c40078ddf0446032c77f400b964a025c5eb8097030a002a0e2c0031b4504ae0778f18812f002c0018249001615d42b48247027e055c164812a80170a5c10f800b0761004e0f0820c8017002c10f8ee500262cac0e28bcd16a20bec04b40a78b8e012c0248677009e3a5c1f287b70f760ecc3d94013801605c410f8013035e3b943408e370b8a3a7c06080a7165608bc02483730c16183437986e30c5619243398663150605c4117806b09d60b1c1c28080858f09841b48c1c85230dd42344289850e2d2406b8a6a850f03840698a8a84c30fcc4c042478006296a10fc29704c2091c10f825381da3c62123cf4d00163b9471b824701da05c4117824104a60a54127828717ca0a240708b38851302e430586f30c9218ac5f5849716b62ee2143cc4b0ad215cc24b827f057e2532129c279077a3d2a120c3e907e63a3a117c06518322d0460a417188062002005c17100162c440018157145905c61dc800b80160bb40b841858006055c522417180160a5a056c067009a0202005c00b015a000c12440ad8016000c05683a714ad02b62ba8569092e0b1c056827e812f24f411789428017002c04b8171178a2d1417d8c291e1a30ba0b8c00b030a025c0b880030b8a29745188da314ae0bec2e789b282e305c462541858006090451f41718aea15a40b8409780060a240c2809704930edc5254185801617141df40978016025c0488249049a078c136828901ce008c33281af010e094c06684031ca60a1c1488157030a0b1a148c091049a078c124824f0006171451c8da310ea3a04148880b1be50a2604b8091049a078c124824f001619940d7808705122e3c5e28b6f168a018c11882fb01be094c6fa42898016025c2e28289077f032c71d42898122092412681e304da075c011824f04a619940d78087077e0f1407280cd0806394c1448f5917250a2604381af0cca0dcc30686e30c7a15d42b483c9059e09fc24b828916f208c410d43c9810e06bc33283730c1a1b8c31e86090de219442e283c909d614e42a183f7092e051416343f796a22de406f82311c090f2610e8231028a2d821e2c003147228c47378e8100c60bec6fa43bf9d922cd204bc00b0006025c52583b1076f055c5f043b1978a2d1417d893d0b8a25242558c28874f055c5f54287800628fc1d38bcc848315d42b48bcd02e3125c163827f028a0b3a053c5c704d2067c05381710482125c5a88f2b1521090649e886305f609545354171966a29e45e68183092e1eda053cba114ea2ccc5da818305f6125c3e04013800628fc5188da30025025e00580a7012e05c40ab8b8682e3025c0058b83165e0bec1d8893c812f002c0538171012d06561f58e7482e3018c33281af02e20a1c0ee83a7186e0fac0758087179a038c05c860b0de618ac3248241049e38fc0ca817f158e03d40b64287874e2ed20b8c5c704d20f8c0b883b7050e2f2461b8255092e218a1dbca91074f125c0ab82c78aea15a4163827e850f0f3c430895504aa125c5e6417194ea2ed45d78497077d025e00580a70cca025c0728063035e021c59581dd06e6182c379862b0c9209041278e3f050e05fc0b8816d01ee)) (q (ReplayFast.packedGroup 6 0xd96371836487ef1b8c30c43f58de23cb218cc6f106310f26378867e878f19a432343c58d6a1aca1e1c6b50d3d0efe35a8698877b1ad434443b98dae1b221dbc6d70d0d0ed636b867c87631b5c35e436d8df20db20efc6f903bd0e0e37c86c28703199c347437f8cce19b21bec6a90c710cce379833286f71bcc31b43738dc215721b6c6db0ab9077e31a81de802b179c00a43658bc60052199c5df00290c662ed801485f7018c73242f981ee018471342ed8942373a175c57f0b8102ae04680aa85d31604272422780d6089a170c09307850b1e04983c6845701ac115422980d608a2116c06b0459092e048824a852f17142eb428f8b8a1762144c583088d0a1e036837c826f01a409b40a9811a02a2142c58109d109fe2c084e684e7160c22642618b061122129c583088909362c1844a8103019c04042498afe16f2122c57f0b7d05de047817682f7023c0bd424180da0dfa117c06d0701088e036837a800f0ebc003421f81220932109c59d1b81083e1878daa836f01346d241af80d636520cac00314b906360018a56830b000c529417d8006292a0b8c003149105be0018a388267000c51540b980062912053c4870b3e16ea04bc1af00c60acc76e400f80da0e0a003c00b1da2002c2e282f1001615d42b485c5000e0b2c0e182f2800f0abc0058e0d0116171c73f8931001e001c05c8ee11dd637f40cf824f014e025a05cc2af000e002c2e282f3017e031c0618e7f1c1a171c2ba85710ae6091c05c80491d8e02040a881f3033a042401980a906660f7a05cc00b1c1a171c0cf80a782a23a5c3dd4007801e002c2e282f30186383473f8931030a022c17085c7000e3b847758dfd049a067c127801d012e06dc0a88e911d2e187431086f10dc617fc31680a71602387c6f540a7849e022c05c8a6705f2029a05cc08b01ee05bc79c83b3014f034c04f4097800628b45188da3146a288c07b80410306034c04c816f0bfe1bc431440078016171417980cb017e031c7068247000e025c13b850f16122e6462880a7092e150471e808106ea3d3a04bc00b1c1a2caa003c00b0b8a0bcc7068e7f1262091c00780cb01160b8404b850f18a238f4099828901722c046f58b4914d6054407b83f5092e0f3c74b80068267002c2e282f31c1a171c14281328173032c49881850b8e067c14381511d22188c367860f0a4e18fc05c409796662ed40ae84b51765003e00585c505e6032c7068e7f1262061456d8acf15a637ec57b8e2907ea025c007896e812f002c73f8acf1c52383456985c71dd6067c53281830f6d003e04585c515ba101413b854115e213ac070820f0445002e0b88be1001605c45eb400b801637dc0b8800f037215d42b482c9012e023c0be80210329025e00585750ad237dc0b882c9001e06e471285c705da094a007c00b001e05c41d385750ad237dc164818d17ae025c1098ee50d01084e005800f02e20e9c0c6831900ce05a42ba85691bee0b24754808f0b8e09fc1da80971dca087c6ef817b017e089c0f082670156068c0a9821304822ce210fc067032b00b4113418d80160c6403381711bee171c0ca80bf010206dc752818d02c506de2e383e2832b002c18c806702e237dc04785c71c2205f407d81a302c60394040818d87460f7a0b8c00f0016000c0b881571496291404581b91c2206340bf8e251bee000c51f8a2b1d06288c513827300c206cc01f81b701321804379860b032a293a0dbc003049e09547578a3a82e3000c0db8003045e003c10f8ee50d02002c122815102ba084c03081b302e209841208aa3169a2d440798453051d09060d9824901be0bec120426187ea3c0a120c0610116023c120817b02fe384a124cbcb096a2f32120c06100d600b40788227055e090409141718016003c7728681048a084c0d98061011e171c708817d034603c4072824902e20984147c241024909865a6845316a1092603583e9019905c60058e1102fe003c7728681042606cc030808b02e2037c17d8e1282e3002c047817d01e200b4030808b001e3b943408df702d22ac40b8852b1d520abc0bc82418c461b3c307824082e301ac0b8822717860abc4b68bc901c239e2109c213001509160458df7000628fc7378a2b146201840d982fb048a289c0798a5707ea02e430686e30c42048c09282af094e09fa122c003147628fc7528a2304d2095442f421f801e002c6fb81690006061410f8eb7148a2fdc5c48b3d177e06a40a8808b01be09c455b80f302ba2ff45ff8ef308a63d1a10fc003043e08be5258b4502ba08ba10fc00b001e37dc2ba8569059e087c0ae8561058d0906045836d01722f2406f8b48842737dc109421f84fe05a475483b5011619946fb8185011e000c51c8a3f1cde28ac51882b303660bec05c86090c1a1bc437186310c4205e451380fb14fa05ea0bcc0f30245003e007806b0016023c0bc81b902fa00b476a822682f305e414b41b7948a05745fe8b3d09722fe20bcc1791cf62ce20bcc00b001e01ac0bc8227005a377c123801d017e05740a881a5019608b427580310dfe092478c808b0b8e37dc2b98561088e01ac04083851dca023c2b885c502e2090429e8213074a13942a1806106ae0f2c0db8b51183230dc0708613082506de10f81b709662d3210fc06105d22b0c175845701e636c20bcc00f1dca002c6fb82af048e) (ReplayFast.packedGroup 6 0x14266c4806d00ce0eac011806d00ce11743994361853a130c34285971bfd008e0118d8906c201a4677436186c2115428445b98b363702284c06d1afd0d86034802300da11943ab82d50e4907266978d7f09de3632011c02308de01b403584930922122c28485b905a205540ad870f03921a3438985070d56145c3bc859306c11aae2cc806d00d6141c28b83610eba0b54395468d80da01ac39b873b0e72164428384bb0a2e1a3435541c989d61c9c0e4450989161244249846f0ce61da428487170e71142601187690ce6031c245849308de142417a8d410e061cd42cb83630e011cd63b382e50e9d1c0e3ad82e50ef91c0603587790ee612ec3558d990ba213bc697450980da35321b0c5d105c7142438040238b36092424584910926166c237806b05a2008c69541c980d6019c0e487630eda1dcc39c84170b3212ec35686af0d26112421a8459071631c20e4c06d00d601a439a87610e061cdc3ab87250b2e0a7467e8cd31a5232dc25d81cd039203cc1b086af0d66111417182b48e6b21843af873509752186036806b06c634a239ac4170d5e11246ea87338e9e0b5439140238e1e008c3898727842e1c5e399873710c21cd2011c067002e008c388820d1a3e1c561198c908e271d6c16a87268e2301b403588688e1f01b403587130e1e1c4420b84bb0d5a1abc34984491b76375419387170e2a21a6264850490c3105c6ea884989761a6c35546798bf219d41c7867890870c041c483669073100c143483786120b82419cdd9044d20a618b857c904b0394040480b85aa2292298c5310b460a5a400c48d1bb51f3e2ac82ac8f770c9c3dcc4c509ad1ede19284d68f67132427143bd877a1afa334c2e909c6016c334478f8b5a118a1acc51b098a0d642884499895612623bfc0a504d11dee19a834500651dd610b8d24848b124412247698b3a09221b9c3730e970efc21a47478766364a3a2c4a307c51d0e0468019012200a4106826a8e83023404882688e63023404784a102360682397c093011a0f8a37fc4c509b11be61d985108deb0ecc24c46f38c1209aa378c26b003200a410646eb806e01dc76f84868dc7167c24582448dc307a411446df9c06048a055c05501551b6e4198829064a209236bc1e104511b4625a84b9191d080611981d904011b3e2c785d28d9303bc0de80cc8d8f100c11746c389be1af66ce85b28c43131426e45138c42144a35dc5490d6b17bc37646058c0a0d9a308c3ed071e18441b5455d9dbe0262022c0450ab91ace0308f4682db06b40b68e1b02491aa602d80328d4f16ac2be469f837e040409b441187fe104234cc1a91c9604a2347c4a3014a068a336c55f0cd916162d0859f0b36157c2b4868b0b0a0b6416a87931136221417284ad0baa1bec38086930d460f142e584a10946226444b868f113916162cd868b11260b743d7859f1276167433f85850abe15a4256869d0ba21bec38086930d460f1434c85ca8d3b14944a146998942128c49c8937127a1a3e20b8471086a364c1e684ba8d1b36642e8468b92920b54454468991520b6c43446878f6a0b6449c44bd838e12f2342c4c309b11a0e20b8471086d1a0627883830d6d19fe450867d85aa250233dc8a105ba1ee2339c5a1049119b62b485ca88230c3c143435989ae1044366434f869e007c1ac466986120d42333c6930d72135c2ab84348ccb105c34984348cc704d42d6846c8cc316b416446518682108c130464f8aee0ba4271805b06160d42326c423051119261a3827e8c8f132c27146418d2612b431fc6ad097518f62d68135090a119a31cc34109c518de26680328b6b1bbc2da46358dce16d2319c5810b9518c626684cb006518b623e843506360f9a315c11b051118a61db86a68c47022c04485dc8c431ba4366461d8d4a1ba42da45dd898a14520e7c1cf0bba026230dc0550151186602b820c8c27037406880db1941184633780788c1f00fc03080d30c1605e4306c80f0bfd182e0c480988c13160410646058cde01da300c0490151090e13b81dd0485027606b804307a602722f6c49f0b06172a2f4c08d03410c4e25085ca86230c4c188857c812f0acc04b8e07043514d629a82968bcf076470c8e01043517962d2828e8bc70f4c20945e184f639622efc4830846376a2eece690c65176e04c85d9821e0fdc30145d787a6026a03ac03700e91706018820c8b7f049400acdad002916f618383508b7700c41a9456f824a203c30a456187ea37ba2aec4330221001600280148a7b0c1c007452f88060c1c14341a781ee069c3018e4902460abc17745278132149c301452d860e0d52121c0990c0a090a0cbc1970b950c36186830b0af914ae70182f88a53169414b45278bee01d2284c3c509750b3620c832308690b16162856f059913a60428aa689cf15fc6d44179835205e2272c1a91e75125e0d4864c890f0214537445d873236ca03cc05f00f101d602f807480f7017c03d407780be01da03ec05f00f905b6043816c8437018c10d409d810a0272121c08904850da603283688133021404c43bb81160eea1b3c06506cd0dae032836a843b018c10e412580c20492093c061024d04a6030812882470184091409b810a026a04fc085013d029e2bf80a6889b1bac36f444b8dd61b1a224c6eb0d39111e375867a888b1bac33044118dd61aea202c6f50d09))))) (q (q (q (ReplayFast.packedGroup 6 0x277a479c51b0a4a23ca497c4790902270224cc419093124b6215857c9257199c373492985ba1f0a492c4931b81158607185609247007c106455188021542490c47d0875245e44c82d51271245625f8dbd0b6d244e28c89e88f471e8c16c88ba917f1e9c16c88be8dd31ba475d46cf8a421b3a486c34b07cd1a6603086988e47005c39147938f5e1e4a43ac8b505b21e7a430c47b08fa11c44e4482583720752411cb53189212dc61c47b585ba1ed23c0c781096612e45a747af85aa0b743d747938f12224a3c8c47d08e2238a3c4c2d90f251e065a5877d896e30fa33cc2d317cd037e23d847d1191021606f80848c23037433c427d81ba184204bc27d012d1c9e07781d481eb03d43934201807608022ebc0d70bad05b607b816c8c1700fc305477984f23b5a274c03709d11ce601f8738890f128c39b417980c205e20bdc0d1090d05c60bd802f1c22032c42281c1001504ce033806d02e204cc0c64773809220923b8c11b04991db620684ba8e7f0b5439f47618dd216ca395c48304a51c5e35c86428da300b400d820c8d5707841154681809a3a6a30ac4010a75180602b811e8be335446ad850f1a6516d62d685ab0481149e1c787608a1316ac26484fe89a303b414d445d89a2324422e8c9289a31de43b9444586520c9c411435f806e0d7a072c0e50c0110be2be830d0723134401940238b0e008a125c1e904950d7e068852686bb0d741af878b03fa1e421afc1f903f61e7a1aec7810f1207fc3c142198a42174c37e844508960ad42ac84f0838b130c34285210d0105f623e84790ed503263b685b2817b128c0d1408583121dc200bc0170e2e02f400b8069071e33a202ec49f0499008e2f885d0802f005c3be872b02b6008c2844017872202f4395877d0046071406486ab02b603cc1c2806b00ce0174012801706be021401f8c8b18de31ac1f9830503520624069835d07960d442178491022205f430a880f063208640bc435d807e021407981a901a60d7439c435f870a019c62a85b510ea1b42064c025019221121aec6031cd239241af8125016e0d74430490b88da1252440c20904fd21d60638e1500150d7e30f835f1dcd05f607986b307ea113c30a817c86bf0d7c09241c58046071221fc03f0312073e06981ce82fb10fc0884023817a008c1c2838b071e05f400185ca887f10bc24a4023817a1cac3be838f02b6344c05e838f0efa0e440798385110210fc2da88750eb61394011875690eb009400b8351079600e443a861e910302f41c7887f871635d243ace690e7232b20bec17d18111df643a80bc8e571df43954861807e021407981a90e72034c30185ff1c920d941fa8219024516d6012801707ba16d23bec0bd071e35523adc1b508ae049205ec06d1a9e1d6c43080bc8eb7056c3ad477184b602623b0cd73072a35ea312c1b30c491d6e3ad8760851b0b64146476180da34323adc6ab0eb516d621f83508787162c22c83c30b6911067348098817b019c036839118ea110405e8c6919061aae25b86aa8e730624069809a817b01b403380bd02b632122b7c5ad059d02f623d806700da15bc6298a4702e202f400b87390152172c036806707ba320c1c98c7e8e73019c03680690ade314c237810b02c2019c0368a4702e2065a2b7c06700da01a463080f30e7231940d6856f0e4d1ce606380211bbd1c9e01f818702211106033806d18ea11dc642815b18d2320c25b873887230e442208726838b01b40338c8919020e1c64841338192031c036806900ce009401085730ad204cc4228ddf08da115c0e287708ebf1ad42a344418efa11043b0887e88831104036875e8efb0e2c220839100da1d7c0aa8cbe888311041c8815519921df4033838f18bd1df63be887f80da331243bc1d904351df6220876182aa0e42283c3a70b9511061c88507088232f2283c3850a0e019c1d3877c8da305f42e545078722141c03687610da232e46a5814f096e33fa3b0c06718ee315c0a784b718cd1b461c28025002e0e4421f8351094600841c7811f19750e4603687610722053443a86d090c301b43b9470d830a172a1c8c06d0e1a0e44661839919810e461c8838f198d1c3603680670e1a31623b0c06d0ec2218243ac0670ef221d41c68c908ef30e443bc46d18ee601b40338c690da2321243ac0671925179e11985e690c301b40338c7518f20e3463b417d804a005c2c1858106a9001e003817c8efb009400b863306a91c9e393806702aa31ea3bcc38f1b091dce6bd83991af91c9e0368cc50e4e0e3c664476f8b621db61b686e48e1b31741c68c5a8a0f019c35585070e1a316a004c6751caa36b472c800902491c36011870d0ed908ee32c864504751db6283806718f6141c355806702aa32323b3c4c905d11ca62bb856b08d1189613e86248e1b120423d876f02361ca416e870c8a0f1aac283875b80da35ea283c3910eb6141c0aa86ab1b09141e3558cc88a07141c2b585028ec7127c32647619aae0e446a7475f9a920e2c6a7475d8716351a3adc6ab1aa91d5e22784948e77161c2e8473980ce01b46434737814a0f9a39acead0b6d1cce3808c748e57019c63d472780ce317a38bc06900ce318a284c06718d9008e01186ab0a111c4e2cd82488a13142424987328e1f0f2c1ab47038986135a380c38f072a3512355c06d00ce35fc346c38f1929) (q (ReplayFast.packedGroup 6 0x172a3a7c8e314920b942558910802f005c16b874e9563044c5534aaf845225624cdc2cf05a505d60ba819d0376042239ecaaf00a6266c39e8209099a138a2e8c5871d76366c2e8499b93362abe39e828489630b542584aab927224d449e894314c224da4d2c5ab12d30a8c2be4805895a25a23ffc8050ffd24b605f82f28d1b35fc3468d868e7b1cf47718554919f16b449642a385462692433c06b119d2196432852510cd2a9e169812f02c1299e06085409363362c6b685cf1b11118e2d68351060e198c23149a5854a00ca402c2e510091cf639e899b84c615524c6c409097d001e00385ca92e70d4426582e88e7b0154052858105d215c4265873c92bf16042a0821f0196100401882f300161cf618983508e3b1c7416a873c920b0b4c6ab48eb82ea044c0e8819a837f066c0b081bf025e377a2e8c9050ba1234625084270066045c14448c9900a0b543f544b191a2236c47588c90962299a4a8c45d12a1246e0d181a103a2377a47bc91b08fa23da06fc8ed05aa037a482c5d3095624124acc5ad1bad251e05287448cc7198c24a490385ca240a476c8ed131a11ec4d248ed88fa23b248dc9cf08f627c2471c91b133512c647584b111c5249e153830c914f251c16a88a6923f257c4b9895914ce254248dc4ab13612446493891b123e299c48840fd81fa03fc2be4aa389420a2454fc15b0345074e0e9808092f7074c4bd414f833e053c0d04a9b89460f9254bc5a114fd1cb66a78c7b1aaa329c1c784e8856701a46a18d2519b20acc396499b933626c44d28a671319233e03480c705e60b12463c8cf0812231a39dc8b105ca222a374c6e90e7522ae16a899e8f6f22ac38cc4c50f6d005e00b8718952b08fc1d7851495230c1c1204a8b898a14424b3c40112cd258e37e85d28c431ae44b144cf8c423b621c8c4cf07212a1e3498a46950b0a742c9844c8edf16343b7485b8b62367437f462192f21882051c0a301791f9e21082a10db91f763f382db0fb91f9e3f3885a950711c44fa4a7f85a2092253ec5910b26222a53cc11b09220a22479c8f30a3223d253ac717047928b626385970a3213c610b84f090df0cf4529431588020c5442243d587660f52429c853145a22d23a5c86f0e95214e16b885290d721ac16d88ac89371a5424d4a73836e0ba2537c05b041129ae24985b88db31b6425d46b58d6a1532523c6fb148d10a6214857c949f146c52742ed88f60bb2533c323081211ec352cdd11db11a5635286951db1291e2c884ad148d1b661e286d894cb1034204898a938b145c511429f80b637841a8410f8dda0ee4278400585420a7c002810e8c7f076c1b2864b1dad0bb620c83230812271476c83b30d260bb431f4a6188320ecc23d89c5864610244e241cf807e06ac0e749c5886a0f541db86968c5318a41ea456f826a15ba4c2c40d125f146c2a348bd803a00c41a846a78b021324353461d87661872289c5130b6521c643888bc921b128c051890c91ef12044e242198b26086206fc0df119211ec46d40df81be120446148ed89022612391c8f70e452186430892f11d927866c28d15138712dc6c448f785aa1d3a476c9e108ee270a428c3b310a123a6206840f11810bb647b84ab11d102ae250811b05da02ac0d048c588f223123afc75f11da129c472475f895a12ac46e440b88161d7a3ecc7ed05ae1f6214cc0e90531297652e8d670972341a52ec4b50966340a52dcd051aca12dc6b545e9811e17a24e8c4a713a2364a52bc4a108de28fa529c4a10236123c139443d8ada10f46e04a4f8d763aea280c5050a02100c1114a4b86120b1a437c2d510dd28fe08d82728bab0b942ea48bd947e22f2524c92713620b9450248b983fe07f43f2485789421dc23fec40909751f760fd87fc8f1b36742d846cd8d9a280a217c5ab085d1af635e87b88e9722e442b46bf8f721d2c35f42df8f1a0b7a3c5c1ff03fa1f7216fc2df0f151e3616a82dd0f19215645b82d710a9291e4fe85d090e30b544384a4580b60d523b7c29d0edd290e194866690e30b6c4384a3f85ae2162428c8b305ae214227fc55f0ac613fa4fdc9fb0d7d1f9e0fe87e6947700741134a39895a174251ac29d0b2e0db231bc28505d20d2c31b4a3185aa1e7a516c2db10d922e616b88b8945716b409a8466944f16a41ba84629447166c14b478d85b61e323c5c78b05ae1e52414c5890b650c5618a8828910300c400f88809407131c292851085bf0b6416f486f85b621ba16fc2df109d220618b8309110127f628b854e93f70efc21d49f98f320b64456468583fa1a123c3c1fd0f0d27de20483d493eb0ca46dc49f38af2138a4f5c5c50b4a15f23e4c89505ba1ec23d2c7c90f4927a6017884493cf11744f2c89505aa24d23b2c0170ec91d3e00b874e93bf00b410f49d18d4618fa4e4c419014a18b623e862d0b6d270616a893c93670a741564981867e121a2e9c59305ca174a4bdc1d1019918b625186e70d2618b2064c4c70b1203224bcc3bf0d7d07c60f881e305d118762c3847d0c3a1262374c6e90df925c66e585d292df0cfc3d947c985ba0b543e447a58f4a0b6445e47618dce16ca366c5870ec21b3245fc6e70b6d1f2e3e588be92db13244aa49638da6151a4a6c94d13d525562ce84fe929b14844f247cb85ba0b543e5494989260e92499c51b0a4a279a498c4ab095a) (ReplayFast.packedGroup 6 0x4da302c01b005e0d4a2e8c031005e249a1bfc37f0c0d15be02684e30419154e52e8a5a83d307a4113453f87fe0c3c00743fd8a421b3c14586d4856b18bc29f406187fa0fc425d4015856e04940308014824b0ad415b81b30249154602d81848a0f1ae434984df055610e20bbc1b902ed14160da8453112913e61fc884289630fcc182836688c7036c03c417d88de05f4250862a88b3105c22c400188ae0002217c5f700ed10ae27d8228838b163c0e24085807e0212214c0a515350d362508a7886971714319430b85aa1e22176c0d30c150b160308e428013018400442b383522252110c395007a01da000c611071e36b42728011000218120f8c6b909bd074e35a85b282cb023404983e4829f0a8c467411789960cec27140c792e60a12055ce0d0015005e27c857c800f1cf400b8007018e1ecc1a68767040a1cc4055833b099212842c0811b0346074c1d3811710ce16ac2138968822f1c8c00384a10e7a046c0d18731018e045c299897a822f001c6e680c70f66128400b873d0236068c0e9834d0ece081439880ab03421a7c0b2846f05e226c434540ab85a6046c2d580ab1545031e39180170e7a031c1768205000e1cc410384a10ee1031e00384a10e7a053c08b8021018e219c6ef8acc822f005c00387310e7a128419d802b069a109c0198117034204045518edb04520b120a7c017000e1cc401582d305e208ac15980170e7a128419d802b069a00cc08b81a303a60e9c25086328057133410282e8804b07c410f4007802e1cf40038767040a1a2400387b3004a0ce425180170e7a1d143b381b70b02024c2838767040a081c16985ab0e2200cc4758ed316f9009600384c90cd21ecc00b8767040e0d4418380250056193c6db82050e7a1604185821f04d206dc28386e9044221840a7430b800e13243d980170ece081c1a88307004a00ac3278db7040a1cf42c085c70d1206dc110830b1bc610bc28482c10a6625ec3318166861714142d489e684430b4c2d5842f057214120f7c1b91bbd001e39e8017044207bc10286890e7a088425183e704421cf400b81ef036e0814103800706720c2c2518765049e251c208818508560d2a185c49504822542110c30b000e005c39e846310ca247c2718221100a15e41028429155d118e1858284869705fc374872c8617001c00b86cd040e193c43288e30442118c258422185a60bc43a78d42832306f40cd4007802e064400389470aa615442a04191802e1cf400381ef032216040db84a3092a218438641ef8946160413682ed05260d2c0408499005a172c09983a7029a246a0c8c007002e1cf40c882050d12001c251873d07ce1cf400b80070322160410383390dae06dc251850705a62b3418581ef011e01b415141ef861615ec37441918946005c39e858104d609b417686e105260d2c040849903de0c2c28340078e7a005c0c88647000e08142c0849510c2088413481b70e1908867708688800f1cf400b81910c8e001c27185790ad61b5c1858dd705e2350c110856f15550c2e169830b1599001e39e80170322191c103858109c219a42e88269036e1b5c00346e985a616b409a846902aa2a7a2e8cee112be154a0c8c1910ba212544308d568ba3064400b86cd040e088455586d70dd217444f989588ba327f42e846e98c9e118c178856f1a851b3600b873d0c8f126426682e88adf0b540dfc2e5110906460df8647002e1cf40df82ed040a081c555856f092a2184344825d036e1b5c0c88ab103cf079c34ac5410a9d1a2610f82688adf1cf400b81bf05da0b4c27184298aee15e4515815502b61b5c0cd830b9db615ba176c26b04fe133410f42cd8b5a10a20dfc1bf044323dc16688be837f2aac18d82d3002e1cf43448031003e0c2c24c855504ba06dc36b8463092a21846e986e70d2606440df810b08760bb20c8c17f032207440a082d505e61d7c1104689802e1cf41a8801d040e126610f826a85db24c46c4429f8d2a1262055c711084d005e55d829f002e11bc06f8347147d005e14f801714ae037a00bc29f15761cf406f80ab069a0cec047846f002e23440168ddf0372046c0d1429f8d120a7c36687b306360d1c4388ac31ba61b9c176885e8d9b0a7c55d873d0d9a0d1c1f346cd90e21ba416b874b05b6215442886cc85db0bb4428c74b10d60b6c42842ed880a24dc4fb8934830b024c431414f80160614704814e853f24b455d873d05da0a7c44083e285db24b455d873d11020f8c1764881910215444224acd833e05340d04ac781760a524f3c49513cd2b0e16a82d710992afe16989f1892a355a4d8c9b102b635646ad85cf1a8524b64968a0515761cf44f883e2925b24b45028abf00162aec3194abf91020b8214fc7b3053e1d9a0e9c04f03a50bb6176868895772aec2aa42ed85da21c255dc4a309422aec2a78a67053e1eca496c92d05292aee3b3854f14cf299c14a4a0581820a524f8c8811089175e02185d6844335ac6758d2d19ee088469b49dd80b6138a099c133033e068c0478ab701f63a7402c800b10c70c2401942ed90c60bb24e7c2c709960c2413f486590ca27c244ac0f30249219650e89cf13ba298450242ed9132227444a82ed112d218e16d86e990ca218c25586e8859b1a4c4b0897512a60b344ad4ab7806200b46ef8e0901962926422800a8ee3109c3b849118ae6))) (q (q (ReplayFast.packedGroup 6 0x2ca425c8b70804302a4000814d0a66025c2c18581010e006c0178355015215fc000814d070a0b4c15780f90a6603c4010862b0ed617cc407812715a212e457740878a660004054814d012e021c606409781ba03645a340878afe000416982af015203e429980f100420e5c31585f3101e1dac0938af8804315fc00082d3055e02a40aa80fb01f214cc58f83e315e614ac31540018a66000406e8be2800302a407c8ae10a660a4c2c086d116be0004010802716fa021c59b806f01e215fc2c1816717c61d2c39185f3101e1d5c272408782260752000c0cb015203e457080fb161e16043688b5f0a6601bc0108027005a025c3648be9166e03640b3800117b21c8c04385f303b2203c5c282f9055e089a000c0d9005e006c2c0858306aa0e745ed800117c5021e2998021004e00b405480f90b021b445af80fb161e025c3648b3701b22b84043803b00be03c439185f3101e0c643ad830317b636d45ef409795c2157c2b382c917aa089c5c2823303b2025a054c53300de160436880f10ace15fc2b28101034a04b408481b902be0b4c15780a9154a2b54594803902460364098cdad0bf202d61f18076815314cc01d802d0202159c2b2812d021207042af857f0a6601bc0dc815f05a60b3c15781a5016a03c42c181310286198c1c280a900ee1b7c57741438856153a054c1010ace159409681090a6606e42e481750526150c1c280a8820302d429985810da200b4110812f028605240808227166e06745878b5f15662e140c0823305561e0a110c0f10b021b4429980b50042009c5be8131005e006c2a1887116e22a9456a803904420e14439807716d217cc407875b16ed08861f485810abe15fc2c1856506aa2d941ca82210bfa0e0420983cd16da12541ff846c90e3159429980b50042009c5be81310abe15fc2c188710e96153c201890a8e9714cc01d83e900de00bc00d85810b06150c1c2887300ee17f41c0841307961d2a438c53301e202d4010802716fa04c457788710be6203c4398c130eb630d2439c4030a9d21c6299872387c618aa098c0dd01b22d1c0ad8be2816b04c462140b1855e02d405881b30bce2fec15d8b948cf315fc33c41318abe159423787230262119a391c5330526093c037857f0b0621841c287230b021b442b3856510e204240a08b5f10d62aca438c82502fe063c2748a5f14da21ae3b580688e4711bc2c086d10afe1c8c3b58aa716bd219e391876b15aa11545b4476b8afe160c3b5847108f2236a3b5c5810afe160c23884790ed51c8e0348ac109722a82299c293003629640408021004e153c4338533019a04b40d284eb070a03c461c876515f20abc09186271dda1c8c27d8c1b07da0dac1b484550602310c1d18c0c8e47157c2b385650e460b2c0e081510211219e52c802d0abe159c1148765025e0b2c57c815102ba31245648c4310ab114c03443ef8afe0b4c52040a98b021b44054803b10a902a606e80770bfa0e0462483ef005e006c2c08583096e104c1e580a906ae29a41e98b3e90cb3b2c2094863879e06245a1485580722a92428c5810b0609ac3798a448ecb15fc3b246f38062007c379460d8c1a04a21f1cc3907c60e4c1ca8c4314b2212e0ae8bec87c70e141f1877301be210e60680550e550f8e1c285c90b02160c606834f10860f8c135830906aa007410f48438b9216042c1834f00b60f8c1848354906b1acc004801106cd207668e8d25046631ea000c3ef0001201617288fc8ff71fb43c5881c8f630b643d847e58f9a15523e8c38f070e32023e6c0ed0f77013c040479181760234048829b04d11e3620684be886f105c23a84368f03127c1a381648e831d0410447778b3a24923a5c357075108ee11d82ac8e7b00c401782a68e5b12841a5470b8f1a1ee21acc3e707c60c6c1d783588c9309ac07480a886e31334102864883770ca43dc40df94b2037c61c417d9dbe05ea077c38f072a1cf460d40df871e306a034c06901be2fb2034c46f0afe1594034870b02fa1dda06fc0df0e9e1cb4237810b0abe15943c0874b037611a41b880ee8e97160c3c888ab0e961e462bf85830f22234a3c4c0dd01b62f1a3c0c72d02ae1e043a7857f14b22be45e7803901e6036c3dd40df8b0615fc06f40ef8b921c9c07785e90f111eee03b85f3101e049c15782d28f13157c2b3857f0d923cf44cd47818e5a2fb40ab8a59073230e23b8c0f3024d1dae4f181fd10691d961698bec8e9f1cb40a08bec8b83016c2e083548e9715fc23e82d513510ef61ec83bd09bd1cf6606805b0e551cc60ec821d84e20872396c46f0f022d1c25a84b918690f6e1ed83568e4b16042bf87250fa11cae2c085830a5906ee2af85650376119a392c5810b0611f43e640698abe1594034806d08d117ae2e485ea8e17160c3b5870b021a1c92391c5ab059d13c62cb84f08a27131c28c85128627160c189471181fa00ca386c6670c6916ee00e85ba8deb127c1a38252829f053c01941b18b02065a0d6c1ad036233ba30cc1e10c311ba61e8825910e51b565248309001518f6211863c8d9f1eec23f878c8d9b107c37a424d8942093235ac4230e5506762e4819c8587078416182268d3f034403c46898312061c678466990761fec0ff87e48c9f07e40fd88ee8c8f191c44681f910b9191e0fe81fb109518ae01d80768c2300dc03b460b820a) (ReplayFast.packedGroup 6 0x1ac160857d061a0414213842c82030c141b440fb8a8a1582066c06701da033207cc21b1c0201f206ec30d0d51034e0608080816b037403c40b194760202050c05100ff0b5c449407b927e0b94483406d92820b94484406985461982028c2d505b6217a010c0d7079e0fac4328098800300840008051145e01b40a6815b028228945288a2900d2114c52a406d80422904028c051000201b40ab815d028a2a845a58ad100d2114c5a7406d80022cdc036815917cd01b60288ab300022cdc034813f15c2114c5f44051800205440a58b36800300842bf8001055e0b4c1f7806d02a6014433c406d8afe000415782d31566093c0368a7b00420fbc2a18be300f62b840a3874f0cf101ee17686070702180c72480d30afe0b4c2c182b30972113c33c849507420e8c1c28bdb17b20fb42f1406d8afe000415782d3156600841f7826316be21ac4258678800300840008a4d096e2952000c84b17da00840368151000215fc16982bf00fe2b140e3855f0aca119c03d407f8002071c03f877d186101fe0a8857f05a60afc034844f00f715fc2c1886100fe021c433854f080601ea043c581002501ee21584fb0062003a000c021000228dc03d8b95170a05440a28aa915b201a42298b9680f705745c240018042000403d808702922902043c02100d901ee000813b028a2acc000813b028e05140108be7038e1724141824f10d62d7c763825d034629ec5d180d303120bb401f82430e4a180c74382fb14ea1bfa03bc1a908aa04a2036ca5109722932000c02114b20004036815102ba093c03d84b900ed01ee5468af30c1e2b1203bca891582183c577406d8042157c2b3824f05960fbc53d8ae10c1e2acc0a98be700a312e45f14001838e157c2b3805100ee159c2b1826304be07cc2af857f05a60b3c2a7802100da0004201808703822964036808d0b9201243b98151073e00cc0ce830f07be0392028c25f004201ec52c8bb715f230e460d8151011209dc0d480e107da0144564407b8abe159c03bc2cb0ec9014607982c4804301ec06c8bed0afe0b4c05882bd05760abc03b825f004200041f1862b0be6203c710805104660bec5db40518b062b640bc82f915522c1c0c9805080f72fb42bf82d301620aec05082af00ee097c010803b16622cb411982fb1c4217cc03d40b181422d4c5f680b102922be45f680b102aa2b2406c80210afe2fb416982af007604c40bc40b180ee097c5db807700de15fc5f680a10042097c16980f901f605842c1800100a2064c157824f03b602c406c80b481632cec56880b115fd02d605a8c00816302c417c40b58042076c01d824f0ef2192c2fb80b481f70abc09e82bf15422ab455a8aa901b209e42f340f9814215fc5f682d3055e01dc12f802100de042c0b082bf10d62d2c5d88b9501b209dc2f340a197da15fc0a0815b029a0b4c157807704be008412780a1158a2ab454c876b03b603e40bf818f02da2a7207cc727034a06f40948ab50163187c731877881432fb42bf814102b60b4c157807704be008401d805f049e21ac5d88af30112076c07980b10246187c731833301421c9c0de877917f5028617f85810b060284052835718160c041818c170782309203dc3e300f501de010803b07c603e406e80770be6203c07d8a7b0afe0b4c08082af14be047c0ad814914d205e4531411f8202297c4358a8c820315fc16982af02aa04f40a68a8d14c6050c53440fb81f203741f18021007601dc2fa8e69049e1bac04e83cb079e03ec14983e3049e13a40bf80f901ba008401d80770bea39a404e86eb0be6203c000857f0b060b4c1578101024e047c0aa813d029a016459f8c0b15ce050e3b5812d835204a2093c3e3049e03e406e86eb079e0f2c010803b00ee17d4734809d1572292c55e410182fe0f2c0c481870202218c5258b3e8203056c412886b163d03ee5ec8a4b17bd03e61f180010b06093c07c8101023e007c02c8a9301a21bac1e580fa820305fc2748a8881f32b041f18293049e2a24274817f0312061c5a38825163500861f1802101f22a4a054c05b06ad008608080f900420974379824f0152049c1e98c0c824f037437540a981ba16042c1805b0151040607c802104ba1bcc2c08583049e0404428805b070a0d5c1e58a8902130344375410187c603e4544824f01a21bac07c8a89079603e4010825d0de603ee1638c2107a23022010cb7101f229b41f180d1049e13a40bf86eb079600842c0858305260f3c1e98b6d16ca0c241ab8059154a061c4128b0281f3098c5bd405180a2047a04bc0550b02160c07c4021804203640688b291d8e29a2010c3e3004216042c1824f012e2dc46048ec704ba016c54486f301531c3c3754097804200042c1824f012e03ec0548b3f150213a40bf81890c022ae2054c25d0de616042c1824f00b60d5c1e580a90dd629a2054c58100b6160c12e86f306ae0f2c12786eb015103ee2c18b2916ca29b4274817f03122a9402c811e81f30c241ed409784c603e45944021849e025c010826316e203e625b8b768043093c04b8021151202a625b8a8e8043000412783e3007a02a40108b70815300f42c1807709d217d40bf81891cd2180404e8ac0812f00f45948b471d8e0e54534802180420272043c58105262df44e9808d0de1008621786028003160436880a9000205340aa802116ea)) (q (ReplayFast.packedGroup 6 0x1d9c1aa4013809e0e7c0408307073e16d4027872b00ce02ec06082a3050e088c164822509ee3a8403b400980ce01340f080870012020411380bb01821b5c2d5801309ee005c18382a30066088c09780dd00ee3a84034406b9aee35f41c38d848027022c02681e1010e0024113808101761b5c00984f5036e030474f80170b5601ac104824f01060abc233877302a205746768d15195e183c665408b83c200240db804d01021b5c0098017010e089c05d85ab09ea030474f806b0116119c680804d0412093c157877319b2183c653408b8116054c65e408b9aae020e033804d03c2021c0048227010202ec23786d70b56004c27a81b701823a7c233801700d6020c106808b061a15f4241842702c60b44430408b88de0ae415182eb022e2182035c13500d5004e0f0804d044e004c36b40838b5a11a439485730af601de166814e804f009c22b84531abd009e6b084551ad5008628c8846801300240f086d7002f013410684c90add004e0f0850904190026059800919d205146aa4009809a07841068ee506820cd40f08013045213ac0108077070a0e7c00480b3016e0fb4041808f011a031474f80171962339466b8cd5199e326408080e3007e09540c384410ce1005e02680271bc607841148087026a0b04216801681070cd40098de303c208a427a802100ee0e7c05980b7009a021c033877b01060b0c082800b1349020e11484f509d60fb4032838515f6339466b8cd5013e022c08080e304de333c72a81ad1cb1004e0f08de3002608a2010c1e1009a1b5c6f1820d00260cd419f8083009a02cc0618de3001207841068167049e1b5c00984f504c6021c010854309a100861c2806701c204fc0558cb11932339404f803f199e061c01040e1870a2d5465a8c9b1a1e027c01f86890041030e1d184b9138502de67181451a9d02ce0f0822700120e8c1cf8385009a078415780b3199236146bd84550ee20834313833f1dda12c46c084f10a1208a2059c1e104520e8c1c284eb01660fb405b86271dda047c1b584551b1102de00984f5055e00241d1804d010e078403382f9041a02dc3b88455188a027c67c40b79596027c65940b387460e7c6be84b31afd027e19a808f0ef6041c4d2408388020b8203bc04d03c2083419f8a4a801300240a88d54801300240a585351bc60e8c1cf838500ee12e46be407781e206a415781230c4e3bb4152804d03c20fb411484eb06d6115462280fe8013019c0f085510a6a378c157814b07460e7c1c2804d0a66023c36b84eb001235ec6c083f300ed002604f8083011e054429a8de3055e052c1d1839f01c200246a7409f8dae13ac061808d0122023c29a8de3055e052c1d1839f070a02dc03b8d7b013e093c3404077816619d46d6807705f233e2059c36b020211546c1409f816634d46558d7919ea09e41e781831ac6069c04f400983520fb400482c501ee33e207fc0ff0d4e083229ac13b02a233620a5c14b02a23402299c77b0419004e299804d002514ce284839f0f6514ae20689c50a95091616885a104890f761ee861a8a27162428944f980a60832209c9f905aa104a01cc079006e00e464b44f1880220da26dc4c303fa136a274c4ab094e272a272cd971b36174a26bcd51194e34cc6a48d1d0be21ba224ac1ab036a334223ac4751a2612cc4f0448380ce012c3884475896a278217fcd891a2e12e46c3419b8226066a07dc3f101f50bee17f82fa888b1114015877a88a311442298cda88db20144a9446781d602b213fc1f504fd11162718631040e0a1203ac0d100e910be1c2807888570a6c132441385ba1efa03dc07b12ed0fe645282dd0f790fbe25687fc823b045408e8032843716a410d411f87f2047a004c0e100110fae2c88a388533123c18740ed84be0a62058c0ed0161028612780a087c703443084037806e1a7a1edc45109f10f4624186508743169429a4381938e12b44e640e781ce186a1bfc7331a950df6194847d0e190da617e891486cf24ac2db43578abe0a5a1a1c2970a2e080a199c5c506250cbe25086b4863316744348de30ecd0c5e24983ac86230eb429e83aa861f04741a1826086131aec2d94305898613c217fc2ff142e149450d42ff8a36148450942fb9432287c28c8a1c85df0cfc27142d78a3618843dc42cf8e7a0c42165c4c303810b1e20a82bd86b611a2021c043065e0dfc04d42918b4614dc14b4259867e0a12128c25104b220b213bc311044509760168031117a18dc1aa425b91820ca446142598db60944191882684a3111436d4243908a0f82110c2ef051d086e2448290840710342a341f3862e0b1a0edc6b90cae1f3c26c41d583aa33ec69084b71a3d07560ea81db046633f425b8d2e83b731b425b8c9483ab1c5469541c18652135a0dec7170dfd037615c82251c6a1b5446780dc834b0dd4434417582ea328c64e8251193d06761d986290d99064e21186f483231214326418f8ad618e20c4c47513e9060635e81798636121a0bac1751a62096468d417584b6095468c416d838206420b3c1e10dae082c53787b2816b11e423e899e807b00f41ca80b4828707a46f1826a801b08cc0ec803b016a080c1be85fa80130fb40d4838d08aa0024006883480130e340d48455001104c627b84fd0af9005e27a8016824f08d4231400980120d9a08fc45706d5003e201800e80d7) (ReplayFast.packedGroup 6 0x19c034c4a304860bbc12c84cd121a0b141044067800a001c05b80610b5e0b4c44b858d0b661b9c349806903ea01dc18d8a4b00cd01de2c685b30dda19143d98d4909c607cc6a883cd0766239c3fa83691b1d01a614289cf0636019e6a8827304c9018605b80050b1a001c033807700d20b6416f87a300c20254207848f0f2d01a603b8347093e01a203bc58d00ee1e8c209840d012901de2c681af101601dc04a4067816e001400385af0296019c24f82d90b1a16cc3728d990f3617541a587a680cf127c033414b816e001c0a582d90b1a16cc37386a30f361e643a3879c829700142d781018942019e0d78242800b001c033800505aa032623e847911a500160338007019202dc43a858d0b661b9c36584c50e16216c31180470b1a16cc37386930dca0b643438705000a1e6a064c0c90321001620b8321086e00141b640c980ce163400385b30dce0b5442d81f50e160c6c36584c5014209dc15240b785aa001a04ac36903a5019e0038095061611bc2c685b30dca366408d833300ce0c6c35e80b6812b001c185858d0b661b946cc8333012a02de16a82b911bd0256199858d0b661b946cc870b06360b5404a8a5310ae10543af85d5078636fc1c388ca816b0b6423c879a812b0b5444d40618f020dc408086f4800f0b040308007016a24e449d858d0b621b9c3498db9082e0c6c3d98095082e22dc16680c8812b1ecc14e80c9128101862c6800700c202d405085b10dce1b2c13a80a51342269c20b862c80c3001c05a81910b1a16c437386930d721bfc0c482ab127216c4373869301e210dc4c840078b1a001c6c8876114a60c6c35c86a30f720252003c58d0b621b9c351811b00c2019c18d870b000e025643781af1326269c3a389aa80c3123c003c4a10b0616bc1998095000e01841a3891110ad0256199858d0b621bbc1e2811b012a279417089a710a626dc256814a812b16342d886ef078a1b9c351809505c2269c4db83ef132502564c38983131e12b4366898880d31cdc05040618b1a16c437783c50dda17bc373840502fe018404a875513221d4c4cc8069081e37742a3854d097e12bc17540958942046c2c6898d14ca071c0d1809507b20f5c18d83b310ae22cc20a89af0ede142c05b40618e9a1d444c5898314ca1e34101876d0a9a06ac03082eb8a3e385a170c58d0b621b9c35c84a1098a1af438c831b10ae1054050876f0e6e22b2166c29d11250b16251898104850b0e16c878285831ebc449400d98f600346aa42b98baa23c2152c89901e2225a151c2dd0f0d05ce3dc831b098a1634151832f054a05cc456837d115d0a9640d80f110310a8e26282a302e61edc45642a390321c6440b41fb8f161fec0fd884e831322c44568189115d0a2633e88b684f324a445a427590b6131438580ff83ea0c6c13b40ab8a2603fc055420f88fa034a077c38501dd04ce2e3813282e3132c10740498cee006c0b885c70092012c48d40fb84ea03ea13bc0dd152a10a2139ced91b722372137c80b128906460c8893e84cb0ecc46a425d8912289a113c51b141506960158227034905d60ba8a310f85095617287e880db01b44be41c383861192125cde30a05028602880a1109906962d481a484870d2c00342198ba20d42107c33909c507b608781a283d70b743ea41c181820c420d7c34114a506b60a883ac834f003c2a74107850a0ce40834193890a064a0c8c2d5113d061e33286fa830b01443ec411d893e04041448253066e0472080c49f084a040408e834904e5060e13384f904d105ee0008e0e82eb0b6416e88b4804712b423c802282db042c12641678ae617b20a7c1f5029d058e2368934829f0c6c361414b897a1a3a09dc22102da0a3a074c0e9053504c639e8276823b1c7408e412f8e3a1112091c71d0721047e38e8630822f1c742f5410f8e3a25ea083c71d0c6d041638e877a82071c7436440338e3a00ca080c71d084d03fe11f82830efd03de2ab81c081e3290c31a40e183fa0d8206ec0a504d5034e52188be81870294251868f0342126401681ee816f102c2d840b3842e0862058ce210be6049a055c5890a320c22013c02719bd027e28b84e4811f130c087408b804e3372041c083192221fc6bd40838a4e1f44644407780ee252c206894e80ef1024207895680d31474203854680cf1284139404d879e05ea004c00909f6153a004c4d10011004e6898cad0c1e3322004c00900ce004c3b9820f07c213ec02680690496135a034c773001209b2033c009002613ec026877306f2019c136824a80cf099412183c109ad01360ae801782ae11d417f40138012013c1cf830700260204060815102ba0a1c026822280270c1c1cf804f00ce004c03b8017044a020405d812f0065005e004804f073e0c1c0098077002e1cac03482230276051c06581370206182c14485c7026101a61cf80b1002601dc027800900ce0de40344077873e013c39583070012019c548828708c2117c062813b026a08ac12e8dd90b8e0642009c39f009e1cac183800900ce004c03b81af15220a1c208852f018a032c11581eb03da097421189eb05ee35646a18d5b0be2173c4bf4077873e004c058804f0012019c0698069860e005c27e84fb0e56088c2118485009a04540348dd900660614048808d04ca05d42f8871a80d30dbc36a404d802e1d8c3b38352802f)))) (q (q (ReplayFast.packedGroup 6 0x128c08342c580b60d4c24680a8808b011442042c38f661d9c18c805b0b79035e1ce8318808b148428d883e808714146d783da8023175c30183f701ae10cc022801100850b06079875a841329cc2aa41d187960d3a021c3d3008504ce76f809c82572b2c56485ca820f02941ac408b8b0202940458da10ae204cc271408b814a128c0e884870e8a1cbc19c808b0342030c102820913be1004095877e8117121c19c84a30e5e044c083403f89ba0efc01f4027804e022a15cc4ad05c60faa047c589011e20a2044c0890bc10a961058b7b054319a4150864f11722162150c83b0c9e21e2123c01f048e02de2e28773010203046f280b6853f13242ce8de30a0108161038205006503fe07f8c6c846309c4118887683f707ec3fd88b503f221b214cc4d104d9015602d805509310a2616a81fd104102be18a80ae84ff20e42a7427b86520b5a13cc2f1001504c6098822284eb130c279402788a2009a139c0bf053509963ff881484b3153c5338554831b173c0c6400d88d60032083c02b0066081c0834013802633a2125c521141d090e243894706360ebc14f4233864e23320c3c18707d508ae20b859506e507ee26a81fa831306241ef40c981961502051c3550192028a113c15b02aa1a3a104c9e91bbd00c6018892284071bfc45141f39ac613bc6934193864e064a0f6c3290871063e0c786f683a717a40f641cf9a0212dc6aa41cd8d721bfc75e41af8fd60b743c240078d720ca400341ab96f62e6c1198a58834b228c0fe883e8347222416e87aa82fb0b743d4407582fa01d20c9c47f1db102ee04183a913c90236048808d017610aa0c5c4a700c1062629f83a483031b1c2a7417991fe0b9449b416b82d624cc4a6417392d6240c49d416b93de244c4f6406b80d605ac6ba838d1ae505ae1c983891af5052e20683bc827331f46b4838f1ac504be3248266823f258449c82e51201045628c8226816f171c00586d5016d03fe689838f1a1903c607880ff072e0e4c64840ff99020e646ba40f78812103c41840f19aee36141ca8c9281cf35546a483d3194d032602c8354816f0f9c09c40b589d20e0203bc37f00ee1d7463b40ab98f635541c78d4e813f1b1c511409987061a4204ac5190fad01de380838718e5018636c854c808f27ec3814005800a23ec16a8884807f155c21c4005800a3b3a003c0f70a0d00160508095000a001c0238061007e02642c685b30dda0ee416c82d50f4611f403b4095807e001c0028047032601842c682d511322294055847d114202544b78067881e2792030c09f05be001c0338060813f001c01f80610b5e0b14185409983261a1a030c0a1008f001c01f830b0b1a06040c8403f81420b0404f8005000e018402380990b5e064c01f896f11da241204fc58d000a001c0308047013216cc37783c508de122404f868f038e02d44e484bf081e262205ac9c9135d02660c9893880d3131435e80ff0dfd00fe2c685b30dca00fc05589c91359019e2d7806880c3028402380070b5e01a4160404780c200140038047000a16342d782790d0e11f436780b50f9101860028007008e121421185df093e094c18d858d04f21f24240870a808f16346e685b30dce011c4d589c91341011e35c81790f7100fe4d188bb135e03244dc4007800e00fc16f400d81ce09b2003c03f049e00340028413000e0b6416a8707090211f43d88687008e1e7c1e88115025d011e2c685b30dce1b2c35c8705098a1af437f832b063e03c2003c03f08260034002858d090211f43e4868708460a64003827907a20d040d2810b022a19ec26385b30dce195c36580670766144450185170a521f2a003c03f0b1a16cc37386bd08260c7c35c86ff008e093c15186cb0d461e5439088b30766001c210816b093900fe00680051b9a00fc16a847d113100fe006800508fa0182006c0a1016e00346cb86ef078a1b9c3498405000a093c2d782d905aa104c05a82d30f9210244c681cd1aae1214343832312420f6421a803f013210742ec40f18f3a0ecc3f380068193131c20c8a34816f02dc00682d5000a16bc05a8897113a29844f240b7801a001416a8dcd11310036050858d0b621bbc1e286e70d261014006824f000a104c05b87c901e21a1c19180c9087503c620987c9081212142d782d31aa503263fe8409131a0f640c581ce816f02dc002400d8b1a16c437386930dca00340028061059a24f420c8ed906da131c14481a513ca0c8c49b40b78b5e02d62448904813f1b9c34986570216044c08c843b1b920c6c033c8b30eb226cc08f827e80c3373449c400d814200142c6800d00c209e434380f1082501860c8858d0b621b9c35c8172801b093c0028dcd082605d42c6870b063e216c02385b10dce1b2c26286e5001a0b7439088b30766001c21082a106d900362c6870b063e216c02385b10dce1b2c26287090f2a1f043b783b30842001e3118a8b0bba09ec31f4005816e003400280070192120446281af016900360028007001a019c03080b70b1a16cc37683b90f460b6403bc095081e1e5c4b787a1145a1e0a030c06700c2001405085af05a626044f8400d80c216bc0508abf000a02dc03b80070b5e093c01582d31aae00340a587b30a620e743e5809f0495052e2d782d304560b0c3ba867a801b0e1426a87671a3a0a1411583a3001a349203bc0050b5e) (q (ReplayFast.packedGroup 6 0x1594003821b13ca2b1c50285810abe15fc2c182a1039612041ae8117023205546188469072a14b4605409193ca16041058583166e2f8c5208b5f072a0e3c0e58bd917b60d741a783070145020e23582af000e113c14d80e909a2033c048808313ca2d4c61c80df17da13ec15d82bf189e300457c83f10502039a041c565010502462b2807501070dd40dc40758b020284127858313ca30e45498a59072a03bc60681ab03a201d2010c5810afe0a92003c0830122113c2af862f0eca0abc09a8af9000e040c5a981a9025236b42fc835709a203a40568a5915260e141f140078106001c2bf853905f6313a003c5830022020c2c08539189e05ac0038ee116f6024c04a800501f61b9c35c86cb059602d445181fd004102d6261823f0b92149428c85150f7223e44ed83af063607fc1f2825f1105025606285250a322842049c583002214e462785810126031c50340939dc22dec11f8583002214e4627816b0506172400280fb0dce1ae436581a50f7206ec2ee831b016a0ebc07683e4800f020c2c180110a72313c0b582830b022edc04980951146281c50a82db0b0e3aec43e86e7000e0b744ea87d301ba053c24340958b0600442c08095018f045450440958b0600440b5800501f61b9c37686b90bde06ec05a80c7012a034445240c78a1a001407d86e70d7213640fa87b906361b2c13b863b05b6228205ac9d9149e275a04ac1eb05ba0252049c5830022160404985250a32284447c800501f61b9c35c86851025024e2c08583002203140498419016903161258a0c816b228c2c48005098603ec372836d0552367a049ca010a4227fa048c091012603145db8c2b0a76313c2878748815b30e452c89e501be14bc1ca8c0c81070004050404584f2091c769884480231e4c0028011008a028404580fb0dce1b2c0138531052e145c015867f01063b3414f89c08107228c14f801880230114050808b004e09bc008802a808b028448b847d0089015648b820f0055011648b819101a60d9c18d848700570b2444b400982ba0022013c59b0b4e0a8a012c0f7100d004e013896503e635c2007c0a10aaa0a4c0078571004a004c1428045005609ac1ee863280570a14015808b06260154063404580260a1401282e3068a04bc007856b1b82004c14283a30ae200ac2648229093206c40f74013801e132426584e10026029c0d389488027003c009855504c613842a784c9008a03241798a9701050116007856b0492370454b81550275004e00784e10ae216042bc856b0a9e0c542aa826307c218cc6e084910949003e3c9808b05ae138c2c08a97015a003c2e2859b14d60862007c4e3015a2a5c6e382e906360bc402282130b86004c19a80b50a9e145c00785550756098c0ab819b0aa605a40b9811f08e2061c24d8974816b138c19a821305ae00ac0f340138426004a022ca971b8e124c022801384120bc41748555002601b405a40ad887a0d32019c4cb005608140198055050902ae0da80ac8027044405a8265022202d40b18ec7022204fc11680ab0d1a117412c814902b6055412780ff05ee085c25b80128107044405a813f0106058a05ac13f1b8e35bc09c80b4827f060413f83770d2904460db87cd0509043e0e280a08023004407dc2ef0c7a16dc07ac47d122d03ae16780fa802b0b3c00a40e7859e1a62056c2cf0d65021616783f480cb23a4463403f865207f401f85590ab613744bc81ec80c7096c192823280870e842e285e5055a070a00cc9c11139004637685ef068500260048d5501d6340425b8d5880131dcc6538081015a1eec0258d1d1a9232f46ac80091a9e019430180111aae0564680808505da3bf469c4011808612d466c813f1a0100266ac80810096006c3dd8773002200640bf80088033352465e8d570866329c00c813f19b2141430f861701ea05dc679401981ce355a008cd5902b2073a004c2cf1ab202040258cbd0f7635240568d1d006a007c00c8773194e004414382230012113c692806303b2043c6ab814702b2336424a8d0101e60acc2df861f1cd2185c39c831d0221043e6ac810f01cf12d4680401182fe02043dd801d0ee6039c6a780111aa9019672a8e4907b6355c0a382c119b1004616787bb1a920c040328081009632f40568d1d006a1dcc65383d30bae0e1c3018807002219ac6ab8331028e33640fb80f306c9039e1f48d49194e0ffc2018d511aaa039c18185d70bfe0f241dd821f0be10bde25b8d2a85df038c2db42cf8e7e1c7a164c2d5126d0af66e68792855b0b3c14342a3800a229a147c0050f4907be0ea88c8838b022c3c941b989121e3a0b7c1e109f100fe0fe8329055a196432d83b1007d048622e8a9101e102de14e85970cba0e0c51a82b709e6105409082bc809305bc02480b6832b085c0e2418d911a04343d6410382060a3a071c4791136035e16a893a81ab184c07180d518a902e62388186808b1ecc06b8044801738340f785751bee15a41648157017200bc52480c10372002c4b3818d032908c616a82a2808b01143d982eb06760b0a058c03b016208c214fc4c70df101163b38171053d0086420804500410bae14f876685c70bbc2b5892485c308b469240d191e6152201cc0d10aba00e2014c02900321d0216bc9dd05d10b3632387e90fb607fc40141f98fba20f443d81f911e1072e0e581fa820f) (ReplayFast.packedGroup 6 0xf7407281c0815f001415e801b093e110c122804f01620f7407280bf018202bc0b040b1800a006c122849f057a110c027829904da0584139862f015f04dc30282130621013e00282bd031e005c02c404b8b86001200dc00504c20af42e18dc10b3a06b40a8801a80870c3c02782610096010a027c04f057a01660028dc10b3a006a021c059008502b6034809a814b013402d8ed8813b027463d406180ce0182051cd131a1a01cc636409d80e6355203ec38500f9026e1cd89e4812f0e1c4f2408787162792039c38f13c901c603889e480d701cc4f2406986c6279202ec47713c9016e23d89e480af165c6e240018002169c53f800480ab0e9403589e4803704844f24001800a166c1248dc10b8a14c400780570002006c53580110b8a0152000c005014e166c298848b0002088202bc0050b3600b46e04055810e0d52016c4910009004604f815d0175002e20489e4800b229c00285af0022002c3c980a101161a2c0158ecf020200b448b40058022002c050826f0f26022c00280fb0dda17bc02a88a30d16261401540558116001407d86ed0bde0b5449b868b130a3b32021c0f113c9004600580110e5a1e4a005c00b032100b630e801880171e4c01685730626002a016c0050f26002c08d802d00161e4c07d86e70d72093418d87b90512228a016c0fb0dce1ae426f831b00161bfc10181db02da3af2005c055012e001407d86e7005a042c0ed81fd001618f44048043005a042c002809701f61b9c26281db00321b942c5841f00ad010e04b800501f61b9c016810b0512076a016c00501f61b9c04b86b9005a07f40218097005a07f4005805d1022131404b81fd000a18f44048415012e001407d86e50b16015e154836c805b028400280fb0dce025c00581cd093e029402b891b07ce00b418d849903ea07c202bc0a5093e1ae408581db07ce0c6c3dc828880870c6c3dc88108017001407d86e70d26002c4f280190326025c36586b9014200444ae89610b0e01a43da400b8086002c00280fb039a1b9a021c00b0462025a005c00501f61b9c35c80a109460294021868f0342030c0fa86ff007a002c6d340438142015c04b800501f61b9c05286930216076c0fa805b0086020a02dc05b05aa24ec21b8916812f001407d86e70d72080c0fa86cb1146028426287b9063609dc3c94095855e047c19482af012705e44ad405b8f26373407a8dcd0022071c39a801909561a2a026c32313c9010e2e38499156e067a00ec47313c9006e00e801b003e0134153842d00b50006000804281230004098408f800220ca043c0010ba1020e0008da080f300040cb4077800203f203ac00103c9016e000857c80270bc4009817300da129c0e4405780ae059c400405790de0a3c02b85df067a123c24f818880af000419e848f093e059408e82530af615dc2b9856d044a02bc1ef404d803a007c269403d8002172a01cc4ab003100de03b89e4806b2a1c5414021864e2792000c00117da05440ae81450b9204ac6218af910aa3122000c02100021552011c18d123900860008bcf007200d40118021006e296461c80010f1203bc00085810416060c0eb84eb00fa17cc710821d173500e6010809b14b208d45cd403580021604026820b03c63ba4127860900b600d45e38a3d14ee00e45e04035806a01340f1860900b61604105824f1dd2008452c8235172229c45c5803987a60e540844035809a3ba40f1860900b6015c01a85810416093c010800100ea035452c85c907ce16042c1803d17222a24604827104a20e1403c80390bf6194c146403d981a00f42fa8e69013a2a4a03ac001178e28f453b8bc1026600f2026c001179e00de52c80211736008c01081ab16f600ec27587311c4217cc093838501be30e4049803d1085008e010800114b22f3c61c8b9b046a204c2a28c4f015a0e140118615185600dc5bd80b1055e1d9201bc58104163ba41278a93006e3b7c026402380022f3c11a82710f122edc0ee8765055e03e2010c0010b0215fc10880210dc229645e78c39004601d45bd8267046e0a843f187e10fbe15140474075800216040f0808280471604127820b00e9008652c8087012a026c2c0820b09d6160c27f85171872306c0108b7b002208dc01d81f9004609f2043c09b0b0213ec52c8c39189e017c2a28813046e2fb45bd80ef010e05bc71a8091181a2a4c600809715f1025652c80951835025e1e981b301d5025604d84eb000230e406f89e50752021c1368b7b012e00ec04a8c2b0cde3c4a04dc001179d021e02d8086812b08dc2314093800209b40504091800216040f082bf03d2020e0c1820a80eb2edc12b8b7a808306f411c4001800201040718bed1886056c41140418afe229a003c8730c5d00060208091000218bc3c88083000e159406680e90286097403a4091810615fc16985810b06082c5af82a103f60b3400882f503f20b945ea40418082020e0bd827280830abc003844f0b0215940418001140a3b8c1058dc3052a2b1c06680cf026a086c4f28091144228cc5178a29149a01040e581a90812183404d4091810600046e18ac7140a03342b28007026a086c04889e51dc60abc2e48093168e0e645a5815503a60b7a049c565000e086c4f2858104163b8c227858301262dc45368ad507320e540968b7516ca187c0aa834f1cd22a941e587388127))) (q (q (ReplayFast.packedGroup 6 0x23400880bf00060644178876705d214e476780330a36044c6b88d23199a0aac0564013802e029c49d401180061a2a002c793021e250c083893e8007031c042846f014e0064001826f000a004c16a829d12761664006893b083e245c0338011094e274404886ad0d6226d436e85ef0a16151a009c00d08de019c01180130fe21fdc00f87f28047003449d8917116a007e25380210d49004e237828b0026237c25380608027003403380610a9a129c369807311a500161378019014e021423780bf000a1fa4443888b00ce0a2c0c54005801a245c006826f00060064042804b014e02fc2e2802700260d3c00280810175004e23782db0022243c42e82d900ba1eb2008c06700420b5401186a48007000c008809907f100460018019014e004c49d8999005e129c008819d1379004e00680030032029c042846f05aa019446c88e101860046042804b014e02fc2e280270636021c05d40038032025c008800d010a011c025803d014e02fc033800319d2324468980f301b2007c648808508de02fc04f822d009e004c35284a9094e02ac10a89648023003404b8019014e021423780bf002224ec03a801f103d00460088099035d00460068019012e0214023804b014e11bc05f8025003e027c051804f1db21a5c1da85ef00220bf406740998b8a020a04bc00d122d024603384ba810f027c040c291012100b616a88fa801b00b4006866d007501f603e809a80d301a429288a280f3008448b406985aa1a7200ec021098600741154009819224ea002c00500110176113800880970574004404782b60022021c155001100f60a48008806f00240ad806e8047129c49d401f81a605c406e401788e2007a004c0d1009602c4004804b00ee005c01180430012051c025402f80ce002c4cc4023848208bc01780cb026d007e3208db88013005c0258077003e00240118047006e061400783a702fe093c189803d069e0944639805d03320d7c652405d98e60e9c0bf835f02be01e46524037803e008c023800f00d200c4025800f01aa012c02e803680d3007c116881c80bb02c412040479aaa011c17040238012007c1d38082803f012c016800900ee02c40a9815900ba003c3b980bd069e3554000800b00d2020400f824105e2008a034cd55001603046f2822f004501763b9822d1aaa349405e80478016031440989d7042e2462011c093012d0026025802d0012003c1fc8d5501be019a004c01701be02d400481af00460274343804701ae105c33d80e102e9011e025846f008e021c44f802108761a446cc869b1136012c23785d5095a02bc45b404791ea239447882170b2e01a4341809904e9008e025846f034605f444780471119002606f8017045a06bc692804b00ba068c0118021001235242e0881c80bb085c45082d500b9037e03b804a812f34f404b8d3e818b019c6aa40ad818a22a202ec917021a1f12001ccc91aaa05540014011905e20ac02e80ac8007000c6aa8cc902a2004202cc0011029013648b8021009a264a008c0a700b1000e6648d5502a2000c648400580220012007c00f00090376175800481ab0b1400240d385860012068c6730009027e04f8004819f14ac00240cd8632001204dc925000902162dc800480fb1614002406f8426001201dcdc1000900a62cf8004800f16740024003800a000c0378493075a0eac1838005000e139a001c0031a75006e3bb80048007001400182350052006c03b85b9102a026c11a80db007610bc2fd86530bea0dec16d80cc80ef124c002401b800a00a4001823501b60a0c0638815092601f42f980c900361554409401b9aaa332404d814d027a08d413880db00be006c6738d110c4a06a424b80850b2626cc291897080370b5400d40299992046c3c940038006232411b8d1e80070014037831719920a0c0018d2b000a078430c84e10dae167403b80290209033606d82711e020802063ca6b0009029e6e38004813700146aa82d1007303440668917019e034c01c86ad0d5e1ac434984470bde029c00282e50916031c064809b111a003c448828b0a99026e002859f004210d4163809a814f001406780a7000a035445a800f117624bc45140d5800a167c0108435082a122c234835b013500e60668917019e00e425d40d3800a033448b80cf14fa034c443893b095a0ae420b84bb0a2e1abc224845908b60d6c158844d098213b44aa88b681a7001453e80cd122e033c172888b095a0ae420b84bb0a2e1ab43578693089210d422c835b01a601a4010888f12da2232069c00506362522067c471019e1cea066c0cd1ad103466aa8141019a355406281490aa5033e064805a819b00142e68e951aa903260538004818f09543f640c5837e224a061c4a70d4902fe54b8004816b1b8c00240b189160012057c06908b102763898004808f008402340878b1e16444b2407580ce129c2ca806910921162039c0210ccd013e6bd80871921010e04e8d4e8037245c238893a802f1da400240139a5601cc694400d800a170c00b801300360032009c0051b8200342ce82bd0302004c02c401b800a37042ce82bd0a9e0eac201831080271f9402a400d800a170c6e0856d09420b7c00280430036006424f82bd048a013c009800d015d004e00285c70da2083403a85bb03c2078c2cd859d016209a4139862f056a04dc29e80128163) (ReplayFast.packedGroup 5 0x245c010801f0012016c0058997001a245c00c881903fa133a004c00d0322245c01080030012003448b801313390026006891700420064006891700b6029434b83b707aa005c4df4001817e00740008011002a008c007800d09d6243c10b8025122e11c400440018046003c00e80150022243c10b84eb000a009403b8001003226dc11684ab1a5900960068917000a000400c89b7045a01240418993009a016c00580168047004400a8174803b0b5400f400f802a0014007880c802b003448b801f002a02fc0164015803e007403b80250046130c0708217082e005426d86b705aa24ec01480b6802b038420b841b083a085c0fe8597053a130c1968431136608ec0ed865500be190c32f86c50472015c09282b7002a0c1413a80db1c9206cc0ef83fb0111009600e84c3003e0324012841701ad009606480690b2e0a7436e80250df60fac49d401d803e007405380d6803b007c14e801c804b01a4542896280470164002401f803e061400f8005035e003400f87f10046016c0008815001e1fdc0108019048612ac352800b0fdd008e00f80050002205400d87f900d2003400f80050002205406487f30b221fc42388022803f004400f889e804712b41f580b90dfa0c6c224807708b20d6c02a401f800a000445480bf001a27f4449807d003e22142e986fb0dfa1ae4225830511ae00843dc88a2803f001c04d80bf00de012c00f81f5006e07540068001008a01bc23788a3000e023c20a80790d7e226200fc01f0506155200fc00d1146135405087430dfe1b041e3889305b201bc021803d016201fc0038041047a0844038806b003e1b4401885c10a02048c029802300c6338465f8ca901e6176a011c05d0f25007e037804b006e075200bc4ab0d49000e00080028023003c002c027002209bc00b80bf00060bc416a87af00a2232447d802b000a1354012801f0d5601b420682171a550016008801704de009c00180bf05e207d401582d511f6232403d8005032a01b2002c00d119209bc0088017004e000c05f82f1005601ec01882d511f60b9c48b82db006e001404980a9012a00fc011843f1a15001601382d500a20044002826e8057003416a80bf11f6232448b80510f5e02cc33e8037004a00c4015805d0aa500ae006893f015224dc1948d5c804b022c012402784de004405f8003119202b401580270cfd00ae1fe80b3110d009e01b800d017e000c05682f1002234246b784b7007100960068207017e1ecc066830700360d4200bc26f0142005c0088793004a041c7674025801a005c48b801100563b3c206827a804702b40fe814a802f005c050401f8322043c01540178f26)) (q (ReplayFast.packedGroup 2 0x1c01d846f0006006c01082dd0f8e133c00c400381420004003800300ba00ea000c0011281000e002800d0012032449d81910006245c00080190016003c4ca80351375003e00680c91276245c037846f1b721a4434986a1148e364c4ce83b3137d002e00680090322245c000832900362652004c00d0322) (ReplayFast.packedGroup 0 0x11003e0b54006801f122e064446481fd0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26002 : (runProg 6 (evenMask 217) (s26002,get4 s26002 0) p26002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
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
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h48 h52 h64 h76 h84 h87 h90 h93 h96 h104 h109 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s26002 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5094 u84 84) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,(R (R Z5834 u109 109) u117 117),Z885,Z885⟩,⟨(R u71 Z2019 71),(R (R Z6594 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3373⟩,⟨⟨(R Z190 u84 84),Z5306,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),Z6070,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u48 Z2259 48),(R (R Z6861 u52 52) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3663⟩,⟨⟨(R u65 Z424 65),(R (R Z5421 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),Z6236,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),(R (R (R Z7451 u28 28) u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3885⟩,⟨⟨Z653,(R (R Z5585 u29 29) u93 93),Z653,Z653⟩,⟨Z1816,Z6404,Z1816,Z1816⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7835 u52 52) u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z5954,Z942,Z942⟩,⟨(R u57 Z2102 57),(R Z6654 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3425⟩,⟨⟨Z290,(R (R (R Z5335 u29 29) u90 90) u93 93),Z290,Z290⟩,⟨(R u57 Z1251 57),Z6110,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2393 126),(R Z6987 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3733⟩,⟨⟨Z493,(R Z5473 u109 109),Z493,Z493⟩,⟨Z1720,Z6280,Z1720,Z1720⟩,⟨Z2830,(R (R (R Z7564 u52 52) u111 111) u116 116),Z2830,Z2830⟩,(R (R Z4261 u90 90) u96 96)⟩,⟨⟨(R Z703 u94 94),(R Z5611 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1853,Z6452,Z1853,Z1853⟩,(R u121 Z3048 121),(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5184 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),(R Z5990 u28 28),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2177,(R Z6692 u111 111),Z2177,Z2177⟩,Z3505⟩,⟨⟨(R u71 Z322 71),(R Z5352 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,(R Z6150 u104 104),Z1381,Z1381⟩,⟨Z2507,(R Z7153 u104 104),Z2507,Z2507⟩,Z3783⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5516 u29 29) u93 93) u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1752,Z6324,Z1752,Z1752⟩,⟨(R (R Z2877 u87 87) u117 117),(R (R Z7738 u28 28) u111 111),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,(R (R Z4380 u29 29) u93 93)⟩,⟨⟨(R u71 Z745 71),Z5663,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1919 u109 109),Z6502,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R Z3121 u116 116),(R (R Z4983 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5224 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z6032,Z1108,Z1108⟩,⟨Z2235,Z6757,Z2235,Z2235⟩,Z3575⟩,⟨⟨(R u7 Z343 7),(R Z5387 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,(R Z6194 u28 28),Z1553,Z1553⟩,⟨Z2596,(R (R Z7270 u52 52) u116 116),Z2596,Z2596⟩,Z3840⟩,⟨⟨(R u76 Z594 76),(R (R Z5550 u29 29) u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1771,(R Z6364 u28 28),Z1771,Z1771⟩,⟨(R u121 Z2950 121),(R Z7779 u111 111),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4478⟩,⟨⟨(R u65 Z840 65),Z5759,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6548 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3320,(R Z5068 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5106 u29 29) u84 84) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5854,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u48 Z2041 48),(R Z6610 u104 104),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3382⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5317 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R Z6082 u104 104),Z1197,Z1197⟩,⟨(R u76 Z2277 76),(R (R Z6867 u52 52) u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3677⟩,⟨⟨Z436,(R (R Z5426 u29 29) u93 93),Z436,Z436⟩,⟨(R u65 Z1692 65),Z6244,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R (R Z7459 u52 52) u116 116),Z2665,Z2665⟩,(R Z4069 u96 96)⟩,⟨⟨Z663,(R (R Z5590 u96 96) u109 109),Z663,Z663⟩,⟨Z1820,Z6416,Z1820,Z1820⟩,⟨(R u57 Z3020 57),(R (R (R Z7849 u52 52) u111 111) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5138 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5962,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2123 121),(R Z6664 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3441⟩,⟨⟨Z295,(R (R (R Z5339 u29 29) u90 90) u93 93),Z295,Z295⟩,⟨(R u30 Z1293 30),Z6118,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u48 Z2403 48),(R (R Z7014 u52 52) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3756⟩,⟨⟨(R Z518 u12 12),(R Z5487 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1729,Z6294,Z1729,Z1729⟩,⟨Z2840,(R (R Z7616 u52 52) u116 116),Z2840,Z2840⟩,(R Z4306 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5623 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6464,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z3058 121),(R (R Z4952 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5191 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6004,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2186,(R (R (R Z6702 u52 52) u111 111) u116 116),Z2186,Z2186⟩,Z3519⟩,⟨⟨(R u71 Z329 71),(R Z5361 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1390,(R (R Z6162 u52 52) u116 116),Z1390,Z1390⟩,⟨(R u121 Z2535 121),(R (R (R Z7165 u52 52) u104 104) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3789⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5520 u29 29) u93 93) u96 96),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1756,(R Z6332 u104 104),Z1756,Z1756⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩,⟨⟨(R u48 Z768 48),Z5678,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6516 u104 104),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 Z3205 126),(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5234 u29 29) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6042,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2239,Z6786,Z2239,Z2239⟩,Z3620⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1574 u29 29),Z6204,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R (R Z7285 u52 52) u104 104) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3860⟩,⟨⟨Z599,(R (R Z5557 u29 29) u93 93),Z599,Z599⟩,⟨Z1788,Z6374,Z1788,Z1788⟩,⟨(R u121 Z2954 121),(R (R (R Z7789 u52 52) u104 104) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4524 u109 109)⟩,⟨⟨(R u65 Z849 65),Z5782,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R (R Z6558 u28 28) u111 111),Z1977,Z1977⟩,Z3324,(R (R Z5073 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5861,Z917,Z917⟩,⟨(R u48 Z2048 48),Z6632,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3388⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5324 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1207,(R Z6092 u111 111),Z1207,Z1207⟩,⟨(R u76 Z2284 76),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3707⟩,⟨⟨(R Z462 u12 12),Z5452,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1700 65),(R Z6256 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7479 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4150 u84 84)⟩,⟨⟨Z682,(R Z5599 u96 96),Z682,Z682⟩,⟨Z1827,(R Z6430 u104 104),Z1827,Z1827⟩,(R u57 Z3030 57),Z4931⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5145 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,Z5972,Z971,Z971⟩,⟨Z2145,(R Z6674 u104 104),Z2145,Z2145⟩,Z3469⟩,⟨⟨(R u7 Z304 7),(R (R Z5343 u90 90) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1353,Z6128,Z1353,Z1353⟩,⟨Z2413,(R (R Z7051 u52 52) u116 116),Z2413,Z2413⟩,Z3761⟩,⟨⟨(R u76 Z523 76),(R Z5505 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1735,Z6302,Z1735,Z1735⟩,⟨Z2856,(R (R Z7641 u52 52) u116 116),Z2856,Z2856⟩,(R Z4319 u96 96)⟩,⟨⟨(R u7 Z720 7),(R (R Z5630 u96 96) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1877,Z6478,Z1877,Z1877⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4967 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5200 u90 90) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z6014,Z1077,Z1077⟩,⟨Z2194,(R (R Z6712 u52 52) u116 116),Z2194,Z2194⟩,Z3545⟩,⟨⟨(R u7 Z335 7),(R Z5371 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1430 76),Z6174,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2548 121),(R (R Z7200 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨(R u76 Z586 76),(R (R Z5530 u29 29) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1760,(R Z6340 u111 111),Z1760,Z1760⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z7757 u28 28) u52 52) u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R Z4423 u96 96)⟩,⟨⟨(R u76 Z785 76),(R Z5717 u109 109),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1931,(R (R Z6528 u52 52) u116 116),Z1931,Z1931⟩,(R (R Z3232 u61 61) u64 64),Z5045⟩⟩,⟨⟨⟨Z157,(R Z5245 u96 96),Z157,Z157⟩,⟨(R u7 Z1135 7),Z6050,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2243 48),(R (R Z6816 u52 52) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3644⟩,⟨⟨Z387,(R Z5407 u90 90),Z387,Z387⟩,⟨(R (R (R Z1601 u87 87) u93 93) u96 96),(R Z6216 u104 104),(R (R (R Z1601 u87 87) u93 93) u96 96),(R (R (R Z1601 u87 87) u93 93) u96 96)⟩,⟨(R Z2635 u52 52),(R (R Z7305 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩,⟨⟨(R Z623 u29 29),(R (R (R Z5563 u29 29) u93 93) u109 109),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1796,(R Z6382 u104 104),Z1796,Z1796⟩,⟨(R u121 Z2958 121),(R (R Z7796 u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4590 u109 109)⟩,⟨⟨(R u65 Z856 65),Z5788,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z6568 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3341,(R (R Z5078 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5116 u84 84) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,Z5868,Z928,Z928⟩,⟨(R u57 Z2089 57),(R Z6644 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3415⟩,⟨⟨Z268,(R (R (R Z5330 u29 29) u90 90) u93 93),Z268,Z268⟩,⟨(R (R Z1231 u84 84) u87 87),Z6102,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6915 u52 52) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3713⟩,⟨⟨(R u76 Z477 76),Z5461,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1706,Z6272,Z1706,Z1706⟩,⟨Z2826,(R (R Z7510 u52 52) u116 116),Z2826,Z2826⟩,Z4206⟩,⟨⟨Z696,(R Z5605 u96 96),Z696,Z696⟩,⟨Z1836,(R Z6440 u111 111),Z1836,Z1836⟩,(R u57 Z3034 57),(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5169 u84 84) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5980,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z6682 u52 52) u104 104) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3495⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5348 u90 90) u96 96) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,Z6138,Z1369,Z1369⟩,⟨(R u48 Z2472 48),(R Z7130 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3776⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5511 u29 29) u93 93) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1744,(R Z6312 u28 28),Z1744,Z1744⟩,⟨(R (R Z2873 u87 87) u117 117),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,Z4350⟩,⟨⟨(R u71 Z733 71),(R Z5644 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,(R (R Z6488 u52 52) u116 116),Z1893,Z1893⟩,Z3107,(R (R Z4974 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5206 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z6022 u52 52) u116 116),Z1082,Z1082⟩,⟨Z2210,Z6741,Z2210,Z2210⟩,Z3568⟩,⟨⟨(R u7 Z339 7),(R Z5379 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6182,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3831⟩,⟨⟨(R u76 Z590 76),(R (R Z5540 u29 29) u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1764,Z6352,Z1764,Z1764⟩,⟨(R u57 Z2946 57),(R (R (R (R Z7766 u28 28) u52 52) u111 111) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4440 u96 96) u109 109)⟩,⟨⟨(R u1 Z814 1),Z5746,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6538 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z3260 u111 111) u128 128),(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨Z164,Z5301,Z164,Z164⟩,⟨(R u7 Z1143 7),Z6060,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2248 48),(R Z6844 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3651⟩,⟨⟨(R u65 Z415 65),(R Z5416 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1608 30),(R (R Z6226 u52 52) u116 116),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2657,(R (R Z7393 u52 52) u116 116),Z2657,Z2657⟩,Z3881⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5577 u29 29) u93 93) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1808,(R Z6392 u111 111),Z1808,Z1808⟩,⟨(R u121 Z2962 121),(R (R Z7821 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4618⟩,⟨⟨Z875,(R (R Z5828 u109 109) u117 117),Z875,Z875⟩,⟨(R u7 Z1995 7),(R Z6584 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3355,(R (R Z5083 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5096 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,(R Z5836 u109 109),Z887,Z887⟩,⟨(R u71 Z2022 71),(R (R Z6596 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3375⟩,⟨⟨Z194,Z5311,Z194,Z194⟩,⟨Z1182,Z6072,Z1182,Z1182⟩,⟨Z2270,(R Z6864 u104 104),Z2270,Z2270⟩,Z3666⟩,⟨⟨(R u65 Z427 65),(R (R Z5422 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),Z6238,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u116 116),(R Z7456 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3939⟩,⟨⟨Z654,(R Z5587 u96 96),Z654,Z654⟩,⟨Z1817,Z6408,Z1817,Z1817⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7838 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5127 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z5956,Z943,Z943⟩,⟨(R u121 Z2112 121),(R Z6656 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3427⟩,⟨⟨Z291,(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),Z291,Z291⟩,⟨(R u121 Z1276 121),Z6112,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2394 126),(R (R Z6990 u52 52) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3735⟩,⟨⟨(R Z514 u12 12),Z5480,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1723,(R Z6284 u111 111),Z1723,Z1723⟩,⟨Z2833,(R (R Z7566 u52 52) u116 116),Z2833,Z2833⟩,(R Z4266 u90 90)⟩,⟨⟨(R Z704 u94 94),(R Z5614 u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1859,(R Z6454 u28 28),Z1859,Z1859⟩,(R u121 Z3055 121),(R Z4949 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5186 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5992 u28 28),Z1046,Z1046⟩,⟨Z2180,(R (R Z6694 u52 52) u116 116),Z2180,Z2180⟩,Z3509⟩,⟨⟨(R u71 Z324 71),(R Z5353 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,(R Z6152 u104 104),Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z7154,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨(R u76 Z579 76),(R (R (R (R Z5517 u29 29) u93 93) u96 96) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1753,Z6326,Z1753,Z1753⟩,⟨Z2878,(R (R (R Z7739 u28 28) u52 52) u116 116),Z2878,Z2878⟩,(R (R (R Z4390 u29 29) u93 93) u109 109)⟩,⟨⟨(R u71 Z748 71),Z5670,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1920 u117 117),Z6508,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z3123 u116 116) u128 128),(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5227 u29 29) u93 93) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,Z6034,Z1114,Z1114⟩,⟨(R Z2236 u111 111),(R (R Z6762 u52 52) u116 116),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3609⟩,⟨⟨(R u7 Z344 7),(R Z5388 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1558,(R Z6196 u28 28),Z1558,Z1558⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7276 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3854⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5551 u29 29) u93 93) u109 109),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1773,Z6368,Z1773,Z1773⟩,⟨(R u121 Z2951 121),(R (R Z7780 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4494⟩,⟨⟨(R u65 Z843 65),Z5777,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6550 u28 28) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3321,(R Z5070 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5856,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2042,Z6614,Z2042,Z2042⟩,Z3384⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5318 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,(R Z6084 u104 104),Z1200,Z1200⟩,⟨(R u76 Z2278 76),(R Z6869 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3689⟩,⟨⟨Z440,(R (R (R Z5427 u29 29) u93 93) u117 117),Z440,Z440⟩,⟨(R u65 Z1694 65),Z6248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,(R (R Z7466 u52 52) u116 116),Z2731,Z2731⟩,Z4086⟩,⟨⟨(R u30 Z664 30),(R Z5595 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1822,Z6418,Z1822,Z1822⟩,⟨(R u57 Z3021 57),(R (R Z7851 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5139 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z5964,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2125 121),(R (R Z6666 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3443⟩,⟨⟨Z296,(R (R Z5340 u90 90) u96 96),Z296,Z296⟩,⟨(R u30 Z1305 30),Z6120,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u48 Z2404 48),(R (R Z7020 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3758⟩,⟨⟨Z519,(R Z5499 u117 117),Z519,Z519⟩,⟨Z1731,Z6296,Z1731,Z1731⟩,⟨Z2842,(R (R (R Z7625 u52 52) u104 104) u116 116),Z2842,Z2842⟩,(R Z4310 u90 90)⟩,⟨⟨(R u7 Z714 7),(R (R Z5626 u96 96) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6468,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u121 Z3059 121),Z4956⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5193 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6008,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2187,(R (R (R Z6704 u52 52) u111 111) u116 116),Z2187,Z2187⟩,Z3521⟩,⟨⟨(R u71 Z331 71),(R Z5362 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R (R Z6164 u52 52) u116 116),Z1391,Z1391⟩,⟨(R u121 Z2541 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803⟩,⟨⟨(R u76 Z583 76),(R (R Z5521 u29 29) u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1757,Z6334,Z1757,Z1757⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7749 u28 28) u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4420 u29 29) u93 93)⟩,⟨⟨(R u48 Z774 48),Z5679,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1924,Z6520,Z1924,Z1924⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z4990 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5236 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6044,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2240 u111 111),(R Z6788 u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3635⟩,⟨⟨(R u71 Z365 71),(R (R Z5395 u90 90) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1577 u29 29),Z6208,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2613,(R Z7287 u111 111),Z2613,Z2613⟩,Z3861⟩,⟨⟨Z606,(R (R Z5558 u29 29) u93 93),Z606,Z606⟩,⟨Z1790,Z6376,Z1790,Z1790⟩,⟨(R u121 Z2955 121),(R Z7791 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4554⟩,⟨⟨(R u65 Z851 65),(R Z5783 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R (R Z6560 u28 28) u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3326,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5112 u29 29) u84 84) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,(R Z5864 u117 117),Z919,Z919⟩,⟨Z2053,(R Z6634 u104 104),Z2053,Z2053⟩,Z3390⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z5327 u29 29) u90 90) u93 93) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,(R (R Z6094 u52 52) u116 116),Z1224,Z1224⟩,⟨(R u76 Z2288 76),(R (R Z6879 u52 52) u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3708⟩,⟨⟨(R u76 Z467 76),Z5455,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z1701 65),Z6260,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z7481 u52 52) u104 104) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4154 u84 84)⟩,⟨⟨Z683,(R Z5602 u96 96),Z683,Z683⟩,⟨Z1829,(R Z6432 u104 104),Z1829,Z1829⟩,(R u57 Z3031 57),(R (R (R Z4938 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5151 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,Z5974,Z973,Z973⟩,⟨Z2151,(R Z6676 u104 104),Z2151,Z2151⟩,Z3470⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5344 u90 90) u96 96) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1358,(R Z6130 u28 28),Z1358,Z1358⟩,⟨(R u48 Z2459 48),(R (R Z7066 u52 52) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3762⟩,⟨⟨(R u76 Z526 76),Z5507,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1739,Z6304,Z1739,Z1739⟩,⟨Z2857,(R (R (R Z7650 u28 28) u52 52) u116 116),Z2857,Z2857⟩,Z4322⟩,⟨⟨(R u7 Z722 7),(R (R Z5631 u96 96) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,Z6480,Z1879,Z1879⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4968 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5202 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1078 30),Z6016,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2196,Z6724,Z2196,Z2196⟩,Z3550⟩,⟨⟨(R u7 Z336 7),(R Z5373 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z6176,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2556 u117 117),(R (R Z7225 u52 52) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3827⟩,⟨⟨(R u76 Z587 76),(R (R Z5531 u29 29) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1761,(R (R Z6342 u52 52) u116 116),Z1761,Z1761⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z7759 u28 28) u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4425 u96 96)⟩,⟨⟨(R u76 Z795 76),(R Z5731 u109 109),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1937,Z6532,Z1937,Z1937⟩,(R (R Z3233 u61 61) u64 64),(R Z5047 u117 117)⟩⟩,⟨⟨⟨Z160,(R Z5264 u117 117),Z160,Z160⟩,⟨(R u7 Z1137 7),Z6052,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,(R Z6840 u28 28),Z2244,Z2244⟩,Z3645⟩,⟨⟨(R u1 Z389 1),(R Z5409 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u96 96),Z6218,(R (R (R Z1603 u87 87) u93 93) u96 96),(R (R (R Z1603 u87 87) u93 93) u96 96)⟩,⟨(R Z2637 u52 52),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3868⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5564 u29 29) u93 93) u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1797,(R Z6384 u104 104),Z1797,Z1797⟩,⟨(R u121 Z2959 121),(R (R Z7801 u52 52) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4602⟩,⟨⟨Z859,(R Z5791 u109 109),Z859,Z859⟩,⟨(R u7 Z1990 7),Z6572,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3351,(R (R Z5079 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5117 u84 84) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R Z5869 u117 117),Z938,Z938⟩,⟨(R u57 Z2091 57),(R (R Z6646 u52 52) u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3417⟩,⟨⟨Z269,(R (R (R Z5331 u29 29) u90 90) u93 93),Z269,Z269⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z6104,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6944 u52 52) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3716⟩,⟨⟨(R u76 Z479 76),Z5462,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1712,(R Z6274 u104 104),Z1712,Z1712⟩,⟨Z2827,(R (R Z7520 u52 52) u116 116),Z2827,Z2827⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z699 u94 94),(R Z5606 u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1839 u52 52),(R (R Z6442 u52 52) u116 116),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u121 Z3045 121),(R Z4943 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5181 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5984,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z6684 u52 52) u104 104) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3498⟩,⟨⟨(R u71 Z318 71),(R (R Z5349 u90 90) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,Z6144,Z1372,Z1372⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R Z7132 u28 28) u104 104),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3778⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5512 u29 29) u93 93) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1746,Z6314,Z1746,Z1746⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R (R Z7725 u52 52) u104 104) u116 116),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z4366⟩,⟨⟨(R u71 Z736 71),(R Z5646 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1894,Z6492,Z1894,Z1894⟩,(R (R Z3118 u116 116) u128 128),(R (R (R Z4975 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5207 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z6024 u52 52) u116 116),Z1088,Z1088⟩,⟨Z2212,(R Z6743 u104 104),Z2212,Z2212⟩,Z3569⟩,⟨⟨(R u7 Z340 7),(R Z5380 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6184,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7258,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3833⟩,⟨⟨(R u76 Z591 76),(R (R Z5541 u29 29) u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1765,Z6356,Z1765,Z1765⟩,⟨(R u57 Z2947 57),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4450 u96 96)⟩,⟨⟨(R u1 Z817 1),Z5751,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,(R Z6542 u28 28),Z1957,Z1957⟩,Z3317,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5302,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1145 7),(R Z6062 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2253 48),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3654⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5418 u29 29) u93 93) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1614,(R (R Z6228 u52 52) u116 116),Z1614,Z1614⟩,⟨Z2658,(R (R Z7409 u52 52) u116 116),Z2658,Z2658⟩,Z3882⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5578 u29 29) u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1813,(R (R Z6394 u52 52) u116 116),Z1813,Z1813⟩,⟨(R u121 Z2963 121),(R (R (R Z7825 u52 52) u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4631 u109 109)⟩,⟨⟨Z877,(R Z5829 u109 109),Z877,Z877⟩,⟨(R u7 Z1996 7),Z6586,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3357,(R (R Z5086 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5102 u29 29) u84 84) u93 93) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z5837 u109 109),Z897,Z897⟩,⟨(R (R Z2024 u104 104) u111 111),Z6600,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3378⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,Z6076,Z1193,Z1193⟩,⟨(R u76 Z2272 76),Z6865,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3672⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5423 u29 29) u93 93) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),Z6240,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),Z7457,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4057 u90 90)⟩,⟨⟨(R u30 Z655 30),(R Z5588 u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1818,(R Z6410 u28 28),Z1818,Z1818⟩,⟨Z3018,(R (R (R Z7844 u52 52) u104 104) u116 116),Z3018,Z3018⟩,(R (R (R Z4907 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5128 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z5958,Z958,Z958⟩,⟨(R u121 Z2117 121),Z6658,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨Z293,(R (R (R Z5337 u29 29) u90 90) u93 93),Z293,Z293⟩,⟨(R u121 Z1277 121),Z6114,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2396 u109 109) u112 112),(R Z6993 u28 28),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3737⟩,⟨⟨(R Z515 u12 12),(R Z5483 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1724,(R (R Z6288 u52 52) u116 116),Z1724,Z1724⟩,⟨Z2836,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2836,Z2836⟩,(R Z4278 u90 90)⟩,⟨⟨Z705,(R Z5615 u96 96),Z705,Z705⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6456 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u121 Z3056 121),(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5187 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u29 29),Z5996,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2183,(R (R Z6696 u52 52) u116 116),Z2183,Z2183⟩,Z3512⟩,⟨⟨(R u71 Z326 71),(R Z5354 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1388,Z6154,Z1388,Z1388⟩,⟨(R u57 Z2512 57),(R (R Z7156 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3786⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5518 u29 29) u93 93) u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1754,Z6328,Z1754,Z1754⟩,⟨Z2888,(R Z7741 u28 28),Z2888,Z2888⟩,(R (R (R Z4392 u29 29) u93 93) u109 109)⟩,⟨⟨(R Z754 u111 111),Z5671,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6512,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4986 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5230 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),Z6036,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2237 u111 111),Z6772,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3610⟩,⟨⟨(R u71 Z361 71),(R Z5389 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1560,Z6200,Z1560,Z1560⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7281 u52 52) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3858⟩,⟨⟨(R u76 Z596 76),(R (R Z5554 u29 29) u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1779,Z6370,Z1779,Z1779⟩,⟨(R u121 Z2952 121),(R Z7787 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4506⟩,⟨⟨(R u65 Z845 65),(R Z5779 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1975 u118 118),(R (R Z6552 u28 28) u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3322,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5857 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u48 Z2044 48),(R (R Z6622 u52 52) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3385⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5321 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,Z6086,Z1203,Z1203⟩,⟨Z2282,(R Z6874 u104 104),Z2282,Z2282⟩,Z3691⟩,⟨⟨Z459,(R (R Z5430 u29 29) u93 93),Z459,Z459⟩,⟨(R u65 Z1695 65),Z6252,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2732,(R (R Z7472 u52 52) u116 116),Z2732,Z2732⟩,Z4114⟩,⟨⟨Z679,(R Z5596 u96 96),Z679,Z679⟩,⟨Z1823,Z6424,Z1823,Z1823⟩,⟨(R u57 Z3022 57),(R (R (R Z7852 u52 52) u111 111) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5142 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z5968,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2131 u109 109),(R (R Z6668 u52 52) u116 116),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3445⟩,⟨⟨Z297,(R (R Z5341 u90 90) u96 96),Z297,Z297⟩,⟨(R (R Z1312 u28 28) u58 58),Z6122,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u48 Z2407 48),(R (R (R Z7029 u52 52) u104 104) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3759⟩,⟨⟨(R u76 Z520 76),Z5502,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1732,Z6298,Z1732,Z1732⟩,⟨Z2849,(R Z7627 u111 111),Z2849,Z2849⟩,(R (R Z4314 u29 29) u93 93)⟩,⟨⟨(R u7 Z716 7),(R (R Z5627 u96 96) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6472,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u121 Z3060 121),Z4960⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z6010 u104 104),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2188,(R Z6708 u111 111),Z2188,Z2188⟩,Z3522⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5363 u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1392,Z6168,Z1392,Z1392⟩,⟨(R u121 Z2542 121),(R (R Z7172 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5524 u29 29) u93 93) u109 109),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1758,Z6336,Z1758,Z1758⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7751 u28 28) u111 111),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4421 u96 96)⟩,⟨⟨(R u48 Z778 48),(R Z5686 u109 109),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1925,(R Z6524 u111 111),Z1925,Z1925⟩,Z3211,Z5015⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5241 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6046,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2241 u111 111),(R (R Z6791 u52 52) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3641⟩,⟨⟨(R u71 Z366 71),(R (R Z5396 u90 90) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1579 u29 29),Z6212,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2625,(R (R Z7288 u52 52) u116 116),Z2625,Z2625⟩,Z3862⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5561 u29 29) u93 93) u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1791,Z6378,Z1791,Z1791⟩,⟨(R u121 Z2956 121),(R (R Z7792 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4570⟩,⟨⟨(R u65 Z853 65),(R Z5785 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3328,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R Z5865 u117 117),Z924,Z924⟩,⟨Z2083,(R Z6636 u104 104),Z2083,Z2083⟩,Z3412⟩,⟨⟨Z247,(R (R (R Z5328 u29 29) u90 90) u93 93),Z247,Z247⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z6096 u52 52) u116 116),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R Z2289 u112 112),(R (R (R Z6881 u52 52) u111 111) u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3710⟩,⟨⟨(R u76 Z470 76),(R Z5456 u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1703 65),Z6264,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7484 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4166 u84 84)⟩,⟨⟨Z689,(R Z5603 u96 96),Z689,Z689⟩,⟨Z1831,Z6434,Z1831,Z1831⟩,(R u57 Z3032 57),(R (R Z4939 u90 90) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5155 u84 84),Z35,Z35⟩,⟨Z976,Z5976,Z976,Z976⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6678 u104 104) u111 111),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3477⟩,⟨⟨(R u7 Z314 7),(R (R Z5346 u90 90) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),Z6134,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2461 48),(R (R Z7080 u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3763⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5509 u29 29) u93 93) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1741,Z6308,Z1741,Z1741⟩,⟨Z2859,(R (R Z7671 u52 52) u116 116),Z2859,Z2859⟩,Z4330⟩,⟨⟨(R u7 Z723 7),(R (R Z5639 u96 96) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1885,(R Z6484 u111 111),Z1885,Z1885⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4969 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5203 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z6018 u111 111),Z1079,Z1079⟩,⟨Z2198,(R Z6726 u104 104),Z2198,Z2198⟩,Z3563⟩,⟨⟨(R u7 Z337 7),(R (R Z5374 u90 90) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6178,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2560,(R (R Z7236 u52 52) u116 116),Z2560,Z2560⟩,Z3829⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5534 u29 29) u93 93) u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1762,(R (R Z6344 u52 52) u116 116),Z1762,Z1762⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,(R Z4427 u96 96)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5743 u117 117),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6534 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z3234 u61 61) u64 64),Z5048⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5288 u109 109) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1139 7),Z6056,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,(R Z6841 u28 28),Z2245,Z2245⟩,Z3647⟩,⟨⟨(R u1 Z392 1),(R Z5411 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1604 u87 87) u96 96),Z6220,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2652,(R (R Z7381 u52 52) u116 116),Z2652,Z2652⟩,Z3875⟩,⟨⟨Z626,(R (R (R Z5565 u29 29) u93 93) u109 109),Z626,Z626⟩,⟨Z1799,Z6386,Z1799,Z1799⟩,⟨(R u121 Z2960 121),(R (R (R Z7810 u52 52) u104 104) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4603⟩,⟨⟨Z864,(R (R Z5792 u109 109) u117 117),Z864,Z864⟩,⟨(R u7 Z1992 7),Z6576,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5121 u84 84) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5871 u117 117),Z940,Z940⟩,⟨(R u57 Z2093 57),(R (R Z6648 u52 52) u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3422⟩,⟨⟨Z270,(R (R (R (R Z5332 u29 29) u90 90) u93 93) u109 109),Z270,Z270⟩,⟨(R u57 Z1239 57),Z6106,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6957 u52 52) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3719⟩,⟨⟨(R u76 Z481 76),Z5467,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1717,(R Z6276 u104 104),Z1717,Z1717⟩,⟨Z2828,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2828,Z2828⟩,(R (R (R Z4258 u29 29) u90 90) u93 93)⟩,⟨⟨(R Z701 u94 94),(R Z5607 u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1846,(R (R Z6444 u52 52) u116 116),Z1846,Z1846⟩,(R u121 Z3046 121),(R (R Z4944 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5182 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5986,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2164,(R Z6688 u104 104),Z2164,Z2164⟩,Z3501⟩,⟨⟨(R u71 Z319 71),(R (R Z5350 u90 90) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,Z6146,Z1373,Z1373⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3780⟩,⟨⟨(R u76 Z575 76),(R (R (R (R Z5513 u29 29) u93 93) u96 96) u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1749,Z6316,Z1749,Z1749⟩,⟨(R (R Z2875 u87 87) u117 117),(R Z7733 u28 28),(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩,(R (R (R Z4370 u29 29) u93 93) u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R Z5647 u96 96) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1895,(R Z6496 u28 28),Z1895,Z1895⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4976 u29 29) u93 93)⟩⟩,⟨⟨⟨Z88,Z5216,Z88,Z88⟩,⟨Z1103,Z6028,Z1103,Z1103⟩,⟨Z2224,Z6744,Z2224,Z2224⟩,Z3572⟩,⟨⟨(R u7 Z341 7),(R (R Z5382 u90 90) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6188,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7261,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3835⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1767,Z6360,Z1767,Z1767⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7774 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4466 u96 96)⟩,⟨⟨(R u1 Z823 1),Z5752,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R Z6544 u28 28),Z1968,Z1968⟩,Z3318,(R (R Z5060 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5303 u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1146 7),(R Z6064 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2254 48),(R (R Z6854 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3656⟩,⟨⟨(R u65 Z421 65),(R (R Z5419 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1620 30),Z6232,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2659,(R (R Z7421 u52 52) u116 116),Z2659,Z2659⟩,Z3883⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5580 u29 29) u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1814,(R (R Z6396 u52 52) u116 116),Z1814,Z1814⟩,⟨(R u121 Z2964 121),(R (R Z7828 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4706⟩,⟨⟨Z879,(R Z5831 u109 109),Z879,Z879⟩,⟨(R u7 Z1997 7),Z6588,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3359,(R (R Z5087 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,(R Z5853 u117 117),Z909,Z909⟩,⟨Z2036,Z6604,Z2036,Z2036⟩,Z3380⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5314 u90 90) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,Z6080,Z1195,Z1195⟩,⟨Z2276,(R Z6866 u111 111),Z2276,Z2276⟩,Z3675⟩,⟨⟨(R u65 Z431 65),(R (R Z5425 u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),Z6242,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2664 u116 116),(R Z7458 u111 111),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4060 u90 90)⟩,⟨⟨Z657,(R Z5589 u96 96),Z657,Z657⟩,⟨Z1819,(R Z6412 u28 28),Z1819,Z1819⟩,⟨(R u57 Z3019 57),(R (R (R (R Z7846 u52 52) u104 104) u111 111) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4908 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5132 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5960,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 Z2119 121),Z6660,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨Z294,(R (R (R Z5338 u29 29) u90 90) u93 93),Z294,Z294⟩,⟨(R (R Z1282 u90 90) u93 93),Z6116,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u48 Z2402 48),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3738⟩,⟨⟨(R Z517 u12 12),(R Z5486 u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1726,Z6292,Z1726,Z1726⟩,⟨Z2837,(R (R Z7603 u52 52) u116 116),Z2837,Z2837⟩,(R Z4294 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5619 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1866 u104 104),Z6460,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 Z3057 121),(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5189 u84 84) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u29 29),Z6002,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2185,Z6700,Z2185,Z2185⟩,Z3515⟩,⟨⟨(R u71 Z327 71),(R Z5360 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1389,(R Z6160 u111 111),Z1389,Z1389⟩,⟨(R u57 Z2518 57),(R Z7163 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3787⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5519 u29 29) u93 93) u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1755,(R Z6330 u104 104),Z1755,Z1755⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7743 u28 28) u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R (R Z4405 u29 29) u93 93) u117 117)⟩,⟨⟨Z758,(R Z5672 u109 109),Z758,Z758⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6514 u104 104),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u126 Z3198 126),(R (R Z4987 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6040,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2238 u111 111),(R Z6783 u28 28),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3613⟩,⟨⟨(R u71 Z362 71),(R (R Z5392 u90 90) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1572,Z6202,Z1572,Z1572⟩,⟨(R Z2611 u118 118),(R Z7283 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3859⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1787,Z6372,Z1787,Z1787⟩,⟨(R u121 Z2953 121),(R (R Z7788 u104 104) u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4510⟩,⟨⟨(R u65 Z847 65),Z5780,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6554 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3323,(R Z5072 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5859 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u48 Z2047 48),Z6628,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3386⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5322 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1205,(R Z6090 u111 111),Z1205,Z1205⟩,⟨(R u76 Z2283 76),(R (R Z6875 u104 104) u111 111),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3696⟩,⟨⟨(R Z461 u12 12),(R Z5437 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1698 65),(R Z6254 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,(R (R Z7477 u52 52) u116 116),Z2735,Z2735⟩,(R Z4142 u84 84)⟩,⟨⟨Z680,(R Z5597 u96 96),Z680,Z680⟩,⟨Z1825,Z6428,Z1825,Z1825⟩,(R u57 Z3029 57),(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5143 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u87 87),Z5970,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2136,Z6672,Z2136,Z2136⟩,Z3446⟩,⟨⟨Z298,(R (R Z5342 u90 90) u96 96),Z298,Z298⟩,⟨Z1341,Z6124,Z1341,Z1341⟩,⟨(R u48 Z2408 48),(R (R Z7032 u52 52) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3760⟩,⟨⟨(R u76 Z522 76),(R Z5503 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1734,Z6300,Z1734,Z1734⟩,⟨Z2850,(R (R (R Z7630 u52 52) u111 111) u116 116),Z2850,Z2850⟩,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R u7 Z719 7),(R (R Z5629 u96 96) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,(R Z6476 u104 104),Z1871,Z1871⟩,Z3071,(R (R (R Z4966 u29 29) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5195 u90 90) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z6012 u104 104),Z1076,Z1076⟩,⟨Z2189,(R (R Z6710 u52 52) u116 116),Z2189,Z2189⟩,Z3524⟩,⟨⟨Z334,(R Z5370 u90 90),Z334,Z334⟩,⟨Z1393,Z6172,Z1393,Z1393⟩,⟨(R u121 Z2547 121),(R (R Z7186 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨(R u76 Z585 76),(R (R Z5529 u29 29) u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1759,(R Z6338 u111 111),Z1759,Z1759⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R Z7752 u28 28) u52 52) u116 116),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,(R Z4422 u96 96)⟩,⟨⟨(R Z779 u12 12),Z5707,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1928,(R (R Z6526 u52 52) u116 116),Z1928,Z1928⟩,Z3231,(R Z5031 u109 109)⟩⟩,⟨⟨⟨Z141,(R (R Z5243 u96 96) u117 117),Z141,Z141⟩,⟨(R u7 Z1132 7),Z6048,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,(R Z6813 u104 104),Z2242,Z2242⟩,Z3642⟩,⟨⟨(R u71 Z368 71),(R Z5406 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1600 u87 87) u93 93) u96 96),(R Z6214 u104 104),(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96)⟩,⟨Z2632,(R (R (R Z7290 u52 52) u111 111) u116 116),Z2632,Z2632⟩,Z3863⟩,⟨⟨Z621,(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),Z621,Z621⟩,⟨Z1794,Z6380,Z1794,Z1794⟩,⟨(R u121 Z2957 121),(R (R (R Z7794 u52 52) u111 111) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4582⟩,⟨⟨(R u65 Z854 65),Z5787,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3335,(R (R Z5077 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5115 u84 84) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z5866,Z926,Z926⟩,⟨(R u57 Z2086 57),Z6638,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3413⟩,⟨⟨Z267,(R (R (R Z5329 u29 29) u90 90) u93 93),Z267,Z267⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z6100,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2310,(R (R Z6899 u52 52) u116 116),Z2310,Z2310⟩,Z3712⟩,⟨⟨Z473,Z5459,Z473,Z473⟩,⟨(R u65 Z1704 65),Z6268,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,(R (R (R Z7486 u52 52) u111 111) u116 116),Z2825,Z2825⟩,(R Z4170 u84 84)⟩,⟨⟨Z693,(R (R Z5604 u96 96) u117 117),Z693,Z693⟩,⟨Z1833,(R Z6438 u111 111),Z1833,Z1833⟩,(R u57 Z3033 57),(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5157 u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z5978,Z982,Z982⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6680 u104 104) u111 111),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3489⟩,⟨⟨(R u7 Z316 7),(R (R Z5347 u90 90) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1365 u28 28),Z6136,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2463 48),(R (R Z7105 u52 52) u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3775⟩,⟨⟨Z545,(R (R (R Z5510 u29 29) u93 93) u96 96),Z545,Z545⟩,⟨Z1743,(R Z6310 u28 28),Z1743,Z1743⟩,⟨Z2868,(R Z7682 u111 111),Z2868,Z2868⟩,Z4334⟩,⟨⟨(R u7 Z725 7),(R Z5642 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1888,(R (R Z6486 u52 52) u116 116),Z1888,Z1888⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4971 u29 29) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5204 u90 90) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1081 30),(R Z6020 u111 111),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2207,(R Z6738 u28 28),Z2207,Z2207⟩,Z3564⟩,⟨⟨(R u7 Z338 7),(R Z5377 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6180,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7246 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u76 Z589 76),(R (R Z5539 u29 29) u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1763,Z6348,Z1763,Z1763⟩,⟨(R u57 Z2945 57),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4434 u96 96)⟩,⟨⟨Z811,Z5744,Z811,Z811⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6536 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z3258 u111 111) u128 128),Z5050⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5289 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1141 7),Z6058,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2247 48),(R (R Z6843 u28 28) u104 104),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3649⟩,⟨⟨(R u1 Z398 1),(R (R Z5414 u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z6224 u111 111),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2655,(R Z7392 u111 111),Z2655,Z2655⟩,Z3880⟩,⟨⟨(R Z646 u93 93),(R (R Z5576 u29 29) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1802,(R Z6390 u111 111),Z1802,Z1802⟩,⟨(R u121 Z2961 121),(R (R Z7813 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4614⟩,⟨⟨Z868,Z5815,Z868,Z868⟩,⟨(R u7 Z1993 7),Z6580,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353,(R (R Z5082 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5122 u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,Z5872,Z941,Z941⟩,⟨(R u57 Z2095 57),Z6652,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3424⟩,⟨⟨Z271,(R (R (R Z5334 u29 29) u90 90) u93 93),Z271,Z271⟩,⟨(R u57 Z1250 57),Z6108,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2391 126),(R (R Z6980 u52 52) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3722⟩,⟨⟨(R Z491 u90 90),Z5471,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1718,Z6278,Z1718,Z1718⟩,⟨Z2829,(R (R (R Z7559 u52 52) u104 104) u116 116),Z2829,Z2829⟩,(R (R (R Z4259 u29 29) u90 90) u93 93)⟩,⟨⟨(R Z702 u94 94),(R Z5608 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1848,Z6448,Z1848,Z1848⟩,(R u121 Z3047 121),(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5183 u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5988,Z1023,Z1023⟩,⟨Z2173,(R Z6690 u111 111),Z2173,Z2173⟩,Z3503⟩,⟨⟨(R u71 Z320 71),(R (R Z5351 u90 90) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,Z6148,Z1375,Z1375⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R Z7150 u52 52) u116 116),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3782⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5515 u29 29) u93 93) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1750,Z6318,Z1750,Z1750⟩,⟨(R Z2876 u87 87),(R Z7734 u28 28),(R Z2876 u87 87),(R Z2876 u87 87)⟩,(R (R (R Z4371 u29 29) u93 93) u96 96)⟩,⟨⟨(R u71 Z742 71),(R (R Z5649 u96 96) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,Z6500,Z1897,Z1897⟩,(R Z3120 u128 128),(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5222 u29 29) u93 93) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z6030,Z1105,Z1105⟩,⟨Z2230,(R (R Z6746 u52 52) u116 116),Z2230,Z2230⟩,Z3574⟩,⟨⟨(R u7 Z342 7),(R Z5384 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6192,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7262 u111 111),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3837⟩,⟨⟨(R u76 Z593 76),(R (R Z5549 u29 29) u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1770,(R Z6362 u28 28),Z1770,Z1770⟩,⟨(R u121 Z2949 121),Z7778,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4474⟩,⟨⟨Z833,(R Z5753 u109 109),Z833,Z833⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6546 u28 28),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3319,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5304,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1148 7),Z6068,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,Z6856,Z2256,Z2256⟩,Z3661⟩,⟨⟨(R u65 Z422 65),(R (R Z5420 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,Z6234,Z1659,Z1659⟩,⟨(R Z2660 u116 116),(R Z7446 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3884⟩,⟨⟨Z652,(R (R (R Z5583 u29 29) u93 93) u117 117),Z652,Z652⟩,⟨Z1815,Z6400,Z1815,Z1815⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7830 u52 52) u111 111) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4707⟩,⟨⟨Z882,(R (R Z5832 u109 109) u117 117),Z882,Z882⟩,⟨(R u71 Z2016 71),(R Z6592 u111 111),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3372,(R (R (R Z5088 u29 29) u84 84) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26002 ok26002)
