import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s34021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981884780365135883) (lf 57349) (lf 57349)) (node (lf 88521290514576) (lf 8043618180232095678508) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933703852103) (lf 8855464086054305038408) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080995317913796814) (lf 891794097059708948) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1138699) (lf 1053954472319729740) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 1080962874132135988) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027448523) (lf 9150612001129799385178) (lf 14027448523) (lf 14027448523)) (node (lf 3252619) (lf 8781650062872800903194) (lf 3252619) (lf 3252619))) (node (node (lf 10805715085) (lf 819754091852234776) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 8043699250522946633782) (lf 35737416622125) (lf 35737416622125)) (node (lf 16644776148) (lf 6494019600652427411464) (lf 16644776148) (lf 16644776148)) (node (lf 3244363) (lf 8781541983078813581350) (lf 3244363) (lf 3244363))) (node (node (lf 48929945329673) (lf 9150395794262824747036) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 8855464078357723643962) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029942616135) (lf 7305649320498383061004) (lf 61029942616135) (lf 61029942616135)) (node (lf 10470121500) (lf 999907975907491910) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1335429) (lf 12483354682) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 8486403088396713525292) (lf 15235080355) (lf 15235080355)) (node (lf 14564335817) (lf 126457528238156) (lf 14564335817) (lf 14564335817)) (node (lf 16175194289) (lf 720658410730946582) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000834017453136398098442) (lf 1117009265149542484) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 116560312827956) (lf 102815948431523) (lf 102815948431523)) (node (lf 7583965257) (lf 6051162634893771505672) (lf 7583965257) (lf 7583965257)) (node (lf 3162383) (lf 101165808025632) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 1116994970222805016) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 128655075131446) (lf 1466419) (lf 1466419)) (node (lf 122060489179290) (lf 8781541966586139164680) (lf 122060489179290) (lf 122060489179290)) (node (lf 3252619) (lf 1071957877793341482) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 954848888547180572) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362477601) (lf 1035940071326974016) (lf 4362477601) (lf 4362477601)) (node (lf 9076870067985174806694) (lf 972878683977744396) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94562295316491))) (node (node (node (lf 2483101701) (lf 1105984) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 8412697176895033917484) (lf 15369347237) (lf 15369347237)) (node (lf 129206375243971) (lf 136353669906516) (lf 129206375243971) (lf 129206375243971)) (node (lf 1728691) (lf 7969885235038023893014) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 1117012563415990362) (lf 647185) (lf 647185)) (node (lf 26391299309604) (lf 8486529193584326639668) (lf 26391299309604) (lf 26391299309604)) (node (lf 6107603027) (lf 666607518621007880) (lf 6107603027) (lf 6107603027)) (node (lf 3244315) (lf 7305676355290286866468) (lf 3244315) (lf 3244315))) (node (node (lf 83418980732527781374738436) (lf 1026932871938015256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557179412) (lf 9150639002936354357302) (lf 3557179412) (lf 3557179412)) (node (lf 6376005665) (lf 6493920523659648335884) (lf 6376005665) (lf 6376005665)) (node (lf 109960491499544) (lf 8781541988576371720240) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 88521223397517) (lf 8855392004271011168284) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369674947) (lf 16643981376) (lf 15369674947) (lf 15369674947)) (node (lf 61030076604459) (lf 8191029990041315360788) (lf 61030076604459) (lf 61030076604459)) (lf 819754091852234763))) (node (node (node (lf 319495) (lf 136348770959424) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 8633895980591412068404) (lf 12282355879) (lf 12282355879)) (node (lf 14027432139) (lf 126458467762266) (lf 14027432139) (lf 14027432139)) (node (lf 8121139304) (lf 7674611231267590848538) (lf 8121139304) (lf 8121139304))) (node (node (lf 1433759) (lf 1117024657037197323) (lf 1433759) (lf 1433759)) (node (lf 401455) (lf 900819985864589366) (lf 401455) (lf 401455)) (node (lf 14564368595) (lf 7305631303900850290696) (lf 14564368595) (lf 14564368595)) (node (lf 3309867) (lf 8781415882289246978086) (lf 3309867) (lf 3309867))) (node (node (lf 10256524826167014998022) (lf 1035947767908483096) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802102669463) (lf 116560715481146) (lf 135802102669463) (lf 135802102669463)) (node (lf 15369789603) (lf 5903651734897633214476) (lf 15369789603) (lf 15369789603)) (node (lf 774704900767711243) (lf 1071971072872398928) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 253975) (lf 98967589650476) (lf 253975) (lf 253975)) (node (lf 1026937276964864132) (lf 8043735289215570313288) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 7584211051) (lf 8781370836397368541204) (lf 7584211051) (lf 7584211051)) (lf 1080962874132037643)))) (node (node (node (node (lf 548869) (lf 1035927978913873974) (lf 548869) (lf 548869)) (node (lf 10805821584) (lf 954857684640202796) (lf 10805821584) (lf 10805821584)) (node (lf 48933166964745) (lf 9150620998433449492552) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080995317645164718) (lf 936830093333495828) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 614411) (lf 1117004865827602443) (lf 614411) (lf 614411)) (node (lf 101166882275464) (lf 109963242962996) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893198023) (lf 8855491117547673960538) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 8191102054232423186464) (lf 3178761) (lf 3178761))) (node (node (lf 11879456905) (lf 1116991671687872536) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446929) (lf 8855355989767643299894) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 891813890416492552) (lf 1794139) (lf 1794139)) (node (lf 3178833) (lf 8191327237512327004198) (lf 3178833) (lf 3178833))) (node (node (lf 50031738740763) (lf 7822239228152575868956) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816283967642) (lf 9150666026733141884986) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407143526599) (lf 8781397853597086302220) (lf 131407143526599) (lf 131407143526599)) (node (lf 1035913685262712860) (lf 972888577166475338) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1335431) (lf 981886982677020730) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8486421102795223040044) (lf 1351717) (lf 1351717)) (node (lf 972891882211819656) (lf 8486484170782192386124) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 974947) (lf 7305658333195195957270) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 15435874315) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167055019) (lf 8855392017465150701620) (lf 129205167055019) (lf 129205167055019)) (node (lf 132505178595529) (lf 7453115184498247565320) (lf 132505178595529) (lf 132505178595529)) (node (lf 3293455) (lf 8191246169420499304480) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 125351036977176) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 8486484158687564480566) (lf 12282405043) (lf 12282405043)) (node (lf 778331) (lf 8191291192222633558024) (lf 778331) (lf 778331)) (node (lf 85771235328024) (lf 8781559999676346351658) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 8043618171440365453450) (lf 1035913683047809052) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 14227767360) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 7969885229540465754124) (lf 66528037642343) (lf 66528037642343)) (lf 918828887084204043))) (node (node (node (lf 10000343173) (lf 119852807749643) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 9150611975841031946284) (lf 99517413499013) (lf 99517413499013)) (node (lf 129207314768067) (lf 9150566961834990714964) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147495) (lf 972859989864153110) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 1053967666459263076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 8855473082258443518004) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 7305586267904576503816) (lf 14698586323) (lf 14698586323)) (node (lf 3244321) (lf 7969786163542802956324) (lf 3244321) (lf 3244321))) (node (node (lf 99516339626117) (lf 981901273039798296) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 954865381221597242) (lf 101716973625493) (lf 101716973625493)) (node (lf 6308888608) (lf 7674512144379207122956) (lf 6308888608) (lf 6308888608)) (node (lf 1105944) (lf 936857586492899398) (lf 1105944) (lf 1105944))) (node (node (lf 87971467575444) (lf 128653330300956) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369674953) (lf 1080983764853276736) (lf 15369674953) (lf 15369674953)) (node (lf 58830449360938) (lf 6272586620770541846548) (lf 58830449360938) (lf 58830449360938)) (lf 98965375156276))) (node (node (node (lf 1368199) (lf 981894678989979720) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 102266661453876) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260748) (lf 126459138850916) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712130745) (lf 8781442897289941483546) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187857) (lf 10469212184) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 981884780365217846) (lf 7449468971) (lf 7449468971)) (node (lf 118761551708308) (lf 8191075019440519381000) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260721) (lf 891813892429758502) (lf 3260721) (lf 3260721))) (node (node (lf 86871553228934) (lf 1117018059967332376) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076626847213796245654) (lf 119859250413626) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442819) (lf 7305604284502109274124) (lf 15772442819) (lf 15772442819)) (node (lf 819740903416971292) (lf 122058139566174) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 10805829783) (lf 6863008545114027376684) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106405347334) (lf 9150539933640156676168) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7584211023) (lf 7969759133148945661972) (lf 7584211023) (lf 7584211023)) (lf 1116991672963498036)))) (node (node (node (node (lf 548875) (lf 1116992771199516683) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 1035922479140831276) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 8043735291414593568844) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913457) (lf 1071938082557460500) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1663115) (lf 1026937272333533268) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 8855337974269622157364) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 8855491123045232099428) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 828759099197227040) (lf 3293449) (lf 3293449))) (node (node (lf 14027202705) (lf 954863182198259736) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 8412670160794827784246) (lf 11879702701) (lf 11879702701)) (node (lf 51683154083866) (lf 999900281473581064) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211625) (lf 828759099868315690) (lf 3211625) (lf 3211625))) (node (node (lf 87421711769747) (lf 8633895967397272535068) (lf 87421711769747) (lf 87421711769747)) (node (lf 532539) (lf 981894675969933376) (lf 532539) (lf 532539)) (node (lf 135805726941351) (lf 7969759128750899150860) (lf 135805726941351) (lf 135805726941351)) (node (lf 1080949679992307723) (lf 8781623070961850581072) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 1597579) (lf 1080966172666970123) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 8412670155297269645356) (lf 11611185315) (lf 11611185315)) (node (lf 99739700883462732043010058) (lf 9150621000632472748108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 828759098526138390) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 16644137080) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 126455917625396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132505178546321) (lf 5903624711100845686792) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162391) (lf 8781587015776552484896) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 918844280247222296) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 8486529194683838267446) (lf 12550856883) (lf 12550856883)) (node (lf 14967062734) (lf 8781623031379431981064) (lf 14967062734) (lf 14967062734)) (node (lf 100064618266648) (lf 972870984980430890) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 18143888236557) (lf 8855337961075482624028) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 1053958868151468096) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 8781559983183671934988) (lf 62129454227529) (lf 62129454227529)) (lf 1035922481624170540))) (node (node (node (lf 11074117765) (lf 126452897726528) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 819754092523339828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634058123378647646346) (lf 9150611997831264501844) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798647) (lf 828750302701420570) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 1080990363735162982) (lf 1433745) (lf 1433745)) (node (lf 96768634470564) (lf 7527109351664846848054) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569875) (lf 675614717875765256) (lf 14698569875) (lf 14698569875)) (node (lf 3211559) (lf 1071957877390688292) (lf 3211559) (lf 3211559))) (node (node (lf 810733704834072708) (lf 1117009263874179096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101167217803412) (lf 1080966172667019322) (lf 101167217803412) (lf 101167217803412)) (node (lf 6913040483) (lf 8781316788803793485836) (lf 6913040483) (lf 6913040483)) (node (lf 125353654517784) (lf 1071965575314260038) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 1302559) (lf 9150566931048665137180) (lf 1302559) (lf 1302559)) (node (lf 14295867525) (lf 1117018059967332416) (lf 14295867525) (lf 14295867525)) (node (lf 129207851638955) (lf 7969687075554907602964) (lf 129207851638955) (lf 129207851638955)) (lf 954862086109429812))) (node (node (node (lf 9739988966106397196292) (lf 1117002667811340360) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 900818886352961588) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 131956831289446) (lf 6376005711) (lf 6376005711)) (node (lf 7986864223) (lf 891797395594592282) (lf 7986864223) (lf 7986864223))) (node (node (lf 5435957261) (lf 1080949679992307736) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 1116992771199598646) (lf 11879702699) (lf 11879702699)) (node (lf 5973385241) (lf 8191093033839028895752) (lf 5973385241) (lf 5973385241)) (node (lf 3162439) (lf 999900283486847014) (lf 3162439) (lf 3162439))) (node (node (lf 18143619768341) (lf 774704902110019612) (lf 18143619768341) (lf 18143619768341)) (node (lf 136901614297269) (lf 136351925076026) (lf 136901614297269) (lf 136901614297269)) (node (lf 57731139264549) (lf 8781343810401557757964) (lf 57731139264549) (lf 57731139264549)) (node (lf 85771235622940) (lf 909835983359918150) (lf 85771235622940) (lf 85771235622940))) (node (node (lf 14966579351) (lf 7822239236948668891180) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 128656283091016) (lf 127007486189767) (lf 127007486189767)) (node (lf 110620845065368920025317422) (lf 936849887495585812) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 900819985864507399)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900822189115768890) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 7527172396562072010796) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 8855392030659290234956) (lf 13490512009) (lf 13490512009)) (node (lf 62129789796400) (lf 7305631311597431685142) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 42334217805837) (lf 1053958870097805396) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 8043699249423435006004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448841) (lf 9150666050922397696102) (lf 5436448841) (lf 5436448841)) (node (lf 3244301) (lf 891813892027105312) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 1080963973643681816) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 9150539923744552026166) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 7674737322161552801800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244399) (lf 891813892698193962) (lf 3244399) (lf 3244399))) (node (node (lf 120407060603027) (lf 8043618171436002656284) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959873583) (lf 954875276826345536) (lf 3959873583) (lf 3959873583)) (node (lf 1108016365720846502) (lf 7969786150348663422988) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1116978478823964700) (lf 8781650096957661364312) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 7158066364012550996100) (lf 109960223064128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 119858310889516) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 125358553464916) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 999900282413105174) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 1053962168901124186) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 8412697181293080428596) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 7453151213295266594824) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3293463) (lf 8781650066171335786528) (lf 3293463) (lf 3293463))) (node (node (lf 46732801155093) (lf 1053952271081603096) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 8634112154473037873206) (lf 12550824083) (lf 12550824083)) (node (lf 14966964382) (lf 5903624713299868942348) (lf 14966964382) (lf 14966964382)) (node (lf 9060220952) (lf 999900284157935664) (lf 9060220952) (lf 9060220952))) (node (node (lf 17594132414476) (lf 8043735265026314502172) (lf 17594132414476) (lf 17594132414476)) (node (lf 14295834819) (lf 15301640256) (lf 14295834819) (lf 14295834819)) (node (lf 13282196222757368004680) (lf 5903633724897170210836) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1116987273641295879))) (node (node (node (lf 1351813) (lf 131948912050187) (lf 1351813) (lf 1351813)) (node (lf 10847144912193109417990) (lf 100067638165556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5369339978) (lf 8855491114249139077204) (lf 5369339978) (lf 5369339978)) (node (lf 136356019617974) (lf 8191075029336124031002) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695883) (lf 1080992562758418538) (lf 1695883) (lf 1695883)) (node (lf 96768634421388) (lf 8412553067204515938358) (lf 96768634421388) (lf 96768634421388)) (node (lf 5906276434) (lf 7305604282303086018568) (lf 5906276434) (lf 5906276434)) (node (lf 3162411) (lf 8191327236412815376420) (lf 3162411) (lf 3162411))) (node (node (lf 7822230220957683957892) (lf 15704342552) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 8412616119798322495546) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181459491) (lf 6493929530858903093260) (lf 7181459491) (lf 7181459491)) (node (lf 128652189450264) (lf 111063023288394) (lf 128652189450264) (lf 128652189450264))) (node (node (lf 6375612447) (lf 9150638988642703196188) (lf 6375612447) (lf 6375612447)) (node (lf 954875284611940484) (lf 1117024657037197376) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 129207784521898) (lf 7305631310497920057364) (lf 129207784521898) (lf 129207784521898)) (lf 981883684142137396))) (node (node (node (lf 9740205143287027277830) (lf 981896878281670732) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589989) (lf 981883680853590068) (lf 12416589989) (lf 12416589989)) (node (lf 7449731147) (lf 136355548954736) (lf 7449731147) (lf 7449731147)) (node (lf 2031856) (lf 936833391868379162) (lf 2031856) (lf 2031856))) (node (node (lf 3288604689) (lf 918828887084204056) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 8412616117599299239990) (lf 16040452267) (lf 16040452267)) (node (lf 8120901657) (lf 7969741112153366380552) (lf 8120901657) (lf 8120901657)) (node (lf 3293511) (lf 7674737338654227218470) (lf 3293511) (lf 3293511))) (node (node (lf 48930482233367) (lf 8412526031313100505116) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 8855419042361449857082) (lf 1531963) (lf 1531963)) (node (lf 6980149284) (lf 7453205258689818394636) (lf 6980149284) (lf 6980149284)) (node (lf 918820095219302428) (lf 936857581124190278) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 2214830105) (lf 8633895976193365557292) (lf 2214830105) (lf 2214830105)) (node (lf 1035937878814244998) (lf 8855419050058031251528) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192058063) (lf 1071957876316946452) (lf 132507192058063) (lf 132507192058063)) (lf 954863185889493046))))) (node (node (node (node (node (lf 90117) (lf 1026920777309929479) (lf 90117) (lf 90117)) (node (lf 88521290514576) (lf 9150422824656682041388) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729796874311) (lf 9150611991234194735176) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080995317913796782) (lf 909808495569223700) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 106507) (lf 1080976068271767563) (lf 106507) (lf 106507)) (node (lf 101166882275492) (lf 1116991671687970868) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027448519) (lf 8634112174264247173210) (lf 14027448519) (lf 14027448519)) (node (lf 3260675) (lf 828752502127362080) (lf 3260675) (lf 3260675))) (node (node (lf 11879456909) (lf 12080021528) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 8412634131997808754742) (lf 35737416605713) (lf 35737416605713)) (node (lf 136354006204616) (lf 7305676339897124077576) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260747) (lf 8781559997477323096102) (lf 3260747) (lf 3260747))) (node (node (lf 48930482233353) (lf 6863008536317934354460) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550815914) (lf 9150611983537613340730) (lf 12550815914) (lf 12550815914)) (node (lf 61029942616103) (lf 7969732107153134878732) (lf 61029942616103) (lf 61029942616103)) (node (lf 981870486713761803) (lf 8781650087062056714310) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1597573) (lf 12482723851) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 9150485875051465343020) (lf 12013887651) (lf 12013887651)) (node (lf 14027399305) (lf 128656551526476) (lf 14027399305) (lf 14027399305)) (node (lf 132507191877809) (lf 6272631657866327261206) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81000834017453136196747268) (lf 14630838362) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129204227498147) (lf 8043735278220454035508) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553901283135817486237712) (lf 6272523563778688778248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211535) (lf 1071957877122252832) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 116553870213144) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 131953610063926) (lf 3691421747) (lf 3691421747)) (node (lf 120410617757850) (lf 7969903241739952013320) (lf 120410617757850) (lf 120410617757850)) (node (lf 3187075) (lf 7453376411968333201450) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 10469507100) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362469408) (lf 1053954470104891456) (lf 4362469408) (lf 4362469408)) (node (lf 62129454243941) (lf 999900281742016524) (lf 62129454243941) (lf 62129454243941)) (lf 94567328645164))) (node (node (node (lf 1409392645) (lf 524299) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 8486484153190006341676) (lf 12148056197) (lf 12148056197)) (node (lf 129207314784459) (lf 8412697198885266473044) (lf 129207314784459) (lf 129207314784459)) (node (lf 135255098540210) (lf 891795196571336726) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 385035) (lf 1117012562409111563) (lf 385035) (lf 385035)) (node (lf 26391299309580) (lf 8634103146174271488052) (lf 26391299309580) (lf 26391299309580)) (node (lf 5704933443) (lf 5903633718300100444168) (lf 5704933443) (lf 5704933443)) (node (lf 3277083) (lf 7969759141945038684196) (lf 3277083) (lf 3277083))) (node (node (lf 99516339626131) (lf 1080976068271767576) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140413874196) (lf 9150666024534118629430) (lf 29140413874196) (lf 29140413874196)) (node (lf 5973352481) (lf 828743704692031500) (lf 5973352481) (lf 5973352481)) (node (lf 112159514787864) (lf 8191327243009885143088) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 86322065875085) (lf 9150539909450900865052) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295867593) (lf 1026940568519524416) (lf 14295867593) (lf 14295867593)) (node (lf 60480320979018) (lf 675621314945531924) (lf 60480320979018) (lf 60480320979018)) (lf 837768496066019380))) (node (node (node (lf 581639) (lf 954873081225707592) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 8855256909476329340980) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082829) (lf 128657491050586) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121139288) (lf 8781415875692177211418) (lf 8121139288) (lf 8121139288))) (node (node (lf 1695903) (lf 774704900767711256) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 918834384642506806) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 7453205256490795139080) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178801) (lf 828759099599880230) (lf 3178801) (lf 3178801))) (node (node (lf 10256632915856606773254) (lf 1117012562409111576) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 828762948696850582) (lf 8043735281518988918842) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15772475619) (lf 6125012663782550487052) (lf 15772475619) (lf 15772475619)) (node (lf 774704907143184412) (lf 999917876880851032) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 6375596055) (lf 8043591158634331406380) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 8486457146985404858440) (lf 1630279) (lf 1630279)) (node (lf 62129856929871) (lf 828753600833699860) (lf 62129856929871) (lf 62129856929871)) (lf 1080962875944468532)))) (node (node (node (node (lf 548871) (lf 1035927979182309430) (lf 548871) (lf 548871)) (node (lf 10805805200) (lf 11543248940) (lf 10805805200) (lf 10805805200)) (node (lf 57729259986953) (lf 8855491107652069310536) (lf 57729259986953) (lf 57729259986953)) (node (lf 1076488969238724782) (lf 8191327227616722354196) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1155211) (lf 14228185172) (lf 1155211) (lf 1155211)) (node (lf 101166882259080) (lf 8043681235024925491252) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966972619) (lf 9150639022727563657306) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 747685506053357600) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 837769590141796376) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 9150503894947532996662) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 909828288926007304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342673) (lf 972868785957175334) (lf 3342673) (lf 3342673))) (node (node (lf 85231410240267290920763402) (lf 100066027552796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 918844280247222336) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407143526567) (lf 828755799320117260) (lf 131407143526567) (lf 131407143526567)) (node (lf 1035913685531148316) (lf 8781650089261079969866) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1597575) (lf 1026922978950807610) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 8855355984270085161004) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 8634058123372137234508) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 8191102048734865047574) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 15436177510) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167022243) (lf 9150539922645040398388) (lf 129205167022243) (lf 129205167022243)) (node (lf 132505178579145) (lf 7969624018563054534664) (lf 132505178579145) (lf 132505178579145)) (node (lf 3326223) (lf 891800694129475616) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 126450682822680) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 8634058111277509328950) (lf 12550840499) (lf 12550840499)) (node (lf 778319) (lf 936823496263729160) (lf 778319) (lf 778319)) (node (lf 94567328481304) (lf 936842187961401386) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 8043618172539877081226) (lf 1080949679992602652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1728707) (lf 981901273039798336) (lf 1728707) (lf 1728707)) (node (lf 62129454243913) (lf 8781541968785162420236) (lf 62129454243913) (lf 62129454243913)) (lf 918828891312324652))) (node (node (node (lf 11074084997) (lf 119856096297024) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 8855473077860397006892) (lf 125906229502117) (lf 125906229502117)) (node (lf 8043708269824413548682) (lf 8486529211176512684116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 1071939182069088278) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 1080989262411497483) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 8855491096656953032756) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 7674521149379438624776) (lf 14295916739) (lf 14295916739)) (node (lf 3277089) (lf 8191147092427720228900) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670533) (lf 1026937269984591896) (lf 117108525670533) (lf 117108525670533)) (node (lf 101167217918116) (lf 12482773050) (lf 101167217918116) (lf 101167217918116)) (node (lf 51682952740896) (lf 7969660049559096819724) (lf 51682952740896) (lf 51682952740896)) (node (lf 1138712) (lf 972886383511928902) (lf 1138712) (lf 1138712))) (node (node (lf 87971467575436) (lf 131951865233436) (lf 87971467575436) (lf 87971467575436)) (node (lf 14295834757) (lf 1117012562409111616) (lf 14295834757) (lf 14295834757)) (node (lf 131407411962059) (lf 828747003763834900) (lf 131407411962059) (lf 131407411962059)) (lf 900818890580885556))) (node (node (node (lf 1630343) (lf 981894679258415176) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 8412553066105004310580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 128658162139236) (lf 1695823) (lf 1695823)) (node (lf 136905775325369) (lf 936849887898239002) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1140957193) (lf 1026906483658555416) (lf 1140957193) (lf 1140957193)) (node (lf 385063) (lf 1026920777310011446) (lf 385063) (lf 385063)) (node (lf 1777753) (lf 720650714149552136) (lf 1777753) (lf 1777753)) (node (lf 3309873) (lf 909828290939273254) (lf 3309873) (lf 3309873))) (node (node (lf 100065692762246) (lf 1117021358502264856) (lf 100065692762246) (lf 100065692762246)) (node (lf 1107986675685179542) (lf 125356808634426) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15772442787) (lf 7453178237092054122508) (lf 15772442787) (lf 15772442787)) (node (lf 837755296490422283) (lf 1071978769453793374) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 14966595743) (lf 819749694476828716) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 119860189937736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960551) (lf 765693307493105684) (lf 7449960551) (lf 7449960551)) (lf 837769595577647158)))) (node (node (node (node (lf 286739) (lf 1116992772475125814) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1053936877918748716) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 8412670172889455689804) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856716849) (lf 5903651740395191353366) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155085) (lf 1026937269984591883) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 9150485879449511854132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 9150639028225121796196) (lf 16040845519) (lf 16040845519)) (node (lf 3326217) (lf 7674638256163890004000) (lf 3326217) (lf 3326217))) (node (node (lf 7674638256168252833928) (lf 12214255640) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030849709) (lf 8486457137089800208438) (lf 132503030849709) (lf 132503030849709)) (node (lf 51683154018330) (lf 101164197412872) (lf 51683154018330) (lf 51683154018330)) (node (lf 3228009) (lf 7305703380186586021930) (lf 3228009) (lf 3228009))) (node (node (lf 102815008792731) (lf 8855256896282189807644) (lf 102815008792731) (lf 102815008792731)) (node (lf 532535) (lf 1026930672914726976) (lf 532535) (lf 532535)) (node (lf 131407143297191) (lf 8781415867995595816972) (lf 131407143297191) (lf 131407143297191)) (node (lf 1080949681804935196) (lf 999913473465630800) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1335443) (lf 1080966174479351866) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 8486457131592242069548) (lf 12148056227) (lf 12148056227)) (node (lf 99740291179273090748661770) (lf 9150639015030982262860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 891813891356016662) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 1026940570868416602) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 128654940913716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080978823360118984) (lf 6124985639985762959368) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3211543) (lf 8191327234213792120864) (lf 3211543) (lf 3211543))) (node (node (lf 29139004465171) (lf 13422362648) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 8634103147273783115830) (lf 12282388643) (lf 12282388643)) (node (lf 122610177917086) (lf 999873891047030792) (lf 122610177917086) (lf 122610177917086)) (node (lf 100064886702104) (lf 891813893100847152) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 15944730714125) (lf 9150485866255372320796) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1080980466318344256) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 8191327223218675843084) (lf 66527500738633) (lf 66527500738633)) (lf 1053936880133685292))) (node (node (node (lf 1155205) (lf 126453166161984) (lf 1155205) (lf 1155205)) (node (lf 10846928735012479320070) (lf 7379517383576880857140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 8634112170965712289876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130791) (lf 7305631313796454940698) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 1117019160485757030) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 7822257256844736544822) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 981901281160872082) (lf 5903651732698609958920) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227943) (lf 7969885242734605287460) (lf 3227943) (lf 3227943))) (node (node (lf 954848892909928580) (lf 14630469656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 1116994970222854202) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 5682272791614206427148) (lf 7181475939) (lf 7181475939)) (node (lf 126452897726488) (lf 936859785516154954) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 2214846491) (lf 8634103132980131954716) (lf 2214846491) (lf 2214846491)) (node (lf 15369609349) (lf 1080990361923141696) (lf 15369609349) (lf 15369609349)) (node (lf 130857656139978) (lf 6125039689778361270292) (lf 130857656139978) (lf 130857656139978)) (lf 954862086377865268))) (node (node (node (lf 79791760533807327459983364) (lf 954875280248963148) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589991) (lf 918833285130879028) (lf 12416589991) (lf 12416589991)) (node (lf 7449747535) (lf 136354877866086) (lf 7449747535) (lf 7449747535)) (node (lf 909407) (lf 8781541976481743814682) (lf 909407) (lf 909407))) (node (node (lf 2214731785) (lf 1116978477548142616) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 7822320307239519846454) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865689) (lf 6272640657369000624136) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211591) (lf 101166210678822) (lf 3211591) (lf 3211591))) (node (node (lf 13745439023113) (lf 7822194192156302082076) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 8412697184591615311930) (lf 16711622839) (lf 16711622839)) (node (lf 6980149346) (lf 6272613637970259607564) (lf 6980149346) (lf 6980149346)) (node (lf 900805696441352220) (lf 8781560015069509140550) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 999887088878043286) (lf 100067101294636) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127007486173379) (lf 131954818023496) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507192090855) (lf 972878684514615316) (lf 132507192090855) (lf 132507192090855)) (lf 900819990092513334)))) (node (node (node (node (lf 1106053) (lf 918836583665713163) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013063) (lf 9150539935839179931724) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129789599792) (lf 7453205264187376533526) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 80999653353768227677749252) (lf 1080980468130512980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218878664867) (lf 8633995059783214399540) (lf 96218878664867) (lf 96218878664867)) (node (lf 62127843418185) (lf 9150666053121420951658) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260685) (lf 936849888300892192) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 1116992771199516696) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 119858981978166) (lf 132503030833297) (lf 132503030833297)) (node (lf 120410684874907) (lf 7969885227341442498568) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 972878685991010346) (lf 3285391) (lf 3285391))) (node (node (lf 120409073885339) (lf 8412553052910864777244) (lf 120409073885339) (lf 120409073885339)) (node (lf 483383) (lf 13690830912) (lf 483383) (lf 483383)) (node (lf 1071983720075411622) (lf 792710507210866700) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 810742500255236140) (lf 1071975465952804952) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1089541) (lf 112155286831115) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 126455380754476) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416455883) (lf 126458065109076) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 101165136936982) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980976582794) (lf 1080983764853276683) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 8634058110177997701172) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080978823360086160) (lf 7674512142180183867400) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3326231) (lf 1071944679627227168) (lf 3326231) (lf 3326231))) (node (node (lf 29139004465157) (lf 1080973869248479256) (lf 29139004465157) (lf 29139004465157)) (node (lf 6863008549520194945170) (lf 8855473083357955145782) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610177917086) (lf 6051198665889813790732) (lf 122610177917086) (lf 122610177917086)) (node (lf 4295163915) (lf 101166881767472) (lf 4295163915) (lf 4295163915))) (node (node (lf 15944663597068) (lf 8412670146501176623132) (lf 15944663597068) (lf 15944663597068)) (node (lf 15369576643) (lf 15435874368) (lf 15369576643) (lf 15369576643)) (node (lf 13282196226605860044872) (lf 6272568606372032331796) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1116987273641295883))) (node (node (node (lf 1105927) (lf 131950724382784) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 8043600170231632674868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43985633099788) (lf 9150639019429028773972) (lf 43985633099788) (lf 43985633099788)) (node (lf 2039929) (lf 828753601236353050) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 1117021359509012586) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 8486340043499488362550) (lf 1433647) (lf 1433647)) (node (lf 48384216547348) (lf 693629116385280008) (lf 48384216547348) (lf 48384216547348)) (node (lf 3195179) (lf 999889284209819684) (lf 3195179) (lf 3195179))) (node (node (lf 954862087519248516) (lf 16107044888) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101717107957911) (lf 8633977048683239768122) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504023779) (lf 7305586270103599759372) (lf 15504023779) (lf 15504023779)) (node (lf 131950724382744) (lf 972891881070067792) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 2080595991) (lf 9150666010240467468316) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878649868420) (lf 7822338331533634011208) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 1071985919098699946) (lf 7453205263087864905748) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1026919680415924276))) (node (node (node (lf 13490004101) (lf 1026932874555457612) (lf 13490004101) (lf 13490004101)) (node (lf 11879620745) (lf 1026919677798383668) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 8486529214475047567450) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 8781587012478017601562) (lf 3187075) (lf 3187075))) (node (node (lf 5436088337) (lf 954857684640038936) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 9150485880549023481910) (lf 16040452263) (lf 16040452263)) (node (lf 136903762026697) (lf 8191102041038283653128) (lf 136903762026697) (lf 136903762026697)) (node (lf 3342663) (lf 7969885243834116915238) (lf 3342663) (lf 3342663))) (node (node (lf 48929945346057) (lf 8486313007608072929308) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959775259) (lf 9150566947541339553850) (lf 3959775259) (lf 3959775259)) (node (lf 15369789605) (lf 7969714092754625363980) (lf 15369789605) (lf 15369789605)) (node (lf 954848891969896476) (lf 8781587036667273412678) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 4362346525) (lf 8855256905078282829868) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177416278150) (lf 9150566955237920948296) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192058031) (lf 7674737328758622568468) (lf 132507192058031) (lf 132507192058031)) (lf 12214919222))))) (node (node (node (node (node (lf 155653) (lf 1026920777309929483) (lf 155653) (lf 155653)) (node (lf 10805821596) (lf 900814488306450476) (lf 10805821596) (lf 10805821596)) (node (lf 44535120453641) (lf 8634112164368642523208) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855513644349823500462) (lf 7969930269934786052116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 221195) (lf 1080976070084001868) (lf 221195) (lf 221195)) (node (lf 96768164659336) (lf 7527172400960118521908) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966989007) (lf 8855473103149164445786) (lf 14966989007) (lf 14966989007)) (node (lf 3293443) (lf 828753601639006240) (lf 3293443) (lf 3293443))) (node (node (lf 14026940557) (lf 1026919677798285336) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446957) (lf 8486421108292781178934) (lf 62126769446957) (lf 62126769446957)) (node (lf 16644776136) (lf 8781415865796572561416) (lf 16644776136) (lf 16644776136)) (node (lf 3293515) (lf 8191291208715307974694) (lf 3293515) (lf 3293515))) (node (node (lf 1269787) (lf 819740898383806492) (lf 1269787) (lf 1269787)) (node (lf 12550815898) (lf 8855473085556978401338) (lf 12550815898) (lf 12550815898)) (node (lf 57731273252903) (lf 828753600296828940) (lf 57731273252903) (lf 57731273252903)) (node (lf 981870490002604060) (lf 8191291228506517274698) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1138823) (lf 12483387450) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 112161729380396) (lf 15235113123) (lf 15235113123)) (node (lf 14564270217) (lf 131955086458956) (lf 14564270217) (lf 14564270217)) (node (lf 16174948529) (lf 6493992586751244533782) (lf 16174948529) (lf 16174948529))) (node (node (lf 95117487743109) (lf 15301959780) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167038635) (lf 8412670159695316156468) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858317001) (lf 6493884492663606050824) (lf 114912858317001) (lf 114912858317001)) (node (lf 3244303) (lf 7453376406470775062560) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 524312) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 136351656640566) (lf 3959857203) (lf 3959857203)) (node (lf 999919527894007962) (lf 909801898499457032) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3219847) (lf 7674737340853250474026) (lf 3219847) (lf 3219847))) (node (node (lf 6862900449933387776138) (lf 981870486714056732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 1080976068271767616) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 101164465848332) (lf 66527500755045) (lf 66527500755045)) (lf 900814492802809900))) (node (node (node (lf 2483134469) (lf 1138752) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 8634058105779951190060) (lf 15369412773) (lf 15369412773)) (node (lf 129206509461699) (lf 8486484175180238897236) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023543) (lf 936831192845123606) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 1117012563684425818) (lf 647199) (lf 647199)) (node (lf 24741830492172) (lf 8855464075059188760628) (lf 24741830492172) (lf 24741830492172)) (node (lf 5704933395) (lf 6124994647185017716744) (lf 5704933395) (lf 5704933395)) (node (lf 3293467) (lf 828759099465662500) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670547) (lf 1117004865827602456) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557064724) (lf 900822184887844922) (lf 3557064724) (lf 3557064724)) (node (lf 6308954192) (lf 7305577262904345001996) (lf 6308954192) (lf 6308954192)) (node (lf 116557292929048) (lf 972874283515314224) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 88521223348365) (lf 125354795368476) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369609417) (lf 1035947767908483136) (lf 15369609417) (lf 15369609417)) (node (lf 60480320978986) (lf 5903651739295679725588) (lf 60480320978986) (lf 60480320978986)) (lf 98965106720820))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 9150404814656219037748) (lf 15503646887) (lf 15503646887)) (node (lf 13758980237) (lf 131956025983066) (lf 13758980237) (lf 13758980237)) (node (lf 8121024600) (lf 7674638252865355120666) (lf 8121024600) (lf 8121024600))) (node (node (lf 1695919) (lf 819740897712504856) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 954863182198341686) (lf 3154468903) (lf 3154468903)) (node (lf 14295916693) (lf 7674566185375712411656) (lf 14295916693) (lf 14295916693)) (node (lf 3211569) (lf 7305703377987562766374) (lf 3211569) (lf 3211569))) (node (node (lf 100615985488019) (lf 1035953265466703896) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107986675685277862) (lf 8412670162993851039802) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504007363) (lf 6272586616372495335436) (lf 15504007363) (lf 15504007363)) (node (lf 810733703893778460) (lf 118759604682840) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 778271) (lf 8633886968994110799916) (lf 778271) (lf 778271)) (node (lf 12027628456416746422278) (lf 8634031099575349706824) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7584211047) (lf 747678908983590932) (lf 7584211047) (lf 7584211047)) (lf 1116991672695062580)))) (node (node (node (node (lf 155659) (lf 1080963973643681803) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 981879282807078956) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 9150639012831959007304) (lf 57730333810761) (lf 57730333810761)) (node (lf 1974385) (lf 972858890352525332) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 14228217940) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8412616116499787612212) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 8855473108646722584676) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 828755800662294560) (lf 3227913) (lf 3227913))) (node (node (lf 11879587985) (lf 100059853537304) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 116560447045686) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 50033349713947) (lf 936849886690279432) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 999890383721447462) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 8043600157037493141532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362559543) (lf 954873077803057216) (lf 4362559543) (lf 4362559543)) (node (lf 127008828350631) (lf 7305676342096147333132) (lf 127008828350631) (lf 127008828350631)) (node (lf 1053928081825431563) (lf 8191327260602071187536) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 1204363) (lf 1035930178205564986) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 9150503889449974857772) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829040083011) (lf 9150566957436944203852) (lf 58829040083011) (lf 58829040083011)) (node (lf 974899) (lf 747680008495218710) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 16107266160) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 119858847760436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724066449) (lf 5534689829625983565832) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195157) (lf 8191291205416773091360) (lf 3195157) (lf 3195157))) (node (node (lf 14161240211) (lf 131948912050200) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 8855419040162426601526) (lf 12148170915) (lf 12148170915)) (node (lf 778271) (lf 8191327221019652587528) (lf 778271) (lf 778271)) (node (lf 98965106622488) (lf 8781587021274110623786) (lf 98965106622488) (lf 98965106622488))) (node (node (lf 1286173) (lf 1116978477548437532) (lf 1286173) (lf 1286173)) (node (lf 1859779) (lf 1026937269984591936) (lf 1859779) (lf 1859779)) (node (lf 66527500755017) (lf 7969903243938975268876) (lf 66527500755017) (lf 66527500755017)) (lf 954857684640038923))) (node (node (node (lf 1122437) (lf 125353386082368) (lf 1122437) (lf 1122437)) (node (lf 125905692565637) (lf 9150620983040286703660) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634004080183119200394) (lf 8634103163766457532500) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974951) (lf 6125039693076896153626) (lf 974951) (lf 974951))) (node (node (lf 1187975) (lf 1117018059967332363) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 9150639001836842729524) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 7969669054559328321544) (lf 14295916691) (lf 14295916691)) (node (lf 3195173) (lf 972878685588357156) (lf 3195173) (lf 3195173))) (node (node (lf 117110136348821) (lf 1053958868151468056) (lf 117110136348821) (lf 117110136348821)) (node (lf 101167217918100) (lf 1026922976333267002) (lf 101167217918100) (lf 101167217918100)) (node (lf 5906235424) (lf 8191020978444014092300) (lf 5906235424) (lf 5906235424)) (node (lf 119856096296984) (lf 999907981276201030) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 86321998758028) (lf 136349911810076) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369576581) (lf 1053967664244621376) (lf 15369576581) (lf 15369576581)) (node (lf 131407411962027) (lf 7305604288900155785236) (lf 131407411962027) (lf 131407411962027)) (lf 900818890849321012))) (node (node (node (lf 1122313) (lf 1026930675263766600) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 8633913994989921583156) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 131956697071716) (lf 5436465227) (lf 5436465227)) (node (lf 16711884985) (lf 972878684917268506) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214731789) (lf 1035913683047514136) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 1035927976698970166) (lf 7449468967) (lf 7449468967)) (node (lf 5973385289) (lf 6272631650169745866760) (lf 5973385289) (lf 5973385289)) (node (lf 3309887) (lf 936849888703545382) (lf 3309887) (lf 3309887))) (node (node (lf 100066162565254) (lf 6641602571436743295004) (lf 100066162565254) (lf 100066162565254)) (node (lf 1107986125593821334) (lf 128655343566906) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8634112179769926238370) (lf 7969687071156861091852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 837755301926486044) (lf 130854232637544) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 10671579287) (lf 7379517379178834346028) (lf 10671579287) (lf 10671579287)) (node (lf 113812943986883) (lf 125357748158536) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449960527) (lf 7969786154746709934100) (lf 7449960527) (lf 7449960527)) (lf 100064618348598)))) (node (node (node (node (lf 548883) (lf 102258876825611) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1080958476085624876) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 8486457149184428113996) (lf 14027399367) (lf 14027399367)) (node (lf 62129454063665) (lf 8191048005539336503318) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42333143965709) (lf 1026937272601968724) (lf 42333143965709) (lf 42333143965709)) (node (lf 90068884478223274941366282) (lf 7822338320538517733428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 9150666049822886068324) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 792721502327144480) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 1026920777309929496) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 8634031089679745056822) (lf 16174686383) (lf 16174686383)) (node (lf 50033282596890) (lf 1071957875511640072) (lf 50033282596890) (lf 50033282596890)) (node (lf 3309929) (lf 7969786166841337839658) (lf 3309929) (lf 3309929))) (node (node (lf 120407194837147) (lf 9150404801462079504412) (lf 120407194837147) (lf 120407194837147)) (node (lf 532527) (lf 1035937872303685696) (lf 532527) (lf 532527)) (node (lf 135805189808295) (lf 828759097855049740) (lf 135805189808295) (lf 135805189808295)) (node (lf 1116978478555529244) (lf 8781650092559614853200) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1597587) (lf 1116994970222805003) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 8634031084182186917932) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385855918090) (lf 9150666036628746534988) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 64877763379250) (lf 936849887629803542) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 6346382602072256233604) (lf 1026940571136852058) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 131953475846196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 941365585509941392) (lf 828743704423596040) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227927) (lf 972865487422292000) (lf 3227927) (lf 3227927))) (node (node (lf 29139004497941) (lf 981894675969933336) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 8855464076158700388406) (lf 12282388627) (lf 12282388627)) (node (lf 14967062686) (lf 5534689831825006821388) (lf 14967062686) (lf 14967062686)) (node (lf 102258473893899) (lf 936849889374634032) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 18143888187405) (lf 9150503880653881835548) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 1117009263874179136) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 972854492306014220) (lf 66528037642313) (lf 66528037642313)) (lf 1080958476085461003))) (node (node (node (lf 11074183301) (lf 128649974513675) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 7527091336166825705524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 8855473099850629562452) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 7453205266386399789082) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 1117019160754192486) (lf 1302667) (lf 1302667)) (node (lf 96768634470540) (lf 102266795671606) (lf 96768634470540) (lf 96768634470540)) (node (lf 1744981) (lf 6125012661583527231496) (lf 1744981) (lf 1744981)) (node (lf 3260711) (lf 8191246171619522560036) (lf 3260711) (lf 3260711))) (node (node (lf 954862087519248530) (lf 15301640216) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3691307031) (lf 7822320309438543102010) (lf 3691307031) (lf 3691307031)) (node (lf 7181492323) (lf 6051207673089068548108) (lf 7181492323) (lf 7181492323)) (node (lf 126453166161944) (lf 972888582535184458) (lf 126453166161944) (lf 126453166161944))) (node (node (lf 2214846487) (lf 9150611967044938924060) (lf 2214846487) (lf 2214846487)) (node (lf 15369674885) (lf 1117019159478976576) (lf 15369674885) (lf 15369674885)) (node (lf 130857656139946) (lf 6272613642368306118676) (lf 130857656139946) (lf 130857656139946)) (lf 12080701492))) (node (node (node (lf 9740205138888510980100) (lf 954875280517398604) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 954862082686713908) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 131957099724906) (lf 5302214727) (lf 5302214727)) (node (lf 7919747166) (lf 7674755346455666966554) (lf 7919747166) (lf 7919747166))) (node (node (lf 3288473609) (lf 810742494416699416) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (node (lf 8120901705) (lf 828753600028393480) (lf 8120901705) (lf 8120901705)) (node (lf 3227975) (lf 1071957877524906022) (lf 3227975) (lf 3227975))) (node (node (lf 48929945346069) (lf 9150359765465805717532) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622837) (lf 8486484160886587736122) (lf 16711622837) (lf 16711622837)) (node (lf 57181383442468) (lf 828750301761896460) (lf 57181383442468) (lf 57181383442468)) (node (lf 900805696709787676) (lf 7969930297422576746566) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 1318945) (lf 8043600165833586163756) (lf 1318945) (lf 1318945)) (node (lf 927851487757353094) (lf 136352864600136) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 132507192090831) (lf 999900282278887444) (lf 132507192090831) (lf 132507192090831)) (lf 900819985864507403)))) (node (node (node (node (lf 1138821) (lf 918836587893719098) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 109962706092076) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 119860458373196) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129386946608) (lf 7969714098252183502870) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 81000833945388945089052676) (lf 1117009263874179079) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 8855355988668131672116) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965261) (lf 5460866824533992112136) (lf 7583965261) (lf 7583965261)) (node (lf 3293453) (lf 972878685319921696) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 102258876825624) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 125356540198966) (lf 16174686353) (lf 16174686353)) (node (lf 122060489244874) (lf 8191246156226359771144) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309935) (lf 999900283755282474) (lf 3309935) (lf 3309935))) (node (node (lf 102815008776339) (lf 8633913981795782049820) (lf 102815008776339) (lf 102815008776339)) (node (lf 450607) (lf 981896874993221696) (lf 450607) (lf 450607)) (node (lf 1108012517094375590) (lf 891813890684928012) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 837764092583575563) (lf 1071978764487688286) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 872488965) (lf 112159514787904) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 131952938975276) (lf 12148121765) (lf 12148121765)) (node (lf 129206509478091) (lf 128657088397396) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859795) (lf 1071957876451164182) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980775231620) (lf 1080983766665396314) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 8855419039062914973748) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823225868432) (lf 7969660047360073564168) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3162395) (lf 828753601907441700) (lf 3162395) (lf 3162395))) (node (node (lf 46732801187861) (lf 1117002666804314136) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 9150620988537844842550) (lf 1482805) (lf 1482805)) (node (lf 6376071249) (lf 6124985642184786214924) (lf 6376071249) (lf 6376071249)) (node (lf 9328656408) (lf 1071957878195994672) (lf 9328656408) (lf 9328656408))) (node (node (lf 17594132365324) (lf 8486457122796149047324) (lf 17594132365324) (lf 17594132365324)) (node (lf 14295867587) (lf 15704342592) (lf 14295867587) (lf 14295867587)) (node (lf 1925227) (lf 828744804740546580) (lf 1925227) (lf 1925227)) (lf 1116987274916986924))) (node (node (node (lf 73735) (lf 136348502523968) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 8412535051706494795828) (lf 12282290339) (lf 12282290339)) (node (lf 5167988748) (lf 9150666041026793046100) (lf 5167988748) (lf 5167988748)) (node (lf 66528440295513) (lf 7305658335394219212826) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1433735) (lf 1117021358502264843) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 8855274924974350483510) (lf 3288719403) (lf 3288719403)) (node (lf 5704925204) (lf 6125039683181291503624) (lf 5704925204) (lf 5704925204)) (node (lf 3244331) (lf 828755801064947750) (lf 3244331) (lf 3244331))) (node (node (lf 1237015) (lf 16643981336) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9150485882748046737466) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772459235) (lf 7453160222693544607756) (lf 15772459235) (lf 15772459235)) (node (lf 136347495104523) (lf 999913478834339920) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 253979) (lf 6715425585324827770924) (lf 253979) (lf 253979)) (node (lf 1026937276696379524) (lf 112163608428616) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 1957999) (lf 7969714097152671875092) (lf 1957999) (lf 1957999)) (lf 1035926879670681652))) (node (node (node (lf 13490069641) (lf 1035940073810214988) (lf 13490069641) (lf 13490069641)) (node (lf 12416491657) (lf 1035926877187342388) (lf 12416491657) (lf 12416491657)) (node (lf 7449731143) (lf 8634103167064992415834) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 8191327230915257237530) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 11543085080) (lf 5436219409) (lf 5436219409)) (node (lf 1071953480082866342) (lf 7822338321638029361206) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 136354006204616) (lf 747672311913824264) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162443) (lf 8191246172719034187814) (lf 3162443) (lf 3162443))) (node (node (lf 18143619751945) (lf 8633886960198017777692) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 8486529196882861523002) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369781412) (lf 8191075021639542636556) (lf 15369781412) (lf 15369781412)) (node (lf 954848892238331932) (lf 8191327255104513048646) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 4362346521) (lf 9150404810258172526636) (lf 4362346521) (lf 4362346521)) (node (lf 1035941177349128326) (lf 8486529204579442917448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411994831) (lf 7969885233938512265236) (lf 131407411994831) (lf 131407411994831)) (lf 12214255627))))) (node (node (node (node (node (lf 286725) (lf 1026920779927552054) (lf 286725) (lf 286725)) (node (lf 88521290514576) (lf 918828887084367916) (lf 88521290514576) (lf 88521290514576)) (node (lf 57730333745223) (lf 8855473093253559795784) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080995317913600174) (lf 8191291198819703324692) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 352267) (lf 1117004866834595916) (lf 352267) (lf 352267)) (node (lf 101166211170440) (lf 7822320306140008218676) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040730831) (lf 9150621008329054142554) (lf 16040730831) (lf 16040730831)) (node (lf 3318163) (lf 7305658338692754096160) (lf 3318163) (lf 3318163))) (node (node (lf 10805715081) (lf 1080962874132037656) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672337) (lf 8633995060882726027318) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354006204616) (lf 7969786148149640167432) (lf 136354006204616) (lf 136354006204616)) (node (lf 3342667) (lf 8781587019075087368230) (lf 3342667) (lf 3342667))) (node (node (lf 50031738724379) (lf 7379517370382741323804) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550750362) (lf 9150639005135377612858) (lf 12550750362) (lf 12550750362)) (node (lf 61029808136231) (lf 7305658327697637818380) (lf 61029808136231) (lf 61029808136231)) (node (lf 1026906486276390940) (lf 8191327257303536304202) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1204359) (lf 981886979388424203) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 8412634126500250615852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013001) (lf 136353133035596) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507124760752) (lf 828753600967917590) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 112709673787525) (lf 15436144742) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816082649251) (lf 8634031088580233429044) (lf 102816082649251) (lf 102816082649251)) (node (lf 132505178595533) (lf 7305541231908302716936) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260687) (lf 7674737335355692335136) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 119852807749656) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 8412697182392592056374) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 7969930263337716285448) (lf 1826911) (lf 1826911)) (node (lf 85770966892568) (lf 8781541985277836836906) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 8043492070650799079562) (lf 1026906483658850332) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630403) (lf 1117004865827602496) (lf 1630403) (lf 1630403)) (node (lf 57731273498697) (lf 7453376395475658784780) (lf 57731273498697) (lf 57731273498697)) (lf 918828891043889196))) (node (node (node (lf 9463472261) (lf 119852807749639) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 9150566939844758159404) (lf 15369281669) (lf 15369281669)) (node (lf 129207314800843) (lf 8634058127770183745620) (lf 129207314800843) (lf 129207314800843)) (node (lf 991351) (lf 8191327228716233981974) (lf 991351) (lf 991351))) (node (node (lf 647215) (lf 1035953267681312868) (lf 647215) (lf 647215)) (node (lf 26391299260428) (lf 9150611980239078457396) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107586627) (lf 828744803935240200) (lf 6107586627) (lf 6107586627)) (node (lf 3178785) (lf 7305703376888051138596) (lf 3178785) (lf 3178785))) (node (node (lf 117110136283283) (lf 14227767320) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 918836583665762362) (lf 99517816152213) (lf 99517816152213)) (node (lf 6308954144) (lf 7453151215494289850380) (lf 6308954144) (lf 6308954144)) (node (lf 116557561364504) (lf 8781650074967428808752) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 720662262378037388) (lf 126454307012636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13758963845) (lf 1053962166686400576) (lf 13758963845) (lf 13758963845)) (node (lf 60480320782378) (lf 6125012668180596998164) (lf 60480320782378) (lf 60480320782378)) (lf 98960341893131))) (node (node (node (lf 1237127) (lf 13422911560) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 837768491032854580) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027432077) (lf 136354072559706) (lf 14027432077) (lf 14027432077)) (node (lf 16712130777) (lf 792718203792261146) (lf 16712130777) (lf 16712130777))) (node (node (lf 7600842271574581133446) (lf 85766202163224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 385067) (lf 12214337590) (lf 385067) (lf 385067)) (node (lf 14564368533) (lf 7969714090555602108424) (lf 14564368533) (lf 14564368533)) (node (lf 3244337) (lf 8781442903887011250214) (lf 3244337) (lf 3244337))) (node (node (lf 819742003734659206) (lf 1053967664244621336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1107986675685277846) (lf 8634031091878768312378) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15504007331) (lf 828747003226963980) (lf 15504007331) (lf 15504007331)) (node (lf 810733704162213916) (lf 1071975470918910040) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 10805829787) (lf 9150395803058917769260) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 8855392028460266979400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856897071) (lf 828755799856988180) (lf 62129856897071) (lf 62129856897071)) (lf 1116991671687872523)))) (node (node (node (node (lf 286731) (lf 1080963975456096310) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 1026915279751872556) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 9150666034429723279432) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856913489) (lf 999880488116797460) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1400971) (lf 1026937269984591879) (lf 1400971) (lf 1400971)) (node (lf 58826892337187) (lf 8633977045384704884788) (lf 58826892337187) (lf 58826892337187)) (node (lf 14966972615) (lf 9150621013826612281444) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 7453250305681208459296) (lf 3260681) (lf 3260681))) (node (node (lf 14027071633) (lf 918834384642424856) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 8043735279319965663286) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51683154083914) (lf 972878683709308936) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178857) (lf 8781650069469870669862) (lf 3178857) (lf 3178857))) (node (node (lf 85232590957989897410068490) (lf 8412535038512355262492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362559519) (lf 13422362688) (lf 4362559519) (lf 4362559519)) (node (lf 135805726941383) (lf 7453250294686092181516) (lf 135805726941383) (lf 135805726941383)) (node (lf 1053928084040663068) (lf 972891875701358672) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 1335435) (lf 1053944576715079738) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 116559775957036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979623499) (lf 9150611993433217990732) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 6494019608349008805910) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 16644104312) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 125356405981236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178579089) (lf 5682263782215928414216) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227925) (lf 936836690403262496) (lf 3227925) (lf 3227925))) (node (node (lf 7748434236364146507923) (lf 136347495432216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 9150566945342316298294) (lf 12148170899) (lf 12148170899)) (node (lf 6376087631) (lf 972852293282758664) (lf 6376087631) (lf 6376087631)) (node (lf 98965375057944) (lf 8191327239711350259754) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 18143888236565) (lf 109961632350236) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 1035944469373550656) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 8191264172823892541452) (lf 66528037642341) (lf 66528037642341)) (lf 981879286095626284))) (node (node (node (lf 10000375941) (lf 125353654517824) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 9150638997438796218412) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058124478226456714) (lf 8855464092651374805076) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974903) (lf 6272613645666841002010) (lf 974903) (lf 974903))) (node (node (lf 1302673) (lf 1053968765970890854) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 7379535399074901999670) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 8191029983444245594120) (lf 14698569923) (lf 14698569923)) (node (lf 3162407) (lf 101166076461092) (lf 3162407) (lf 3162407))) (node (node (lf 117110136283269) (lf 1080980466318344216) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517749035156) (lf 1035930175722225722) (lf 99517749035156) (lf 99517749035156)) (node (lf 1859683) (lf 666609717644263436) (lf 1859683) (lf 1859683)) (node (lf 125351036649483) (lf 108864000032838) (lf 125351036649483) (lf 125351036649483))) (node (node (lf 87971467526284) (lf 8634058096983858167836) (lf 87971467526284) (lf 87971467526284)) (node (lf 15369674957) (lf 1080989262411497536) (lf 15369674957) (lf 15369674957)) (node (lf 131407411765419) (lf 7453178241490100633620) (lf 131407411765419) (lf 131407411765419)) (lf 918833289358835764))) (node (node (node (lf 40133852209157) (lf 1053952273028038728) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416508069) (lf 9150422829054728552500) (lf 12416508069) (lf 12416508069)) (node (lf 5436465223) (lf 136354743648356) (lf 5436465223) (lf 5436465223)) (node (lf 136905708208312) (lf 101165405372442) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3288473613) (lf 1053928081825431576) (lf 3288473613) (lf 3288473613)) (node (lf 909359) (lf 1080963973643763766) (lf 909359) (lf 909359)) (node (lf 8120901717) (lf 6493992579054663139336) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 6715389547731715719196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416639157) (lf 131953878499386) (lf 12416639157) (lf 12416639157)) (node (lf 1876069) (lf 8191048000041778364428) (lf 1876069) (lf 1876069)) (node (lf 85766202163211) (lf 7969903275824812474438) (lf 85766202163211) (lf 85766202163211))) (node (node (lf 14966579355) (lf 7527091331768779194412) (lf 14966579355) (lf 14966579355)) (node (lf 127007083520195) (lf 126457259802696) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960495) (lf 891813891221798932) (lf 7449960495) (lf 7449960495)) (lf 100064886784054)))) (node (node (node (node (lf 548899) (lf 102263910039610) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1116987273641459756) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 8634031101774372962380) (lf 14564270279) (lf 14564270279)) (node (lf 62129789796432) (lf 828750302432985110) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 42334217707533) (lf 1035944471588290644) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884532267570048622602) (lf 112162266251316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465229) (lf 9150639029324633423974) (lf 5436465229) (lf 5436465229)) (node (lf 3195149) (lf 8781442900588476366880) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 1035927976698888216) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 8855392018564662329398) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066907) (lf 7453376393276635529224) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342697) (lf 8781442906086034505770) (lf 3342697) (lf 3342697))) (node (node (lf 102814874558611) (lf 837755296893321244) (lf 102814874558611) (lf 102814874558611)) (node (lf 532511) (lf 1117002666804314176) (lf 532511) (lf 532511)) (node (lf 1108016365720846534) (lf 7305703363693911605260) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1116978477548142603) (lf 999917871512141912) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1597603) (lf 1116994971498381370) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 9150539918246993887276) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385788735498) (lf 119860995244116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 972878684648833046) (lf 2023651) (lf 2023651))) (node (node (lf 7526974222789667537028) (lf 1035947770391609434) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 136351522422836) (lf 1417261) (lf 1417261)) (node (lf 8855378520966094717072) (lf 7305577260705321746440) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3277079) (lf 999887085186564128) (lf 3277079) (lf 3277079))) (node (node (lf 46731190542357) (lf 1026930672914726936) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824099) (lf 9150611981338590085174) (lf 12550824099) (lf 12550824099)) (node (lf 122610177917086) (lf 5682263784414951669772) (lf 122610177917086) (lf 122610177917086)) (node (lf 102263909990424) (lf 972878686393663536) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 17594132414484) (lf 116558702215196) (lf 17594132414484) (lf 17594132414484)) (node (lf 15235375299) (lf 14630469696) (lf 15235375299) (lf 15235375299)) (node (lf 13282160193960349040712) (lf 5682272796012252938260) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1080958477897957420))) (node (node (node (lf 1220741) (lf 128652189450304) (lf 1220741) (lf 1220741)) (node (lf 10847144912192639614982) (lf 7822239241346715402292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 9150621005030519259220) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781943) (lf 7969714100451206758426) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 1080992560946429963) (lf 1433739) (lf 1433739)) (node (lf 95119165653132) (lf 8043618185729653817398) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972369429) (lf 828747002958528520) (lf 48933972369429) (lf 48933972369429)) (node (lf 3309863) (lf 8191264186018032074788) (lf 3309863) (lf 3309863))) (node (node (lf 954862087049461892) (lf 15435874328) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 531454995955236886) (lf 109963645616186) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 7181459523) (lf 6272568601973985820684) (lf 7181459523) (lf 7181459523)) (node (lf 128651921014808) (lf 999910180299456586) (lf 128651921014808) (lf 128651921014808))) (node (node (lf 270367) (lf 9150620974244193681436) (lf 270367) (lf 270367)) (node (lf 1026937276964864194) (lf 1117021358502264896) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 130857655943338) (lf 828750302298767380) (lf 130857655943338) (lf 130857655943338)) (lf 12080734260))) (node (node (node (lf 9740205143286557491204) (lf 981896874993221643) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508041) (lf 12080119860) (lf 12416508041) (lf 12416508041)) (node (lf 6375989323) (lf 136355146301546) (lf 6375989323) (lf 6375989323)) (node (lf 2040049) (lf 8781559990880253329434) (lf 2040049) (lf 2040049))) (node (node (lf 5435957257) (lf 819749693805658136) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 8043681236124437119030) (lf 11745452199) (lf 11745452199)) (node (lf 5973286937) (lf 7453232278088559411208) (lf 5973286937) (lf 5973286937)) (node (lf 3260743) (lf 7453376409769309945894) (lf 3260743) (lf 3260743))) (node (node (lf 18143619768329) (lf 6715425576528734748700) (lf 18143619768329) (lf 18143619768329)) (node (lf 136351858475188) (lf 8634058113476532584506) (lf 136351858475188) (lf 136351858475188)) (node (lf 6778798116) (lf 7305631306099873546252) (lf 6778798116) (lf 6778798116)) (node (lf 918820090991050763) (lf 8191291226307494019142) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 35736342732825) (lf 8412535047308448284716) (lf 35736342732825) (lf 35736342732825)) (node (lf 8486430125394151096454) (lf 8634058121173113978952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090799) (lf 101165002719252) (lf 132507192090799) (lf 132507192090799)) (lf 954863182198259719)))) (node (node (node (node (lf 1204357) (lf 954865384912748602) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 8043681230626878980140) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 125358016593996) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194321) (lf 8191075027137100775446) (lf 16175194321) (lf 16175194321))) (node (node (lf 81000834017446539126980612) (lf 1117009264881107028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 9150503893848021368884) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436448785) (lf 5534653800828964536328) (lf 5436448785) (lf 5436448785)) (node (lf 3326221) (lf 999900283084193824) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 12482723864) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 126456051843126) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122060489244826) (lf 891787499989942280) (lf 122060489244826) (lf 122060489244826)) (node (lf 3342703) (lf 101166479114282) (lf 3342703) (lf 3342703))) (node (node (lf 120407194820755) (lf 8855274910680699322396) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732417493144888000542) (lf 1026932871938015296) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1108016365720617126) (lf 936849886958714892) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 837764098019508268))) (node (node (node (lf 1409359877) (lf 116557292929088) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 136350985551916) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 131955623329876) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 7674737329858134196246) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 1117012562409111559) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 9150566944242804670516) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 8191020976244990836744) (lf 1728595) (lf 1728595)) (node (lf 3195163) (lf 828755800930730020) (lf 3195163) (lf 3195163))) (node (node (lf 46732801122309) (lf 954875276826345496) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557179428) (lf 8855491097756464660534) (lf 3557179428) (lf 3557179428)) (node (lf 6376071201) (lf 6272559594774731063308) (lf 6376071201) (lf 6376071201)) (node (lf 109960223064088) (lf 7969885249331675054128) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 88521223397525) (lf 8634031075386093895708) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369609411) (lf 16107044928) (lf 15369609411) (lf 15369609411)) (node (lf 61030076801099) (lf 7969669061156398088212) (lf 61030076801099) (lf 61030076801099)) (lf 819754091852234759))) (node (node (node (lf 188423) (lf 136347495432203) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 8486322028001467220020) (lf 15503515811) (lf 15503515811)) (node (lf 5369339916) (lf 125358956118106) (lf 5369339916) (lf 5369339916)) (node (lf 66528373178456) (lf 8781397861293667696666) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1695879) (lf 1117021359777448042) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 9150422830154240180278) (lf 3288719399) (lf 3288719399)) (node (lf 5906276372) (lf 828750301493461000) (lf 5906276372) (lf 5906276372)) (node (lf 3260715) (lf 7305676356389798494246) (lf 3260715) (lf 3260715))) (node (node (lf 84022336846697872777953286) (lf 1026940568519524376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 9150503897146556252218) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789635) (lf 675616916899020812) (lf 15369789635) (lf 15369789635)) (node (lf 136348770959384) (lf 114361558171728) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 6375596059) (lf 7822230229749414133804) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964814980) (lf 116561655005256) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 62129856929895) (lf 8191075026037589147668) (lf 62129856929895) (lf 62129856929895)) (lf 1053941278180196404))) (node (node (node (lf 900799099506311300) (lf 1053954470104891403) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416589961) (lf 1053941275965259828) (lf 12416589961) (lf 12416589961)) (node (lf 7449862223) (lf 8855464095949909688410) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 972862188887408666) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 1116987273641295896) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 112162400469046) (lf 1450033) (lf 1450033)) (node (lf 14564360392) (lf 8781397851398063046664) (lf 14564360392) (lf 14564360392)) (node (lf 3195211) (lf 891803992664358950) (lf 3195211) (lf 3195211))) (node (node (lf 48930482233365) (lf 8855247889082935050268) (lf 48930482233365) (lf 48930482233365)) (node (lf 32438948806682) (lf 8634103149472806371386) (lf 32438948806682) (lf 32438948806682)) (node (lf 1892455) (lf 828752500785184780) (lf 1892455) (lf 1892455)) (node (lf 10470088732) (lf 972886378143219782) (lf 10470088732) (lf 10470088732))) (node (node (lf 87045020344130017658339344) (lf 837764092986343468) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1646665) (lf 8634103157169387765832) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 8191246162823429537812) (lf 131407411994799) (lf 131407411994799)) (lf 981884783385329718))))))
set_option maxRecDepth 524288 in
private def p34021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1136048844c88a30244228426b80d209aa15ac08f05690ab604782ac855f023c15742b1811e0ac27d9c08f1f650ace04782b287ef01ac1fb416f80ce05ba03fc06500fd02de04580b6816b022c05a40bb811602ea0b4c06702d13eb60468fac834f02340d341a5811a06920d4c08d03510fe603583f887f701ac1fd4fe3875e3f8a7ebc04d1fad3e7e0348f9e8db31b6414a46518ca218d283ed07d00e1059e0338166a1a7021408c81af031543462b48038a19f04740b5c06702d512de23384b682db019c0b64ddb9bb606c40d78d469bb735e40d98ddaa19b0b8407c83a106151b9603381e902d91b6e37286daa0ef0774030835520ed0ff603583fca19707ac29c508183d6082406985388ddb1c3437646d7a1021b5a383c6ef0e0d1af639186bca193045c0b8815ea18f0c9431a50c583d2039a834d06905313ed60478fb49f8301347e0501d85f2182a064c0c90c264072286c50d0c69095603082548d4f1a9c06450c380c20d5482150c18222120c07350bf8222265e24280e68d9f1b3c04f498393060e4c4cb50bd862a039a85dc3a103fd42e637886889fef01747fb50b7874a4262821d043019140861729020a16b1bcc37fc7250dfd42ce04782f101cd113e048844e8d43017406486a10e461a2403a80072045411618d80e68deb032482281608d4b032435086a50e461c8434486f500e600241f250af81921a8435287230e421a2437a90af07c9114e0488452a16301a417980e6a15b077404290aca15f002403a502d86aa40b2856c11b21570d5483050a9807a027a853c0f508ea425a7fbc30f1fee4082851c46d00ba0e9485150a580ba428e20283e68e131c2425150a1895e039a84fc37b16d11aae35580c8a13b032435087230d1201d284dc05d02ee058284cc5c1086d425e205868180ba1a0284ac6a10191407680e830ea047408c12a509180ba4242849c68d0dcd01e602e8078a1230104038508f82ee03cc16f902ca11b017481d508b87420c3a816c05d20961c3436b82530026001c816504b80ba1a4435c904aa087410c12c502f80320324817867c8dc31c343705035811e40d2844c11d2109421e07284baa10b019c0f88168a107085c16a46fb8dde1bea840c70d0d891b3e36780c88d471a8c064503186f60324818818aa0ff0eec7de507da0ca07fa83dc05d01d6026c03990798d1a1a6283bc11b02bd0a4e1bd8292a0eb021c149494d83ce073a34fc70b0dde1a7a34ec6e10e1a1a72477c8ef026a04e44df48ef929a04f44775073898213cc26d46a98d5203227fac32506811b6636c8ff5061541c62d28660a0df121c073506d892614da343c0ff0d0d41ae192833ea0d3032481786daa0cf1c8c36c46d38e421b4a832c6c90d1b1c84346506382ee07fa830c05f019241140b1505f821e082282ec6db0dca0c3282dc0491fd91a5e3928696a03f407c18650518e4a1b6a821d0430da540fe03090508d9f1a8439186948d0f022c02380b48cf71b3c36b867b0d0e1a2437c903ea0b31a94064468181921a84352867b0d021a2437a903fa07e01d282bc0c907ce1a9482ac7210de9414e36b870d0df141461098254a09f0e941f5504d81ce00b40b4504b80e200140af50498d2e1b9639286e4a08f024424080e6a083410406446b58e421ad2822c6b520871c8435250418d4e3fa40af46eb8d0e1baa81fc00907cd1ac639186b0a07b017c02080f302ee40ee038901b8192406c34446c38e361b0a814d0290d9d40e60ed815ea06f1c8c36746bf8e4a1afa81ac21705691bc639186f0a0670324818c6bf205f1c9435147038d861c6c3814167823a059a35bc6b70e361b52816c15f00e240ae35890298e461a22356c7250d593f860488fe0a04f1a1c36b50258aa6170a811c6d701921a1c35441ab811a06aa810c21304a506ae09281aaa03f032480ec6e320371c8c3505019811a06aa80bc6470cc1405627a85b50cbd088610f82210c85404e0fc8546a02319242d6865ea01f0ca41a6500d81ca14e2805c21b007140261c28387066e0aba803c643200b00cc01a856ca007089417c82ae897b0bdc15744b38966034c25e5001803e00d41ec4fff8432085c1c44ffd868e04840a84fcb88de18547e54fc7875e3f1a7fdc09109120ebc2294ff99ff2349c2018d1a9ff3347c69584071a313fde3678ff58e461b8a7f9c0cf01a614ca7f8c48f03e214ca7f7c0d301c6080a68fc40d0802347a1fac06b07e93fb6032810700fd00060048005000211bc20083e502c23fae37b8fe98e361ada7f3c32b06953f9606c80df0071086e10c821b0c853f8e035848907e93f8624584529fbf0d240a84fdd83d614ca7e5c0090002100c1f28fcb09453f6e329866e9fb314a42a44fd7820e3f56032842500fd3f4e08e81528417033406d8206840b082c06782049fa3121425d4fcf81c2081a7e6c10d063d3f2e37887230e113f2617a86089f8f0244244844a9f8b121425d80cf0a6d3f0e0f582009f7f02441d48fbe8a6b120c0358415074e0fda298c53501c614c27e0c0650216108c03f4fbf88c212042254fbd849e08ec01c4fbb8c963ee627c86629f6f10bc2874fb585f20ac27d9c21d05593ec62c98f9e9f5f048c09681c89f5b04b40d34fab89de30fa7d4c64b0cc53e9e26584cd00713e963318fa38c5a0cfa7d0c3050c393e7e10e82f704d5) (ReplayFast.packedGroup 6 0x15e290ac5b30b5e301a600c5a90b5a169460052138b5a3e6c78585871efd48462608510a41f16bc2bc520d8aa615da8aed15d07c9482e6a5817b1a69482608781011a91481e237840522cf459c1f452058b824172901c03d08ae02728ffc2bb23fd480602a8156a3ff026c34e9074a093164c1354189808a4122005c4790b820ba40788457013a1a5483386fd086610d4005801722ea062414c50e7a1ce1a628fec0f500e147ee08b811b1a6d1bd602f86f4a3f3016401c51f784220af483a51f58aca47ce32b8642a3e3034c06886068db70b7418586db20e947be16e821105720a528f6c47d0b020f9a824c457057e027c824830ca3d7184c18751e983da04940b751d1891247428f3c09908bd47962e291e3851a0e0a8f0c6290ce9477e08180b88bdb0cc41c1452f8a5e17b433a51dd8166073a8edc4931f9147662a88574a3af08f41a5415b823e06920aac15b003e05528eac4930c11474e08284b8a3a30ebc1fb51cf81660b621f0c6310aed0f5e1eb802307c1473625085b10c39472e08280b8a393014c23291c787520f628e2c5290a8d470e26484e8a3830cac1c451bf8106021c16151bd84960d3a8ddc19b039946e62778662a36f191c8ca51b58c7a15f402c83ab07b146ce11a8038a36317842e351af8aba174a8d6c4430a3946ae0cd851ea3530c841a051a78ac200e28d2c5290a25468e3238662a343136c3158662a33f07f42a6519d8c5215ca8cdc5610abe00e28ccc4c90a39465e04480870b8d41161899044a32b13ac3315193829a0d3a161c3050585464609e81baa31f09141a5518d854a17528c5c55d0af946261528382a30f0c941bf5185842e0aba8c1c0890106116a8c0c089010e45ea22dc49d08b545fe042808322fb07ec0dc517b8aa617228bcc4c10a2945de03086f920aa409c82c800f04a945d604484790e2d45ce045810101cd45c61d3841707e945be02980b69c2b07840ee81e51c2945b634b86f2a2d70e94205916987ce459e85c8074932f07ac0878996a2cb017c8278feb02c5458e0da809a873f0b841d0839ea2c3158c2e9515f85c20e8435486ed073d457685c8072a2b7011c05b515983da04940d245178a2e3eb28abc5630c0d455630785810be141f61d081d720f9454e0f0835502bd454608f81e7037e069282ec2b9042241721adc41b02d60d6c88451138c12444c30350d18ad643428a7c4850a71453628485308b1f00d4090812307fa16262c4858f0c85452e284853aa28f15fc29a46dd84260b941bd82990dba1b4c8a35149821a08228a3c35520414516070820886b70d6c1b083b387660ec43215143810e0b9c83486ab002e1bec1f25031810e0b9c8185069810e0b9c1bd9068a28340a412a507786aa41dc35b8252a27f43841ec513d89060fda89dd02904a5414e8298256a2730ca41a5513780a602d289ac35302d941e683c809ca2670bd4310831ea263188c18f50c580ce4312897c5510aed44b61749058a257039425a51298a12063a893c37b05ce1af4833912500260a62892c37b03ba062a891c15302b604841a551218c12181c88fc5630bb144762fa80e6a237123c1fe511985be160c30885f0a22f123c1fd51158aba1762829d05307d11abe3578698a227158c2ce5111874e443e24783f4a1c70af4871510d8d6a0582881c4832205442e2bd8642a213120c1fa468382c23fa43415107890612d2882c5230a75440e1d383f4a2030e9c1ec50ff806e0f6a384c7170e1143f60d68150a1f717642ae856b04a143e61d383fca1ef073410050f58afe0ff2879c21b04a143c68149020a1df12441fd50ed8922039a82ec2dd20ba0a52875c033024e0d3412850e98d1a01e2873c68d00e143960828467017112de08284b6a1c70114108809b0d3a0a5236cc0870572084436c50e1875a0eac32150df86460cfa86ec10f0969436e24d8458a1b304740b450d78982136286ac4e709fd43261ff83faa18305dc81c50b787fe14121b5c10104110d8e1b1863b06d542b612c90a9a0a60f9a853c1e904111b6616e86d88d9f020c367502380c2408a821c0612085429604490a69fef0b7c7fb467b80c619ea81ec1d520790a4e0438292a1170b8484550998112426284dc089216d425617590aca09f11dc827507b810641ea7e5c0fd1f95423e0ea90c89a3f01ac860472583aa426a391c1d5211d1c8623790a48e3f020c854471d881e347a03ac05d00e901c602e807080ef017403b407380ba01ca0c5c0850315094e0308252813f020c04f40a38106028a14ac08705290636042818c831f02140c743e780c60f9a04dc083013510ce044843287cb018c1f243eb80c60faa1f4c06307d1095e030825684b7018412d425980c209620b1c05f02c5058602f816082bf017c0af4431811210c221ac08908690276041809c8143020c050471b893a116214cc087053110de0448436852f021c14b467f8e4219fa389c7210e251abe39086ae8e2f1c8c84a46fd8e461bf2377c6ef0e3d1c5637787168e171bbc385470d8e1a1c72366c70d0e291b2e38d86ca8cfb1c9433e46858e4a1b3200cc68500311a0e34180188cff19fc00c467d8cfa006283ec0f300ba41f2810c061204140e608d805f2071434e0e990d2a007023c80144bd811e12f27fec0551ff9112e048844a817b022c05e40b9811602e27d8c0691f61)) (q (ReplayFast.packedGroup 6 0x1cc428280651a4e187c6984cfd80d2019467e4dff8bba1cc403580690b3637fa972c55b0af9231e2d685b3118d3a2637f86d09c1f0bac816459f8b3e1cc497292e71c1e4b447444e0f8812383a973c3ff0e624b2a972c3ff0e62104c20585051d13037c06d806b0a723df2707c0df1d123e5a2cfc59f08163c147074dff8cca234a2cfc0df01b601ac29c8dfe8b37167c31b859aa5c7036c970c0cd04114b7603592dca5bf1cc496852dda5ba104c2048f4ea5bb3d2c2058f64a5b700441f552d98c4a0a22967cf1905763cca357c1b50d5d35a66b48e53036635da6b4c1b5035e35a285bd2cf0822103c85b83ff0e6201ac2828f7ea5af01ac0338e1902e6376296ac6470ce94b4e22185d2a59f1cc496792d189ea22ba967c06b216e019468d83ff0e621412966c20f255542de39890b6a597139c28350b780ca100c2028401216e34ba964c3a50861489e0ed9226a57b08b42bc4cfb81b603341048cfa8d5f027435781408fa301ac0328d090806344a39cc06b00ca33042018cb68e634af439887d102ee1ce427585468fa3036c066873104121f4406f80db00ce14e470f5169802e001c8b452bd8e62210478292bca58f01ac033806519a2100c66452c580d60194675840319c14b0e2a8857299f7019c0328cfaa2db45b404e52c18272137a39cd2c30e724b04782806b00ca34b42028f7ca5831ce424a92c110c94b0e39c8495257e4b06035806508511ce67828738a57f1d2427b88648e731ce44208749257b036c066806503fa082467451578b3a455c2cf473990821ce43a480db019a019c0fe82091c3d1ce639c884101b60334104874903fa05ec7594f0d8c9a179433a4f0581be3a2606d85389c57343c0bc8cc68e73037c06d85390e7133ee6678cfb196a019c0328dc182e2331a67dc067199e019466f4ccf999e05dc0be8dbc999f375c0b98e16914f096c35b81628e7319b439c80df019a3d7433b84ba8fdb05dc74f47398e62037c06d80cd09f614e439c87ed0412229a3f6c0db01be14e4013801b199e055c1b887ec999f019c0328cfb199e05c465f4cfb80ce3a240be8dc08fdb036c06f853919f6019c013801b0fda3c14744817d1c563702782c06700ca0d5466748a780ce01946748e891c3d1ce6786873101b6037c29c8cfb00d601a40328739114e3c147ce862305114aee6888e3902e637d2786c0db01be14e47868739114d3a2606d80cd004e006c0b981770412377c715c37502ad33ee06d80cd00d2019c0328cfb1c5605dc1048e889e1b037c06e806b00d215fc3048efd9f3a3c3477e85811e1d3e767ce8f810b063e0a7cec5850b0e3e72782c06b00d23e4c7bb85851e091ce606f80dd00d601a4329859d0b3e19dc8ab47318e721cc495cc06900ce0d8a39cc3730e631ce41c98730a56f066c0e447ed83fa1fb23e8c1fd10811cb63e8872ca56b01ac03492b38ab61672958c68f0dee10141f2800900e54abe2e785d10b2d0e7e0eb839ea55b0b7c8bb52ab85be408a33dc67b04a94aa631e8641044d4a9e15a92a586620e12951c1ed02d14a861768254808f011c07f807ea53f3f941fb529d89220fda94dc0e301a6082294cc5fd0ac6165a94bc0d301a2182a8ffc4650d8b0ea4225469b886617c4386870483170dec15d869b0316001400991fe8d371b1436186e10d360a4c003809aa52b142c0c751ff85ba47fa949c1db0236058a948c3b70c854a3e172825aa51b015c1ed83df09ce10a24a5c1e102c5172e24685cb076e1132482c16906d91d163a2890511d604e44dd4905826a04f44a54745920a25e409b8aa48e5b1c9c3a2813d0e591f463e8876502721dea3e8c137026a1f42826c067209923de47b809911c9245e48b85a512294a2e04c81bca51316bc80b5287a4fa18bc2e1465f8c8e197a942c62f0aed471e2be8059238d4a0e2ae829f0ba94a0621e8468a4ff0cbc0a3834ea4fb14a4287527b81660b5293cc3bb079a00e288fc091011e447a93bc2ff0c3149d6045808f04960b5a939c23d06a145068a08074a4e313d4331526f8122023c31b85d89b170afc6c5449b8936185a936c091011a1482935c49d0a8949a62d78660a4cf09142be4dcb9bae372c0d88d429aa737241bd8d52a4cb192c330526384820b4a930c32324b5497e1918340a4bb022c04681cca4b704d41a04d53811602346a952598aa615d292bc2911b93023c6e49257036206cc6ea52579b92022c0478d3f035e35ca92ac4ef2341494e09881cc8efb02440468dc68e8f1df4929872f027a1d1a929c137026a1f4a3bec7290ece04e43be5251839a493e0988340a49b154c148924b885e1722726c08b011a072a6e3c4c90a45358e045808f05ad354e6b183551b6e384c0da8d529ac7022c0468e4d1b8e06d46b14dc98116023c0468d651c9e06d46e4524987360e443f75247807a45ae23a916aa48b08f416b5243898214a47db5241811602347288d67036a372a91fc4bb08d148f62948510a47700b406a816ea47313bc7d452378982136a6bdc1b31af548d62948828a46740ac0af523180a602e2111c223044a190a917c08705ba1aa2916c539019e12e2915c111097148a623c83a50b0e0faa913c11b0de9489604484770e2d488e17581e520b1488608182cb0171487e086921d83d6039a90dc2f10592486610b82ac8097012c03f52178b4e) (q (ReplayFast.packedGroup 6 0x37960cd8cca9b870cc41b24da98b5e1992352c6a5000600448ae4da78c7e16726bdc1771c1d35de0be803f20f935b619583849abf0ae48664d5b891a0be42e786048cf745a433d4d3184264a3a695cf591eda170478f4cab995635ec72b4d27999e343a65fc5b10b5616d46474c098bca17846024c0398063fe238ecc031a561c746974c03a07e32fa600c5a30b6216bc6044bfd980630045fe4d2381fe456a66ec2a305ad332e264851e999307bc0ad4cc581e211cc3674cb38c86438464fc567007112f610e84bc91a704b428d9018918f122c459c5190a6d1f462b484410ba51e2601f91fc8c07085413546018c0203943014703854a0b42324c6490cc1152e19186348a07161c950405b80ce0194281805b0a961c0c9718cc28e07102c03392e31c41152e033850300b6152c09883ff03ea1c0c202840b0fa2073c722806701be033403580690976187c6af8e2d1c96166c0da85870f111f461ff8cc90fa11c0e2a5850300ce01943818c9f036a07d402d813107fe037c06681cf1166332c25d806500ce01a4662806b0c3e33442cd85850f111c0e032850300ce32cc463443188621c0c0c648c7a58e332a3e8c067080a102c7224727838202da281cd2307fe1c9c3e8805b0a96037c066806900ca349c3a481731a62140c3368d5b25c63374672858511a6231c1e784b49ab705cc1ff806b00d2166c06f80cd00ca4b8c672861f097534c603292e319d5349e2a581710e91348e459805b080a4b8c9624cf98be6166a655c1b5035e35b2393c54b0e4e05cc3a447278a961c9c0ba87488e4f33e4032854b0262348c67383ff1a4e332465581b5039e1c9a693c06519ce22cc6934d2380b6384403280db019a33e410383ff01be12d46598cab035a11540fa8d230a7234b2691c54b0086045c65d88410d661a5c04e80ef0745346631c864106d933e62a5806502e24b8c6734cc981be03346534cc19ed63d5c2e08f1c9977078c0b04cb988c23efc8e183d8996f078c0af405ba5c6016a3a9c30507451a6613c857c80b71d4c2a5806b00b632dc34c8eab00d60ffc06f80cd082212d4753469980d61a647554cb780d635dc07580671c3201a4743813125ae078470746998822119c753405b80b61d4c2a5817d01e601ac03386991c7e0754033806b1c7e01a47078ef88d331d4c03580670822390c3a9841100d601a477f87530a9607540be80f31c1d016e02d81d50ea6152c033806b02fa03cc01f83ff01be033425a845500e2119c3458d5b0d2e1ce202dc7530a960ffc06f80cd096a12ec34c8cb308aa05f4079803f00d6016c312861f00e21a2434586970e72365c6d582df08c245d46d34cb381be03341ff8ca788ce12d234cc0df019a0ffc25a875300d6152c034869908ce361a34cc06700d601a4714811701be033425a845502fa00fc39c910d0d311d4e032806b00ce33242a592e319c2075408b817102c21acc1ff87531a3222ce2a090b68ea701940358ce101be033425a88b300861d4a459c4550d2e019403587530e7306d439c475388ce329a39cc0ed01391abe02180ed0d5d1c7e1aa87228b3f0d4c821454b99f20ffc06f80cd0056006c3a9854b07b2139c2cf8405081612d4704459f80ca0ffc015801b07b2139c06f80cd0e7212d465d454b8fa233e41ff8d231166152c3a983ff1966102c659845508f6037c066806900ce38246f28dc308c2119c25d81e31c06353c1d2871f2452167a38fc0eb011201a46f280dd00b600a437990550dfe1a5c82c84330e3e0b942de82b7055e37aa659c06508aa11ec06d806900b6009c65d8cb308c2119c65c83a51982161482786f30dfe10c4284850b195e069c97181ce91671d4c0328405080633023a9c06b00ca22cc6988dfb0ea632da698c7d119f20ffc691c4e70a0719b428148b399f20ffc2a585270fa2037c06684b508c213fc270851d0cda0f3c27585291166230468dc5b30cc91f461ff80df019a01a403287d11a0f4b6425d47d180ca341c3e88dff1a191f4668384050fa1341e032806b1a1234c47a44cf99eea152c7bf8cf91a0e346c1ff80df019a12d422a806900ce019402d80270036348c2058e0d1e8a3c2c724846108ce03d416f81e31f1236d4912803d050a1a5404e834921f9348e68d83ff01be033425a845509761834035806900ce016c013801b1bfa3cfc7208efb01ea078c16f846108ce3dbc6d4808908ee489401e901f0d2a027415f81ad1fbe3b4a68dc3ff257d341e96e8cf99efe152c1ff92bf07fe037c06684b500d601a4033806500b6341c68d8ccd19f211ec0f18d2f0b0a11842338d231956413c07792ac9eff3dfc7ba4e1180d6019481f8e109eff0ffc06f80cd0c4a12ea7bac06b00ca3dfc38e92d11eea3462968c407081234aa7bfd2d11efe3dd2968c06b00ca3fe469752cb8426408a81fc4091eff102c2028f8e9ef30b9481f4f7580d632fa708cff91a5e01ac0328ff9080234aa700c19b254937fe2058f5e9a6310447a74cfd9d36101474c462d8c5a0d0265fccbf081e10447bf4cbf9eea104c7bc4753882238022cfc61f1c21152e032859f0a963c1465f454ba5be1cc42cf83ff00d601942a585051a35152e39892d10b3e42dc2a58d310ea633f42c38dfe8ea7177403580690b02166c3a981fd10a134c61ff873101be03340328d3109764b2c6934d3187fe) (ReplayFast.packedGroup 6 0x36a44ec92f113a536a609e92ff09de48dc6d48c7ca5ff48f46454ac5958a2b345618acb25e22a9a956d17b0b92275431491b89d5b061496e49cfa60e1cb47fd828d08564bfc06980e3090212341038ead262a273c9569315236248f46fd8c84939f3fec1e2931526123fec98a842b078a273a98dc1850709273e98c923d178e273c6418bf703f617942508eb0a62b156c9884ead840e0a347564eb983f606f2756cffb08563ab4536ca6d236245ec91e8c7e9d5b4c5498d8c59188e26fc5d8852903f63ae4756860f1d6d4c6e98d923d139e04f42cd826525894c762a885a30ae54c6e98c923d178e273c63e8c8303f617942d18ebaa63348f464453178982137298ad31515494c2662c8c4717ca4c246295315a47a2aea703d04f15512ffe5ff8c7d094214a4703530fa61e3162989c28905920a1a988c6530b2d4c3e2f28c529e733cd474885411e71301e2f085eb180d4c362f085eb18a94c2e2948c36a45313c491453098bca14a42508f94a60f4c0c97f530589ea2f7a981c48d094e300e18c86268e3b300c38e4a8da2f62a32980c13d0272239a97fc72d25fb0ea422952fb8b66405a97bc1fb0a8d48f6260927c970303f43844b67898248f2396cb670e592df68bd85c71702177c5be52f3a2f646c45c04b83a2f62e0a5b3c091087e02cc5358b67039a147c26892f305b2085c02a92eca5e70bc415a802102ad2d9e535843b087e06640ca80b316ce4bcc16c4b6781222d9a979d2eb062e42ca975c02901ba0ad25b3c217047e4bb2535c19b258d267e0148217208a0b62396c72d0a3e18e431e92c714d6267c5b3843b23b24ac421f828d085629b41e283f50b424ab68d88dfb18a9267e146842b16ce267c8bd8c3896cf2d9c1c88bb094d71cb496392b10a3e134431e8639097e10ec21f809108564bac53592ad23b24bcc97b52f987222dba97bc28d22f616648d88dfb19194ab64cf828d085645ec33b92aca5eb0e445c152ad938a4ab46374a6b851a10ac53591b1156929ae146842b14d6267e2308465133d29ae8bd8a6b072229ea975c72d258e4bac5de52f387a64b4497652f189de36a2977cc0918154bb615a80dd00714bae1c88b6ca5d304f492a52d1842e15f2963c51f0c820e12944d28918994b1692f8b20a55b13bc09e84da958b45ec2e385e1158948565538acd14c245947d452079bf219cc6fa510b8c5e136281ac1e701cd382e09e83408e5b11943964c4f827a0d125b2c05b0f951cb6230872c94db45ec8d88c4e933b13b42778c0c91df45ec8d88bce8ee713bc457472d8a3610fc048842b0e5a4a843b988ef030a0a345528e0b22f6461c5b247738e5a4a84048843b0a3610fc3b988ef933a23ba4cfc99f0c4e486c2be499f8c420be481a82d8933b18dc4cdc2410af923be11182b501ba0bc401c82d90256442a3b9d2a1251e4a5428d8185051a10ac8ad920711de1dcc536899d22f6266c09e92df258d266e8c3899a933b488c4ce47738cce19a44cf8772970f07e449448efa52a456c95083dd251e02449588185051a10ac11192c5056a0bc45c3867925a2105c477899fa2f61d1470284f112a923be47792ad25ba267a903c42b030a0a341bf4b8785b2085c15a82f90c4d1dce47787729123461c5c347739be2375c2a08df48e5b10ec21f828d0122068c150872d11224ba490a472d8542068c0c2843f01221cb41e283d30072016c3e5877325be20e2396c43b087e024490382a1034610fc04883c7007201ac03284290e5a13ac26f52e987a600e4431c05b10c52246048842b078a0f1c01c889922f62242973c72d1c094856048920787ba006c02c9215240d4b7e09e92dd83f606da96bc5c915862b2c54785b10ae54b4633b91d90b354b1e8c3925516a54b1611182b50ada0374321812b00714ac610e82f705694ab68c38b4aa547106c2cd52a18042007c15a80e103494a5606880cf056a00cc0d2528f823e0562943c1fb17b148b627684ef17e948a62768932a44704f426f499f933e2672536c4ef230e2dc21bfc37f14da29fa90ac31705b1481e14e81a101cd382e8c38b66954b2a948bd8aa69c0b377470285411c1547f626d91eb8c660d024cfd1872362267a4ced1871339476617c860686ff1724318855306fe29aa536c39114d945a627684ef1525459627784f11211458e0fd854ca2b7079c103469b88f21a6a0c5c2e1031540c60ee9030a0d3077483450eb823a43aa324c5a50c91455607b92b0a21b03f48f550b780c2488a84dc4852459426607b9206a11f108486a508b83c6459283ec47d22a941de17590768b1f12442c74ff781ea3fda83dc63f0709413e2f09286a093077c94a503f8b4a4852801c04322c50a4e17382929ff303e48454fdf88f242627d9c47521353dfe01e907a9eeb07bc463473980861ce27b7c1e902d13d6609292a29eaf168c8ec4f3f85f6412278ec05f211d3bfe19583828a2f07bc28b4efb8b9a400a449c2f71f651eb64498083010e0b143d648938f5a08b44494ed39c06390c05c4e8780a2094272bc3a90899392e227844d006e0ed48d582b29c8b09fc3134e438042008c720c2af01ca113271fc5870cf5145631785149c5b066c2904e298336384628f8641071138260428087230d380e06880d3055e00dc2264dff89260be40734dfd855e0bc41424dfb8aaa17226f5c48f22e1)))) (q (q (ReplayFast.packedGroup 6 0x390c1d4844d202a3f92648c051016d225e33b889698070c8c98f48979922494460189b71806225c99a8ba926770e0c190833f04520b4499cc2ff266f07ec1d1533594ea0e0c198839314ad4bb69768342a6670c64168532f84ca1672601c89718062c3e18c8b0ea64f17ac53e5323827a4b9a976c63309b9300e60192ff18ed300e44b8c9124a210ac97f92ed13aa300c4da52eda5da2f446018ba6a5db4bb409e92dd25e706141c352ed958e2a7c601c45d241a08a404982d691330c6411482d0912f32441508c030cee4bb414692eb25e6225c62d889918a64c8c5f284f52021225e21588971bf6315a44bc42b1bf6172444b8629264649c45f152ed98060a84648925125da2acc97f89d9027a236c9759323133a137a991c09124f14c7e114833ea63312045ac530785164c0e69182d8a5e7156c2be824d07523f9422652ed98060a3421585c90a9e266a975c4d10346147a560cac31bf62b02973d1eb09b9300e146842b180630e48bd8c3c980719dc60152ad98d237ec6354c0398060a34648925108564ab48bd92e709de31da973d17b2446468c4ec52ad98063244928842b18d64ab42778c6ea55b0a349568c6f234304f48d04c038cee300a963cab322f62aba8fac33123e9300e6488c03242b120472b4c03a58e0e0428d842b19220a3460185dd091a407422691f50b8e485296bc3af091211325ffc48117fd4a3e0268428a4a3066c28f8e1109a20ed4150844d01a6038c7f280af263132463968e2904152c3e12082d0907f0e4c58747738a520e1c0c2851284171dcc10580e325f91dee7d48b1a8ee71cb41c3820b034e00d4981845284171cb470881a10346061421d843f0416494441f877b19221dca928c09116fb41145be82d104320e0a105c72d1c2219dc928801b251e1dcc231820a8ee70c6416a420b8ee6082c28092e6a5a3118c31282d4a4a30244396843b1c2206840d1843f11dd3246049917c96fb411401c8b7781620b52477d04505a20b54058823100710dfe32c864285370f0c2828c9105360dfc96892b11ff60a342159251097e18e431e85a116ee23bc1c88b7c96ef49f45bb525185360dfc92883d102a213a21bfc29b06fe4bc41e882a101664a9e95392c581223e9c27483a9028a00e2953c0910752139c01c819703990dfe1bf82a101220a6c97883d1075200e4950c33907094a5632a83730cdd47360fc854c951b02445464c91853611841d4845317ff12346014b87970e269a5c1c4f509f224da5acc48d0c4d274e63b893989ea13e449c437f85420a6c978809111223e9c1bf499f81222d64274437f86fe19e414d82a1051a0f3c33b889125e202444cf89d316b3047c546c3a90071274e215917b030a13a427591a3234a32024cfc185085646946314891803e008c436c1a701c6114a1bfc38105360a34215867707860ea422980e30902069c08f84e908ca199c321854f079e4b5c2e48bf110da0dfc11482d905fe473463a486d93a632444b3813517fd0dfe63a85b10af10a6e14680910856132421f843b0a3e061443692eb06fe02cc0cc819507860f4497682170536088c4cf82d901ce0fd408681090222477427386790ca61c741e792a7151a2a3a1bfc3cf06fe132428f886d17060f0c5ac8185051a10ac448918725e52e0e1bf84c90a3e21b41e18b59087e0f3c264851f2542024494a92b1030a0a342158b8304460ad497682f1023e13a43368e0780fe0a225c1c6530caa199c8e18e0702624b121bfc4c90a3e21b40c2828d08560f3c1bf4b7f823e05425add1710b352d66264851f10da10ec94a92eb16b200cc0cf82b521660be4230862696b3132428f886d01224a840c2843f051a10ac97683c304460f3c3228677260e22448bd8b5b24e22d625add187170522464488b5b230e2dfa983c42b06fd2d668c38b5896ff4bec5bf52a79c0e2d6e8c38b5a9c0f461c5be486d887e0a34048842b139e0f0c1e7886c90e3016c438483980b620e2436c86f22f6016c436486f80b621ba55cc13125b9273e0d182a107a200e2396c72d139e02cc55c8e0724a240640e6920102ae0b6401082f1056949460198035056a03942294e0781c2038c7034b7796ee0e445e34c7ba64e2b32621c5eb18f52ae64e7872d18864c7c9538ab901660a3421593070b9218c428a818524a112b625680e6a63f0a8498f52f180564c8a953c2a1053a10ac63192f117620e4c8d28b15030a4a9a621c72d139e0a84215931f265e310c9788c3926630a348bd4c4385424c7c146842b26624bfc8bd8c42a66319dc215917b19014cbe39689cf01662ae4215932f234a49f40c2863324a14cbe33b8c47265b4bfc645532b84524ca618c82d8a64f45ec5635325806a008c0ab4ab985422ae498fc0b3077e4c7c991c0df08a54c861db8452a63f02441df83d308a600e406980e3032e4c6610481ca95730a342158aa508560a3491e8abb22f62ae2983d17b236231fa978c42b24794b4624682f91c0d145628a85c8a02b08949684e07856a00dc2294a6d9546381c55349cfa60e273c536828d08564bc461f93192362191c1e2901517c94c668d88c5aa5e34c1c4e792ff25e14c262d49016a5ff13bc8d152f1851a10ac63c91b118ed4a260f68125034d36a61c98a60958b043c25d4a6d939e4c1c396828d08562b145368da918b24a2462d4da9a632) (ReplayFast.packedGroup 6 0x297e264842b14be323c1c98994991f07ec96e813109d213ac2a38c6f0ce6409252fc4c908560cc48f1917b1bf61724647854f23e5082e1058a5f02b146a609891a8a3eb04c48e14ab98c8e198c53dc4eb1572470a4ded25f137a3ea252fc64725d6379433184eb23860ea40988057089a0d147f280d304520a848b782d6937b04c427584e88417082c4de8a7b25ae10ac812917b0bba4c9c14689bb070526f62e392d7085640948bd85dd0bd60a341c1863b0c7e165c1c98a5e8b8f0e4c52e420b84160cc40ac8de525d61324048842b0f8a2a6c4de8a7c84170cc40ac84c90a3e06146f2842b0b8e082a4dec65723ea190c226856701a600e48b7897980b24ca22e3c3311379082e4bc81fb07064b7414681310b8e13a427589e082b3082c0ac8c3ca36708b41f041598cee05623b9c3310caa190a0acc1590ee6120497e477382b21dcc64091b31ff6313424683bf08a546ce105842b153630ea640c3a908a11dce105815919021dcc62051a786620e2a3b9cc8708561dca85ec091087200e419c83828ee7154c2e4828d0ee5321e8d184f9129132061058c3898a30e4c58c4bff8e1a1be2105c67704160564215923d26590f861f0833e841719dc1054a3792ea28dc4ea4a0980b20f72105c15904163fec1d48453091a11442538c4d08564bfc640472d830a0a341c446718bd6193433a450f89da435a105c20b02b210ac3968bff09824bfc6288553204a45ec146850f22f219c40c28a090c692ffe7fd842b25fe291c628822d204a17742f58c8721be166c1328b2e8e5b48f497f8abe841705641058bff089d082e105872d063249ea6d4c2af0705320654d923d190d314691e8c80946f08b492c4a0986420e224ddc63b0c7e165a328c3230ca105664dd815914d626da3d6c5dd0c4d056633b81590f5a26ec04892eb087e10ac5048a3718b6227c54d8da918ad28de0ac83c50c8e28dc9388be4946f02440ac92eb078a218c21f8bad045228da447c3a3111e0b1a5d6c57d07a6469a51bc42b067e18c419091e30b9128260ac87ad13760f145558a87112f191c93847ad8cee1eb2447c1b506891eb6215889702b226ec3d6888f141230f45288bac911f10ac44b8159137629d43d6caa1187a28dc51787ad18a24c143238661153618341ff84ab03f60e8c1ca839705fe0c0c31385dd204a4b5444785b70a56392e3899058946f28dc8d18c5a946f28dc8d18c5194a2314251bd1a3146d26ee33b8a6b13764bfc4e64c2f8cae0da2560c2290af926ee0ac89bb078a4bfc725813d185e10ac33b8bd7172e13b426d8a9b0c662f545608342985f392c4dd813d02b20f1433b922d03f606dc61784da9da712fc28f4e4ba5fe19dc55b4da9a5ca0f4c8d94aa58ab628ce32b932e9463146c32149bba5fe26ec5188a6b252128c697f89bb112e10ac5198a31154a29447694aa58cee2602519ca6b24a128c69988e289377225c4dd8a3125d228cc5528c13845a313a552c677149d28ce33b8c929463225c4dd8a31085628cc8bd828d027a2a94528c22d241928ce33b8c6e94634ba44ddc9bb156526fe6d48a7e937726fc33b89bb14a248e454149e5863a42f24ddc42b137640944f2839314c9279627781fb13c319cc2a349bf8cee0cc421589bb137b478c8bd49bba5fe2b1a0acc1591c5227844f289bf25ae10ac54d89bd146226ec1d4844d090212346264a31885626fc54d89bd25ae40942ee859b04ca26841c9898893cb225c4f089e5146a305c04c842b08b927964f0815925ae225c2158a3107521134240848d189a28cc54d8c15013227945d74a33953628ca518c9e1112e10ac96b8e4b153628c499a8c13182a08b4812833f0bba0c8c2cd826515f928c654d8a31146640942ee859b14120994956c39313e1392e4ef9335152927860ac8e2913c2392c4e452918cee2762725c1591c52278496b842b1c960ea42268481091a313433b92ff23232a6c4eb4e4b912e056471489e125fe3b4c21591911c96494633b89d4a32319dc4da4ed38cee25d2756c22d21bd25ee1d4844d090212346268a9b12f5392e8bd845d1c870af49064e41876a4a42708ca9b1499380e54d8c30989b4b94625c59b04da189a560c22925c927864f08159112e2b02617c4bf030a147a560d2e9158204f433b8e11030a464404c92dd174d2b0609e8aa58cee38447568a1693c3225c4f0842b266a2a5a54dc5550bd6170a4f2ce11030a45f20acc897153649440ac89e5187a0a34215917b012226ec725819b01ca40224f2c159112e2a6c928828d154a2b0425e828d25ae10ac4f24aa58856225c1468a9b24a205645524ac1946a305c99e8c4c93cb45ec6fd85c7189617742cd4159912e2a6c9288ed3097a0a3496b842b0cee056497f89e513b2066c0e6851f026212fc26e49e5a2f617242e389d50a9e15542ee819b191e168431c851e82b3225c33b8a9b24a20a342158e4102b22f5c8bd8bd082b3225c72086771536390c0d6815924a20a3496b842b13ca2b045278c33267a324a560c1fb08560a348bd813d035a3b4c70184bd1582456c33b8d39149202646174ac1885645ec96b851f0c7218f41da92ad089a12342d049e598f627948bd85c70b922b042ee854f26214cf611692c781320b12720c89715364944974828d08564b1a54dc033006a39024f2c9e515364cd604c845ca4a3)) (q (ReplayFast.packedGroup 6 0x21924bdc97b1c2313246f2819b0a46122c6f04a85893a1284542497b92fa0f241e7897a959740541c4497b95964bcc54b897b151e308c5454acb951213d455b45df8aaa177c2e24ac9891614e254ec59d0b2e098c3034a91951213dc4814905a5e62b2454886531ff62412548ca9d157a2b2c548842f1c212b2654e8abd159637ec5644f958bc23e54979c52915594bc694891a2a5a32a7455e8c2315954a9e06e82aea52313e44814f8b8a5217ac2178f8aa4fb0e141c3808f233d49c6046808f070d496627c84f51265494e06580d524a308247265217a33e00e4907c197070947de92e81cf039248c40cb80cd0071467e19b8339007142f63258ae686d707241b581cca04b0bc4157497d92fa3e46264877d1bca066c291848b18a614e26f0c3cf1cad308e2178c4698170cdc2b08642939f10bc827497d87aa0f241e083cf139e302c61184b31bc225f41e48beb09ee254a4bed025079225f45fcc49d09322fe24bed02507aa0f0422f854d012607d40e581cf011a065c27284e718ca17847c8860118ce194c95a897ca04b0f3c60e4de18a52311c2179025079e3092611c677184630b45fd8bcb0932258c618c4f7233d308e2948c470ce210bc6188887174e37841c98b0a9817273c1e483cf217a318c1e485291846302c22f8549012607d40e581cf030a04c48f2d1eb0a21302e24e84991815308e1e78c22a17b19dc6198c8b17ae303429484990a9207f44b549cf87920f3c4e790bd234613d45f551918aaa17ac8f250bd988e10bc8d184f517b9273e32389cea04b178433a86291f0b18ac2e285111d730a349794e4389f2254a708c4991f09380e32b82650ab616626fdc42f15353786198855b0cae0e14321808d1f4e099c649c59d0b3231ee24883f498a7038480449058ab62412623d1a524fa061431788ee920b4c542ce848d05f6181a447c65506620e0c1c284bd0326065c4824343860a223a162c343058a024c9294ba38c7a1662561c0991d712ae6182933694ff08146f04a138bca274e182861a9393311c3ca8c5292fb00e419b8cb290df0afc1a247958a523c32105c22d241d05660ac87951901056610581590cee31dc8d183c312711e5633b81590992147c0c28de504161e545668a7f157225f23cac20b02b2379443784c90a3e06143ca89c913b22f5c96e813512d527269758de5234613ac8e18057075211340698fe522de0a8416a82ff13924cdc5de479582b2082c6f284c90a3e061443789d3186627645eb8795149d274e0ac820b0992379428f818510de468c27591c30262272496e81bb1746026450949cf9272198a437c20b02b2132428f83c310de10ec21f92eb01220f3c1e8846500720cdc4e789d315862b3497d8a8e93a713244e98c7b13c2468c6498a4f191f3ab45a04c7ba346324c5278c0d192e08b490b49cf834241144e782d496fb182c313420b8cee082a436c52918bd082e105886d19012b1e13a859a94f72cbc1c98bca94bf2cbc7568a46946f2f441c98b3693c3195c2b3864290db0564105886d085645ec14692f107a20ea422988992179275e0278103016921b60ac886d079e31ba4eac4bd070526ce03f828a90db082c4368c8092f712642a2486d92f60564105886d25e210ac8bd828d07a2119444c92a6912308b42bb486d885645ec146815925e2468c275886d070e0e0c4488337133d23be477838692f705641e783c31706468a477c28d0b9121b632084cb099a21b41c5485d8c7e0e0a426d1c30f5b0ea414dc05707b5082e0ac84c90a3e06149758de504160a6c42687ad25ae10ac1d4844d090212346268e031c221f943ca9190909b05641e7820a8fcb2a6c5ea47c58ac208d42be429b841605641e7829a8c5b18b4331429b84160a6c0ac92eb0f8a0ea422687e523451f160ac8de525ae10ac4bd429b82b21324975851f25ae082c0c2842b05361f141d4844d0902123462691b7238604c40dd8a9b1742026450847c5a36e470c1ea83a9026211340dd8fe5012608e43e2429b87521134246829a8fcb13ac8e183d502623f941a2856115811f1615082d68f5b395c1ea83a91fca1d962b082390af9082e0ac8de50416132428f87650f5a10ac3e287e5078621344ba89b3045a28dc81285a70bba275c86f899504ca21467f1859a909b21345288a16909b10ac264851f08aa06141bc902522f60ba48be92dd026204ec27484eb22c64834078822d23ee1a7404f47e58f8a05646f2820b0992147c3b287ad0fca29444ba47e584161d9421587e5174e4cd450b47e582b21d9421584c90a3e061464747c58eca31ba3d6c1850856279c4c08ac7150631ec0fd8e4303711e5604c917c8ecb05646f292eb236e470c2e3c05702a10a6e0fd83a305fe395c24086268417171c105843b087e0564264851f03424bac6f2809108560a6c96887650f2a2f4442e87ac8f2b0244215933b13aa1e543d647658fca2df22e3c20b087610fc0ac84c90a3e06840c292eb1bca0a6c2e3876525a21f14048842b204a17742f5862706364114858806b0b3621423e2c091109a23ba3b2cde52676468c27a83c3135d171e21d843f0122171c3e288ee8b8f10ec21f80910b8e1d9447747ada08a1eb481245c7885607ec2f685c7204a29ec4f04899866e0e0a105c1590992147c0c28de50856082c52f8bd10aa6172414688992419) (q (ReplayFast.packedGroup 6 0x16fc04b877b129224fc02d896186560e140cb87ff150a4c142be83bf1f791dee48285bf0ef631223e5c49909ea15123bdc5bf0ef6267486b8c628ef71f2c2df893f09da1dec8d18c2c8ef716fc04b89050f9624fc276832b236a12644b091f30ef6319a4b0c961179640445e24961812e0cac618919112c124fe97f8bfa8f9716fc4a480968f2b2a545518aa7085e29b22dfc5bf07a619dc69383bf0f2a0c1c48287cb13be2a9c5438aa9127e29d23e5c5bf07a619dc69383bf0f2a0c1c3e58abb13c62af45458a79127f12842f089d28f9719dc28783070f9613147254795a54e3bfa2dfc9050b7e1e546088bdb173214a4423867f127d1e562df8c1d0b7e143c3ca4949865621d626283848f2b2e2c2949229126219fe0fe85468b7f24142df867f0f2a1264423930b0a89211e27b89468f2b2f94217904f0cee2f9a33fc905060e19fc1958385030a2d9c2dfc9050f2a16fc5d547958f2a2faa3ffc149049e0d3a3cac905060e19fc2768c6306562a1426c84bf09be04c41a7824f00b64c1432186532322318233fcaad0cfe2a9c217867714d919fe2878c23151d0c1e19e83068c374d1c30cc053039916fe5f08949073b1264618430792fa0c1c0cd8a6b0cee149c3988e4b070a1904291848b1cad0c1e4be89050c3230242df857f0ab61e544e4865b0ade19fc5d887ff0bc2465c50983ff148628345748b9d108e30cc24e852d0a56185c30d839d060e21d2521c39313ea2ebc5804a138bc2284c5068b91173a13b4250845f09b2186c31782bb0b89284e1c989f516020c145fc861a8fff2cb41c98bc88cff284c52245bf981218643ff85bf120a19fc63085eb0aaa17141468387030a2fda33fcc470a5210bc3388ba107262c122dfc90506624a940c28b130b7e19fc8c88c85148617845d7c49d13a52c4e623852916ce10bc3388c148fff1864615890507a62f1c0c2808d16260efc5d7863f233e15f460187fe975f0f4c9538382962714a45b3867116260e4c5d74c2b8c3225f41e28331070a061454283d3120a30ac6228c8311464c12641c57d0ee608a425f92ed09b204e42768934988b46446224c2b86622a142948731260a144425f8772981319dc4be4bf7948a2c6c1c98bb6976320fc5d54a45988e2d9c2178b9907262bf230cc97d120a18643ca855b1762284e0c29242939325f4329855b07a60f1469392b48f2b25f4329855b120a1dcc3ca92a5032e321c2ad8773120a46d23cac331150a156c1e992b48c3319dc4828a450c3227245098795030a41ec98a4619920a0f4c5e38185078a18625e3c3bf22d1291633b890517ee4a940c289c914272d9c6158c8919062f1c522849d14252fde1e28331070a0614482861993922d9c6448c83178e2fdc52285ab0c312ec65d88b67178e0e4c5954bb197620e4c58a4b3f8c9a2fba30cc3051f4218642508c0896730c1430c479596562cfc3ca8b38a62b2b0486f5243870a15f47ffc321263d392e1e283d31a4e3ffa643c3bb09a530f6178838298671784614c64f0ce9305e2f086749597122c226497d812e066c565897d070a0f341dd8641066e0ce47f2844d0a4525f604b8acb120a066c83d91c7236a148a09fc385066e0ce493c40979596025c09f8c6690eb392c2dc487384be167209fc13f18ee490c613413f920a310204bc09725fe04fa33fd191178916fe8c88c288a1b085c812413f920a321a04bcacb012e4bfc09f44c5830a2d9a09fc13f120a308c61e413f920a04fa261c1fd074504fe43a8873182e14a43388c15079a0eec4be92e4812f025c4828c0b265a2aac86b8abe812f4d0c565890518924bfc2868bfb165e322c45f88c3148e30b427684990646136426f845f0a8a116431784c3098a04fc04b84770a5a0cfc11582bd0cfe17142f790588a1b2d9c286850f24863032286cc331616311c3278529064614342df867498934c545f0889718914c5698a9340a6872b2c996890526860cc49a2d34507094d1e0e481cd020202e29a2c18516ce319a9a1cc492683316c6118c1aa67f178430b533b804200dc1ec5331809a0a12997c42f0a294cb697f890515964c52993c42f08b14c568d184f517b62f846118be4a3e7156c8f953058ac2157c90b52b5877e4ad27ffd07b0afa0efc7ff9216a56b4ad44be857c98b313b457d49c9939231628b4c385070e4b8419b8e049817302c54984ed1555302e8b484f5150d2e3627a8b8c9597302c535819b247e14e41e9843b0a46134406f80d9077e00e43208acaa47f03546294d278116024406580d9247d302e69387d518154b86046802524f93e3e7c78eb50a823e5a95fd19f07050a9e0148227054e039a916d22d24b23102953d0151c0b4a9c90b4d27920a0f1427e83d31c0a0ddc605802700ca019c06680db257e016c0ab82091a4e1cfa605d253181547de8cf9217202a0e0a708c3f50b3538162988905078a13f41e98e11004e033406d92bf02ae08240e784671c0a218c02d81390e7d38461988a8518170f4c1df921700660efc11a8bac950b02341c2497d846a485a4bdc16906c524161e783c107aa2414195814d24ba0d3c11d838523ee485c0c992e0920b0f3c1e4897b0cee12cc70883d5078225f4298890525e62a143988a911f1a1384273925d242e302c3358f5c92f70f541e483c112f60cac0a6925d069e08ec90b886580b6) (ReplayFast.packedGroup 6 0x35de6bb8ea2991f3ef46228c8e993f195c6128642982f2f8460b4c8f82860d32567c391159d2e565318b951f3a3c22644cf671eca3c6c7a58f55074a160434dc5c10d35321e531839116ad32161598c53235d2d5627a8b5499070da4635c1290c85318e20184111a11317e0cc934698b315f431f834a98a717642fb82ac989315f431f855f0ac20d3c623c14300713116196832f007130961998c249863014c8724c2d8a62132460f4c2b9f3619cc7cb4c25866a00e2611c4850969307e2988523032a14e424984850c4d307626485230386470a60ad015182a189a60bcb5307362bc260ad12b056930460cc8522981b49fc1a7832d007130263398f6098070be480a82b497f32fe433a4a939f4e00e40a284e88a1f2aac55f850f15252fe61c983910a522b5a5fbc0b308d12f9e1c8839315a92e3662c8b1889db2e345cb84ed17692e362778b8c97cb3cdc1d08e9c908f48a442346a580c61a925a4cb4907362b925f0c39307222b7a5edc1950a452f1e2948bca975f19545d74bc58242048c3214bb1a536072a5d7c33506c92eae2ae899a97432f2c5da850f172d2e7610990689733134428f4a678736299a590c2a51642066c1c34b2196420a940598b8b84820b5a590c2a50aba17642ea848d0d892c565d484f312492b3602880b8954f123c2144a61988213c44ae4a4f9d420e8479d4a358336148a509c2af05f20bc431349f9874e0fe24b0c28900960a0a49cc5a71931236e2178c26911f130463242c5952e0d2a04bc01d02ae4972015c2c50056025c63542c592c23e44162802b012e317c61191a3183e13d41e18bec90eb13e44aa475789de30e2162c875005700ac19c83370c82223c50982c513f213ac274814b11b624e427c83b90eae1d648cf48db91be236c4b5803909ee0ee460649f98056284c51a8a4f06620c8419f822d13f1293e51a8a13111e46cc5274a35942600ac195888f14c22b32162ca1300560cc419582c5164213bc5538b151d5a28d2590d1a3058929861988fa914c1284e5c58a130aa600ac1988b20971700ac19592f114252c86448863317312a8655091a2957b185480f4a13911e28fc528802b06562c8247ec63d0996324a439c565193d14462b3887280572af45c5802b142614a4288863389f223f2288c22d070a0cfc0c286330a2127e67d489f897333ea44f9402b957a2e2c01592909717468c55e4aa1a2ca2a82509ca131f222af472191a294272af43238a130cc613bc61b4abd957a223c0158ab70a520e140c28a3f0a2208b49424b21911e2ada55ec3850336223c633402b8056258616292ff12c100ae0a6834f048608cc447920f150a2af4542802b1c0a0e0a55ec24304662a5c7d384e90772141254bc233048600e252fc65704ca15941f7859c92c30b1454b91a2858b0b1443ac88f012e31ba162c88f147e25844478b8b173221d419083311642297c5b381850982154c31a8c47157a193c2e082c514c921d64478b8b12c22e7443a8c8a973b223c5c58b9912c20e140c28b67241a08b455f4b9997162304195888f26892e46114920c9717223c6204b21991e2b3252fca5f157d2c1e14685dd0b892c1618e84b10c4d2a5e27c8946952b0dc458349bf866227546e14959885e45ea447c961012e26fc4ac8a95160a223c6118393152d223e1c9888f16052c161c9888f164d2a565e68b9f18462f0a4acc9bf12b22c844ac8961152a2c12590cb21184619dc63a4b218cee3092583c14d06992c1633b8bc892b326fc4b08b2112b22e2a315c62b0a2125662948b0507262c1c24e854903fa2562583c88f160d2e2e4b08b21152b0e4c54a4b21976e2c145de4b13a09e10bc5124abd8a52478455e4b058a52154c2f08f850ce92b2627892c0957b2d9c75c85c4957704e41a24aa386ea19ba54bc88f16652a564478b1a937f26fc5058393111e27ca4dfc9bf030a258433b8a95152e0e4c4478b22953314a46324a97952e0e4c54c85110c5619d42f0888f16412a6618284c312a52a5e18284c3150d2a5633b8bbf14c62edc2888bbd0c56305a547c393166529b62f08a42947314a451c42c5845a0b124dfc9bf070a494c8d48a6c950f14a44a94a638a522eda4dfc3850656494c19c833112c214c433b92f3070e402417882f901a20384072820912fa0f0c25d89bf150e0e4c4ee8a63151717841828f46950f2a0453884a11f2929b6629836a948b041c0e74a438aa61712509c19b070912b62458532894b12942564a0d80d643b24f1c19b1b8d274e09c925e93930ecc1fe497d8392072c0278156908f211c5ef4097812e25860cd8a6b247e0e1432089499592148a482c49d152d23060cd8d6c913f038c25a4887a4560444072831e8f2b2b947dd89228ef704a40b545bf821e0824183c0e3097104fe18284c2812f0c1c32d809706561ffc54285bf027e00a40158e051dfd0c1e3ca8c77060e1dec55947958b7e0f143ca85bf110e025c460813e910f0c1c3bd8a99110e19dc55e48878bc212744f189d314f11e562df83c50b7e24143ca8097110e227c09f48878f2a025c29485bf098204fc7db88868f2b0c1c482877b129219dc3ca4949898221d419889490cee4b424a4c5291f6e30cc52a477b865624fa09fc32b150a1ffc982813f0ef615f249fc375231d1dee0cb907e8b7f24fc2df877b012e24144318960927f))))) (q (q (q (ReplayFast.packedGroup 6 0x2e545ae8b7c972b177494b804b041232f454392d51f412df63138b7d21412d7613c92f28fe71f1406e83d309fa0efc04b811f030a15f428391791f0a10ac23091d1245a1fcc8d1916907222d7204bc09700712df6725826f05f91a6e34d82e71e5d1a6e7978f7d1f323e5c7848f870b0a0e9434d4b6588ee40c2597d1a3198121a631c863b025d1cfe18a85f70c4d13f606e87c500560f4c1df92e109fa110c7168a3509a23c1227ec0dd077e0f4c1e784fd16ca218c438805b0e7e04e4839886889fb4b848fb40dd8f8a13f41208319161e4b942be82d9011e157c2ae805301520374013921718063052522c65704ca324a41ccdb31e5e3d0c73e818b81de062a40ccb9524262eea3f9c71d00fe011c52244fd90324b9411484fd0782156c1ea87c51072494c549806900d62b7c3f9483989fa20641e08be122f20f5441c87c509c22cbc2fc8e5716fa30b46e34b7d97c2206459785dd09fa139c27084eb07820f543e2855b24a64d1c8f0812b0c8647cc322866317f22f02597c4fd09ce20e41ea8627113e472c82f81ce90331f145f084fd24a620641ea83c1165e2a4a40cc05b10312cbe41c84fd17c2494c59783d509ce41a40e78b7d01a24c12597c55d0afa0f041ea8229046a36fc89f8a930072139c62f494d89ea242e27c8740907320e4972827904da08d427e83d50782156c5f0910121da494c31092b50b323844428806b091e191432b8a93233213ac3318b2e9073242c5f0910121da0c7427e83c107aa4c641fb84b524a64a7c0a284e700fe1c7440c8c25129a00e240cc8390722206298cc3d50782036406f8c25129a037c1e083d501b21414549531584e60db2979c36304da15f4978c63f0c6e0d9a94fc3d5063a4c124a6c561046a0974113490ba5e608a43f9827904da09ec11a824717c244048768315063a13f41e0890b09d6494c549490b8fe602e4485814509ce4a7c54692f092171fcc05c890b2536082406a894ca60b02e49a381cf03ce0822979c315063a13f42be83d50ac209ac923c37700fe0a1a880c315063a13f45f0855d0afa0f041ea9231045208d46df8f85088e440489fcb6500b641ac40c51018efa2a4c54680e709ce2e640cc81eb038d41a605c91cb1e29366635f868a9217071c8f4890a9b23035429c4c1f8b22190a485c1c7199e06148d18fa08a1f0e4448544fda0022f847fb91b50a1e440427e8d9920d2033c06992970c4e30c486e81cb2032307c6c850698a1e440427e8be11fee48c4834923f228a2df2834d1010afa18fc31b913f009a015c14281cf04c22df227ecbe1063a41a491890ed09f94406972855b04ca2b7c123910089fb491c123857b04f609b413c83d9238e0e9c27e922d25e33d947a58f1b1b42343c7aa8eef08ea102c2c280eb05ca19ea923c315063a15f431f8637227e007400d8057129a3afe94d81ce929b039c4a681cc8a1f46d45f0924725e208a42bd91c71d7e48b460f8d910a1d4bc62be863f0c6e44fc02683770515491e8008be1063a48c49788229048e15ec11a827b04da09e497983d9238e0cec1d390e10cb215fc2cd862309fa36847b28f551e96343c7ad80f1248d4bc618a92e50afa18fc31b8561227e09ac02692f095bf195c2ce450fa3462b7c28752f39816437c57952f186ee0a1a5f0c02b0aba15f4123823517c20f04929921710e24bb692c91a28fe72d9402d90df0fe52f86015855d0afa091c8da91c707b20e9c97680b9186203fc51a850717c14bb6015855d238e46bc2be824707b20e9c8da9001146a187c91f850724524d1c0c98209020e2f8638e922d234624f428792c117d12e36085828895e72bcc5c64b2f97c22cba968c5f30bf60ad295ac6250c423132953c0d12289490e0f39018a47f073c0e5811f24012df694d90dd16f948a602b8156a143129c850520f866a40628f0d01901b600e2647c2d705b20c4c15a424f849e323a8cbc1cf0396050c8cb4dc185220b02667cccf19be370465a51a98be617526dfcf851c3a1b1410b8dbea32f023401c51798aba4b942f98f850baa3c4644988509d7f3e148c54d8b9e22362c75f5169976a45e45e54f15a52e189a764cf7507093b0e0cb8143039936665ac83a9159636468da851d2632395a5acc3a908a2114c2538b589b07360c78a8d99057a3b226c1cd8305720afc6c84d839b060aec76149e987260e444f45165a29e148289ec091175a06640e54b9983322e62876c2f10561439629c8520a0ff0bc417a85d4a0f7157497285f324361752834c55d0c42471c8d74ff79fee462a44fc0cf113d40567668da1057e3cda808c21705654026195834c9fef15748e38f849f4324844b5890911fe0a448c348db98ce236c63b4f9d997a1cfa5aac4ef16a92cbe5bd839b165d36fe07282ac997b33346ee8cbd02ee36fa7cdc11702c138762ae85d50bb217d43624ccd99ce33340be8e1c99cf05c40b98ce69f2b0ed42254adf867e41ac1918ade998314a46334be197c214a46608bd695e713d45794f91891e0fda391ceb51a5e3d1472487231e153e162ae91af0bb2085c6294f479a5a3cbc7a18ff71e113cee75983a11e8533f667e8cde9e0b3c1401c40dd9fca00e425a80dd16f93ae689e929d0c4d392e7b186731ecd390e26881991b8e381656585229b8f147428f844d03323f926e1c1950a3d2bce57984ef15f5) (ReplayFast.packedGroup 6 0x14240d34f2f875a0f6a78dc6070b313c16849830a9d730f6c01a81509cfb10548814e6d807a01ca70fc01f1c3d395e0f781a49b6f07c40b64caf9b6e05dc6574e39810e02146b240c985c6032236dc21105721b6a36ccd411a761b6469f4e1f806a0f6a4d4c037006a0cec87048ed91da07f44d44e15820e429a1b5c36b03d20722708c04902ad36fe08382089b6705b40b580cf003e01fa62cc489075e0ff25ffd17707ce297e0088017204528ae51581fd03f623a2515c92503f2268a514cbff0be10d5e02f806106ad289e02382809433110c29145e98bd214ac33a4a0785f6180a4f7c05904a11e9e3d389ef0726281a49fc375048a316247cc9ef1f7623e23d5c32b0c851e9e6d98a2d06e2195489c900f00aa19dc51583290f4e1eac49f8a270b62168c50c8a2914be099454b90eb06d136ce194836f1b7e36cc5144dbf86de0ca43d387ab0cae09941b4918f144e16cc50c8a5f0696090c8758a969b6716948c78a269b3305348074cfb8c7a147c29183b715953226245844a952b0ca454a4c878ac6166262fc4490a391c167cf82828dfb0164546469588c6474a21ac22905b10a5e033927d024a00e214ac5870b063d3a04fc2a9053a00aa005c5c105c611e422b800b057600240038433052a1b84382400b88ae0aec2e082e301fa11e4005809f0d2a419c37e8297030e10d2616c05d213930ae01f8119035e03cc0c68d9900e5305604782f701cd302e23a83a507c92fee20a911097c304640e9818c915f078c0b148a38b9e4762445c55d0ba9219624e854890430d54777473181ea01d206fc5632319006e06f91b701be22bc3988865004e006c27d81568e631d24457873117f51f560b9817d1c3d1cc61b98cfa81bf037c8d18be101bf1f5406f88af0e62228c8e1888b09e21d223eac0df00ce01943a492e31979037e013801b02ae037c45187310eff22bc5f091a281bf037c06d85390262009c00d87d521fa13247fa877f23562082601c22905092fee42083930ff51fb671c87ed1a21298623e820f14c12fe621585d297d3173c2264be189f21d225d8c0f303fe419403948a38a52228a5cac0b705b12df68c682a510b92dd6237915496cb0b8c8864a3982e228e25aec0ed20052d6608e8f6e96ab07748a14b2f80be4102579c1d722bd29862c390a90a0528e60ea8f9a936705dc8aa84051fd21c9400a800522b9252e042922690df21bc1d14871863208f4145486380ae40040a9483984824b923f9c04900fd1cfe3e292788d37015c1ec45a1864a496a27ec2f5243d13b62ad9266886337cc68781731c6d0d8607080e30c0d03762ea88930b41016e02d82450afa18fc3ff925310ca312202dc0dd00b6025e05982412651016e06e83cf01ba0f4c2838097004e019403380cd01b6055c104886310e2016c2778f9c832302340488522812f037427e83d30f8a0efc04b83610c7a15742ad857b03222e640cc8523239210ec29c81eb2279064627682b30c6e18fc31e80970a0e48b41fc81910d3614c491681150a0e11540d6873f1e963d8c7aa8e6d08f60e9428581df08611cfe3f9811d0e7d1fce0978531245a141c0d6836d1c2a098413982770fe6119c6c18a3910711fce298922d08d2189c38e81c50c1611ac6438ed91e5e391c6968eb3010e0b9c81e469ba3922ec499041918c6e18fc0168191024a047c34d836d06ce09dc13090a108d21c740e08cbd12651a6e8e48ebf264113b61bb84ed01a20c544d944ed86ee09ac923831d05050d863e280dd07a613f41df809706c213440cc852308860acc06e87c507a60efc04b84d10332148c21d844308c247245cc8115035a1a6c5228fe309d91a6e2be81151f2213b429c80e102ca182c5ae862689db141c1bb869b09da0e4c579469b9eb639b478d8da11e9611bc04281dd224a0b9c078806320650d862be822909fa298427e87c506c20acc3f9857d01ba0f4c1df8097022a141c0d6869b0afe14c452283771cda3c6c7b191250d821b4c7bc8eef04da09c45ac8f371a1e3d5402e80f516c91a6e3e287f301ba0f4c1df80970d3604a408e812706fe1cfe0b2836a8d3703741df83f909fa1f141b087f30afa0f4c04b8115005a141c22a81ad0e7e309434d863910330d9c137836c8d3704bc098857d0c86191428387c5056614c45ae8b59165e09f413783530c1a1a6c4a5929701c2082440c866319812cbe7368f1b1ec63d54285909e92972d741a985310a0e1834137827d0d36182c253929b0e3a321c40ccf3b1e8d1a6e13785310a0e11543068c2b0d36321c9858cc1150e20642d6907307222dd239fc7c5056618341bb8e6d1e3638dc17391250d821ad44a583551dde09b41358b591d720bec64443618fe615f43e280dd09fa45e47c28461087a1cfc156922d23a2037423087c507a60efc04b85070a622cbc09481270c860dfc1b08f651ec63d6c7a58403190d2cbe3e280dd077e0f4c04b91d10afa1184215802d0a0e2cbc067804b0e3a468c5fd923d17d12cbe29891c90a0e06b4073831d1c2a2cbc41c47f38afa08a427e87f314c3302c530906b16a91fce27e87c50fe603741e983bf012e047c096812b024a064401685070a621f141598b7d0afe29141bb8f1b1c6e3d8c725808705ce07843218c7b0bf616442fc8f4b1dde039c23d821301d2408a5bec5310f8a0acc0c2857d06fe)) (q (ReplayFast.packedGroup 6 0x5f43ea8e1b1c32142c384476980da1da40c08ccc8ed34a5439983930e79181600e802d02a20244045808d0c0a32846ed874b108a035c045802f03ee34e46eb80eb007a0dcc8b5857f0b0a09ac6e94605803a00b40a887670c0a1db4405925f0ed1181606a802d0f6e05bc30247b7811e0dcc1bd8de68e13102c435460586f6109e0478dc91baa36ec0bb87288717102c65042e581b203543be85328313194c33b91568017235455287ef07164b8c06c80d501220234652865506e619dc33785390a42202c3d2887d25c6221404887a501b2032c25c80d700161814045808f05ca109c2c082ef1a063c947898d8d1e4609c430780f103123b02213c09101160204047808d1e2e398c6c98f271e523cb417081dd01de018c23a84030c2a115c38442e5811a024429092e319da16ac17285e5084d1e961e28d2685cb4b8c3d283c505c9109e045808d09a6109c6b882bb1cd1134e41482911171109e1bd8817105e14a454542e58f661edc58987ae80170234048852101b2035c30280cb011602040478289084e12e443e8ef717160b9400584d319b2018c2c284751cbe36247878f0701de0aec0ef8abc99b3022c040808d1e0239cc6d58f831ef6018407782bb03be11dc55e400b811e2e2c0488ef7011602342c18581001639725c5cb8b0b06160476f4ca599fe202c3f74b8b9e4e161477048d5954a0e2c971808f011a33bc46f88d517160c643de8ca50afa18fc1c48837052233cc13a827f19b133ce06c80d7011e340c2c0860b1a0932961c587ef19de2a945c583190f7a235497188df011e0234136827b194a0a448d388369717035c065808b011e2e2a677c0d70196022c047867717172e2c18f4cd99dba161478c4aa58fde2a941c54ca59a06161467947ef8196035c65287ef063e19dc7aa4ca58716022c0478b8a91a3204c4688860994716149678d9c994335a46ec48d99946236465082b91949236615d82bd19dd1fbe1c58f550fde0e443f7927125c6036406b80d50122022c047808d105e19dc16a85390c0e20cc3cf8521246a2a2a3f7d271102e0e6c3f748d1871a20da442c08b011e498a269cee70b0a3d021c5c38b110a134c7aa487b8c76369a403c08b011a071c40387871aa620aa269c67701220234269863910f6148c66c487b89a6024431c808d0a4a49bc329808b10f611a42118d2690f7180443d44d389a6032c00e8fd489a7035c06a80d9004a032c0488031005a0074047802f011a19bc1ba827700fe455c889853924fa175c290833b0ada190c26983c310f522161c58d170cee195406c80d701aa0244047808d06e619bc89085390bae14849a2842710f721f4468887b0b462212468c09111a223647c588bc91a3168c46489cf116921f646888cf116e273c43e44278122022c23484271a4d4d1613291569a2f023c0468861234e33de1c888368717345c1c58cf7265b20b41c8885299ef0e2c45885a319ee33fe41b839110c133de33b885b19ab0e4441948b190560e44427438b8716202e1988a848717345c458838b0b0a202c1c988528717035c017826b01b2023c0468cf319aa33dc30593430c7e0e2c1bd87eb902e0e4c3f54cf781ae00bc135809119ee023c9968cff0b02175c46753438122023c2ec532d99e6170467f515781b2035c8ab4d179a2e4cb49a14d9181b236429a1c031004a0074046927d26832f9c422532d8ca60dcc6904d1781b2035c06a80cb1eaa195c68b51c18cae34827aac81307262182690c2650b3a18fc1b24d1784ca167431f904d06d93406047808d238133b63db88d9052220ca651cca319da0afc6804cd981b2035429d48b19162023466c808f1a06024468b80d901ae035433b91210a72148469085d71eaa170445c5321806e00d419d5319850a4c2e02382d89caf148c72b851ca60b0f0c92c52f98072068c93e52f38aba00d41528339231a44541c4848d0346112a971c08f01224452970c2a50e060b5c95ac103016d4a7e11e82d0a4cf16c424d4327864e04cc1a049019202244409e88e4a48f2ad42508a88a47b14647ee4257841e095a913c631067d28a651483e8a17342e4605521389e6240a8fbc0ad05b14786233916ea2db03c4605845722d9474e0f08f9aa397043416c51c9842e1bf28d4c1590a3945e6484822d12d1270e4e18139130145a655b813912b9457e08181cea2bb041407f8428819303f406451558ac617528a1cef306aa38ea89fc0a905b144f67ac836c9993148c664851ca21b0a841c450ff804243fa77cc04f017913f624984fc9c5b110c7164ee586ee0a0a6c3c1ef0709002e77c8f011dca002c6c35101807a30b2172c2e905ca0b747734f059e0a424287ec52925a943b602891caa13f17842e24a3194620e22728c5632351359e84f8e511acd42b608f81230a3d42a61b79138a14317cc8b0509f836a359a84ec2eb04b1424e2c282eb21592d3e5a7839b15d941ce2e782ae9c7f11f471f506981d601d2832c2f90569410624183fa8c5714a431586749e074be45df4ef7a0823bdc2c08f02a08316142c18f729bb337646a24dd19a9637440d88ddc9bb337640d88dcc9acf35d40d78d669ca306cc7284e2b9c56060c0bb8e36a06700cc0a85003823605827d0cbc502a13e7611182ac9f23122c28c86c49eab34742858d169e8f142424586c4976307540bb8bb09e87) (q (ReplayFast.packedGroup 6 0x1d2c3c9818707161da4920836f071a203a3a5c7630716109a3a0c4d30716002c045808d0efa1e640e387410ee216bc3c3874b0ea11dc6045808d0f32071c3ad874b0f251d8e269837d00161f8c2d787da8e9b022c04681c70f2633b46e447418016226c2d7889489a70e2c726838b06fa002c26987410e5f1d9c3be87d30e961cba3a0c38b09a61e640058d010e821e043a6875986de403a3a5c7990efa196c045808d0e951d56005838b1a021e643a6877d103e1cdc09b81f706de375a3a6c7990efa196c045808d0e9a207c3a587368e9b1e643be865b011602341c687f90e661d2e27987548e831dc46e48d01102e1d04971927510ae0a443d147419a02205c04787eb0fde1e8c728829110ad1ca642b884b107a1f3c40b44d38e821ca43a587d709a61fac68087a310ae212c41e884f249a205a269c38b0e821ca43a587d71a02024404687eb0ec6134c3d387b30f5e1cac409879e89a71d34269882a8e9b023c0468879103a1d0c3f4818703ee393a269c08b011a026426987790eb220bc0fb81871ac1134e045808f0e9a134c0fb8d728ef30264048808b249a10bc39b81f71af11d8e3c2876d0f0e1de43c7924d0ec520ae048808d116a20ac3a888c91027061c0fb842f1ca91f3e14887ce8fdf002c42785a510a51fae045808f24891f5e680808f1ca2002c99685a511611d2e394874106fa0e2c005802d003a023c0a887db0e8e169472887dc8e531d041be838b005a0074971872902a21d1a394d2e30e820e2c048808f1a0249d43a587d70e521db43bc878f0ec60a442178e8f03fa1dc23ebcd010716024404687d70f4e1ecc395879f085e061c0fc8e548faf34041c5809101161f5c3f480990fd61cdc417842f03f235e23f5c38b011602340c382911ac207e43ac47e9903a0a4444047d79a02023c04687cf103a1d0c0c381f91c9d1f3e048808b011e023404c8d8f1aca10bc0c3882e8e973404045808f0e9a1e1443c87af0132134c0fc8d728e8f1f643b387cf0fbe10bc3a5474186fa0e2c005865b011600b400e808d0e821cbc3b3815109f218b43a387db079e0f14283474786fa002c2d987cd07861f4c3a392548e830244045874108d11d56280862c8e83002c255894d092a1d543a091cd0ee91d5600584ab129a12541c5865b0b5a16cc3aa8787239a1d423aac08b005a007404683cf02a6141c31684ed0f1518b66558dd086fb0df419e838b001600b400e87d70efa1fa40d681510e9618b43aa83cf07861d442d987408c5b1fa409a800b06fa1f5c00e802d067a06b40a8838b0e9618b43be800b260a13e43aac00b011e1d343a1842f0eb24b8c3aa474b8122022c0468ddb0e9639540da8d6a8fd30e2c72687808faf0cf400e802d02ae0e2c045808d038e1d1c1a0832506464b9c40f880b0ff11d563a88e510b4a1d523a5c091011602346ed8dce86fb002c1be92530c5a1e0409a874a86fb002c3eb837d0e951f5e00588ad0b6a16bc45283c912151f5600587e30b5e16d43ed83c50f991f2600588bd0b5e22d23dec4f923450b9600e802f05c91da6005884f0b5e216a3afc00b105616bc419437d89e62232005c00b06fa23143b4875e8f331df4012808b006200b400e802f0f6d1d7e3af877d114213c406a80250196022c018802d003a00bc430820903fa1e643dbc153232e055a3ccc08b011a071c6ee81370f311da63be8500884f00940458031003a00bc8cb437d80160354065837d24a21e621bec50900161d7c06c80d50196022c016801d011a06b40fc82030a6e14a46be8e590366061c6ef88371a020542172c31904a1062606c80d501220234872400b8016036401883fd0016036401883f524e20624172808b01aa00b4065820909f60094018801d005e465c0a98375201e4d02172c653154506269388653031213ec337837326810626938884501aa032c104801d005a055c045808d038e1d1c0c48825064a1d9c0fd8dc906fa37120c4c0d501960824045808d003a00b40ab81c70e8e0d043eb400b85ca002c0c4842710c11cf61b78329231d109e172800b0312340467b418986520dbc06c80d701aa032c32a904d06cd002e1728d010fd60b940c4800b00da1cf421388608e7b0624172800b00da109c1c68812884f035c017826b01960dd41438289047a19dc18f418985ca3404213818904ca4d02213c00b00da0b942138d0111a1109e680883706de0ca413291d715be0a2414387bd0ac60bfc1148dc111bd0b9600582e51a2e109a384c22905a5181689085d6884f002c17287e910261d7c21392610f31109e00582e50fd2204c191924f24b90b9617286050e12494c06a80cb04020074016815101aa05bc04684270e7a05cc0be8e128e7b0e4c39944278122022c040808d084e34dc6e78dcd1b8a03ac01e82e703ae102c23a8c2c8e130354016860502de0b9403692530e7a1f2406a80cb005a0074046815104021dc409a8caf1b89181617280d901ae0354048808f011a19541b986771016348489085390a42181466a8709072220b2384c5ab0122022c040808f011a17947318e731ae239dc173839708ea03ac8804605811a216c429884b0bca14a474042e5a4a60b921c5c0d501960822172c0d50196080400e802d02a2036406b80d5019618143a3904d0efa022c046876909f60b94384872907161d02384c09102e6) (ReplayFast.packedGroup 6 0x7a469c83a11abe43344568d3f056e354410e9072873f350c13b8d4f1172353446f86b1073e34e40f391fb1975237e34487af106d22b617188ac8f5f353c37680e301ea01e4209840b0f5d2356038807701ee102c6a485351a8923460f481e71a6a40e469b48c588e230b245cc1f103d634d41cf8d389163352c905818303d234e236cc8b10db2353a458c47f119e35340f8920a8db31b6469e88b1117234d2458c2ed03a207a469c80f3118a1d2a36cc05d03a21b641778d3503da07a469b8d39010a03cc38b8d430dc622c2467c47d08e611e46a28d491a8e232620d8fe2918b0ffc20584111a8a440c6a44837911a327236cc88d193a20dc0428d3703ce34e40bb86d8906f327441b88b982ee34e40f588b58ce6353241bcc9d05de1b6469c81e703d634dc6a6847f116a010469d826d106e03d46a048b583d6353423f82ef00be074481d80f50ddb22dc6a046d99a9e0e7e45b88b91aa2327407981d101c603846a082e1074222f41a9904b0dda1bac1cf90cd061e0de415b860d112618243038d3f0b2616f41bd8d450db234dc45a81ef1a9922f664e83a105c203cc3c98d3b00823c1415b82b91a7e08747d88f9f055e35142bf85cf22d6351a45ccc9d01e622dc6a086111ff21b9c3c9868d212234ea45bc2731a8522d607981d1081611ec35282e104da3502458c2731a820e84456c611061d20de04281d1106e42323d7c86b1a8914b6176848f090612246a68d491a8e104407b852d0f5d229e2c988a189220ff241bc041106d226e08690c4912b09d43ef8d40911b09dc6a146f99fae352c0268d4f020e01fc7e084191a921be46a246ef85ee34fc04382f31a820bec6a8805f05b6039407080fd08e6184c35586a30dde1afc2f885c10ce6351c6a6853b0a12146469b91fb110b0dec0c7425b83c2017c1aa888520b24184369801304b52216006800f114d220612d86b7252521f63098b8090f3049c635486ba2e2352a430d02900e9216e29c8d4c90af351c62c8d4490a705dc3f5484f8816353a425c3ff01d23524904810b083634e464e8d4b030601e241ec5cf220920de6a1826f1a7520be2de82b4905b1edc69d482b80ca0424073482986f206b40d2481f810e0b9c82c47a7a41211bc2388d450f4e353240ed0e123f1204e6a1835d1a69203e2018d4e8ff316146a747ef808245aa3f5c16f1a691f8e00982528fbb03dc03a46f98016041c03287e3074a351c3f786f9091a1f742c28d3d05f6039c0f587ea8fbb1f7423783e88fc71f8c3f7cd510e1a1fa23f1c7dd08de0f9437cc00b020e019437c90270fc6124c3f5c53d1a991fa66a0827f1a851f8e29e8d4d03d6039c16d82f905f634fc69e82130b0a09523efc70d1a9d1f762028401193a3f5c6a5430d85720c323edc35d1a851c061d28fb30e0241548f6840b0fb33f0464e47d79fc635123eac0610d56408c3838017086d1f4e04392ca8f9f161c23e90550da60f9c00b85028f9b03f417684051c7d1f2623092148f87002c6a7474b8b061ec43a547b784fa350a3d9c1e503ba353428c8d368f63000c00791408f5f022423686a08f4f07ac24785388f4707847ac8d348f3f34d4905902c8e1b1e7c5b2858108060b8c30980fd08de018c3d383e70df24154366870d0b6e41f48c087a28f4f0b8c07e8581080611bc031801107d241543d1c39720b11e7e2c0840308de1b9c82a83e88f37350417180fd080a38fc69e878f8f1e1e4e1378d428f1f353c2c08d3b008242623c5c5031a891e1e1678c308f0b02a40e747818696403c02a81528ef30c6494f47759ace372a3b8d2f517a11db63b68aeb07362d323b6c39307222b623b4cb4f07260e4456d476793d227ac1cd89fe8c07180c14547639d3a337c0bd8e168ebf05ec0c081831b711d6e07990628eab1d5415e82b91ab11d566aa82bb1c491d465da89ad027a2a0a3a6c74d0ea225cc09c896c8ea304d409b89de8e9b23ec471813d11e91d2e17686a085cb0b9416b469f8d3e128a3a3c1a11ad91d0e2f98c868e8300541f2450f8a1e2432397c2290e051cae08587f28e530e4c56745a98212134e026807e884f471c1eb437d846a462a0c3c021006e0f72018c14d24b9009613282888017002c045808d07160df4269874125c600940c380310fb21f8c3ef87990b52071c3ee87670ab637244cd82910f3500c6012874109a60e2c00580310f321cac45e85a925ca22da018c74124ea061c1bc92e309a60e2c018800a830f00941c581871a0220a4213876d0eaa205a0c3c02506fa0e2c00587d90f861e6495b872e804b0e2c016801d0a1200943948e4d02a10096012874109a6002c68088330b5213b441640258a1200940c387298716022c04681c70e824b8c269837d0faa1d1a0c3c38b004a0de43a092e309a6002c93a80318e9a16a4276808b011a071c3c588cf24ae1ec2012c4d306fa0e2c012808b0062007401781870e521f8c8cb87928e53061c3a0837d0716002c012808b006200b400e802f0b6a1ca43db472b848a1d02394c72907921f32394c14d07921dd20c3c13106f21d04016801d035a061c0a8815324ea0f3c0dd87290e8602643954729879e142497187690e5249d43d1474189a6002c3b18d010ebe1d043e488a50b5e1d6c3a58793030e1d44098885b0ed307dc0db475189a61d043e487631a021d7c00588a50b5e)))) (q (q (ReplayFast.packedGroup 6 0xd409381290fde1aac383830f0d8604540198d4d109e351c285904906f634fc37985bd086e0e94374484f9a6e20bc425c51f08a520be03085bd0b9e2e7469f47ef8daa353423d86e99142351236ac0c30a710c3e2cf87db024a34dc0ee81df1a7a01840428129024e22c4353830f08de11b46a28d470b123162187c035024e04a42cf868f024a34dc0ee80851162077c69e80610fb61a9c0168027018611ac073882f1a9a1ba436a80331a92482485f8d391a820e84187860d0fde351423a8d470c1215fc7bc8d3f0b9e1bca417c47108f635143f7c58910964a723edc027005a030c07487af01ce121c6a4459f804e00b40618d510b3e03a43d780e71a92121445a46df8b7a1bcc69f459f9aa21b7c2cf88b48e03160c6a7459f8e0200d488d8d451b6e077c69e8587024a34dc04288b103ba167a380c47d08f2215a36fc0c30dbe195c0b646df8afe35440928d3703ba077c69e80610252049c45880330c86158c3798d3f04260dec36f82990b82351c3e98035004e00b4061846b08e611f42268d491a8a129488446df810a22c408a86df20a21b0c351818f08fa11e42848d451ff6351a379c3850569077e3ed81de8d0316046a741df8252049c019826b03be35142cac58d0b2a190a0efc129024e00cc13588d11aa215fc0928d3711620f8c427888d193a1bcc34081df1a9a122c2428d471a921fbc3cd46f388fa045401987af1a9212042428d471a9a353c1d2850b08160f9c38086f31a7e1afc37f9049086e0de4417468191a2223464e8d5108fa15fc0428680909f04a4093803304d623446a88027005a030c073884f193a22540858d48909f00b401380c301ce03a40948127006609ac4688d5108fa15fc0928d37010a22c447d8681909e1a0247dc02d004e030c07381df03a6353469c9209243e1e6a46fcd492412042c69c8c9d02ee102c03c48b1916222dc1708d408fdf3514135826d0afe2b1c69d8c9d0fde353a453c035114d058e0b18feb181523462c58c1e8a7714ec6a6488183c6077c69a8d37024a21ae06181688a5b160c29640298066030c3f5857f0052097c69e402983c21ebc106802f0052030c176886b010e022469f8d4705e2085c2448d3b1056039c64e810d1a7209540bb90370d124242435c2ed08e61ebc10690228fb30bb42c388808e4311cc23e84791a9235146a380911a3d1b8e2bf85930e42351236cc47305de41621adc2f520dd031e079818300e5030e0638c9d01860ffc1ad86d91a89031e06180c71a920d6c6a280e3081e21aa061c0c71a921ebc06184711a9a1f643718c9c8fb3031c6a480c308da351c1ad8d450fb2352c20f8fe28fb3031c6a480c308e235340f585431a711b6607180cf11bd030e0638d490f5e1f644688d3901861b6469a48df87ea0d76011807e81870d7469e80c71a921ebc06181d105d6430a12dc1791a95030e0638d490f5e0d7469e8085018634dc0f6825b1a6923460638d490f5e1f641ae8d3d03a21be40f38c9d1a6e021417586a08f5f03dc07d87ae8fb315fc1ad8d45018e35243ec8c9d0df234e4468841f11ab150c6a548d186b6351407183fa8fb315fc1ad8d4501c623443ec83fa91a30d74458c2eb1a791f663ec8d4b1162353c47d800311bd1f661ad84171a890d6e0638d4906b634d40f48d390db307c42a08d4c86b7031c6a4835b1a7211bc07d835d1a7a0bac3fc825a86b7031c6a4846f06ba34f437c81e7193a34dc07b9094818f1f646a7835d1a7a0d6c0798d3903d2079c69a8d3706aa031c46890770d723fa400390270d1e23542bf909c818f0d7469e80c706b603cc69c81e91a6a25b46a280f51a82038c06786d91162354420d894c92db0d542c2840b2126005c829435b818e0d7469e81d106b635142c2840b05d62ffa485d02b00f10d6e1ae8d3d018e07444718d470112242c4b686d9116235444b98d3518f600d41ad8d4292e70bac1aa90430afe43ba4b6c8e31a8e022406380e311f621aa4a6c623097523ee1ae8d3d0dc6353420988fa9217238c6a3808906ba34f43718d4d018e0ffc20d88b111f701e434690b691c710547f148df91620d7469e806103a240ec0428d3703da1e7a3a5c2ed0e95232611182b4873f158c2e78598818f03043718d4d08ee351c46f80c71aa203043718d4d08f635141cf868908ee351c03c88c911611b8e1ae8d3d03a21b8a063c0c1018e0d7469e81d108fe233c6a681f10f3d0e7e81b86bd018e0d7469e839f0afe3de412a82591a7e083400988e311eb0d5469a48e383a2038c07081ed03e234dc6a684771a8e0ebc2e782b508a60de4894439f81820d7469e81d1073e3534371c1f103d634d46bd8d38873f11dc62c8d4686bb07441cf835d1a721be40f481e703d632749058d371a9a1b640428d511a8609cc1378d4f1a8234ec07a82e100821b8c462c41111890d761ae88368dc735243718d45081611ec61646e38b26106c820435d873e05dc69a8d4306ba09bc69d804103da34dc04282731a820b840f88d4d0db2354407981d101c6033c2a08d490dc6357c7fc8d3f0c1a3e7c7d884bb0afe35141ff847b0d011b8e02e81d10dce1b8c346922500ea351c46fc3ff08c2227a1cfc6ed073e22e607c80f50f5f34e437c8c9c873f237c0e880e11a8609dc1378c9d1a9e34ec02e87af11721a446a686eb05c248946a3839f1a6a) (ReplayFast.packedGroup 6 0x173c22941df83be350229dc4930a71077e0ef88b904aa34f40308d35212a001c6a280611a6a009c01680c308d611bc0738d490216482464e871f1a71077e45c86a91aa2095469e80611a6a076c0038d451162045406180e505f234fc1aa837b03be182c0c7847b0a1214ea354c2551a7a018469a86a91a8222e41aa86c28d531aa40038d4504aa34f40308d3505e234fc10983550fb11aa60038d4504aa34f42c380611a6a1aa4368c3550d451aa60038d4508fa095469e858700c234d40ed808500be22c435486ab204e1bec281801707d51b0e0038d4508fa018469a81db1162021412a8d3d0b0e410a351c0071a8a018469a8115004e00b406180e90f5e039c6a48485090235348458d4684ab001c6a280611a6a0454013802d0066030c12a86a301d21ebc45c8d491a820bcc858835b217e09ac2408d511a9a0d4c6a38d4f0b02422a351c18504aa1a8c0308d3503b602140038d4511621b0c6a88d4304ee353c64e8581212d1b0e04280611a6a076c458805f030a095435186a71fd2045401980c305f609ac1a98335115e04bc6a684d120d91a8e0038d4500c2009c0168033018611ac23e847b1aa2353417d826b01ce0cd409784d11fe5095612a8d4e8c17018469a808503b60454458805f0d461afc892837b035a2bcc1028d3884ab06140038d4500c234d4013802d0186095417d87db0c1611ac23780e71a92482446f8111021634e43448d41193a1ac4860817706a622f2305c061000e061412a82fb0fb615fc0308d3503b602140038d451162350c13b90971939095643489bb0b2e18f4097400780c234d402f88b1000e095430586c31a7a164c6a88d4f0da234dc04281db0dae1aa437588b71a820e4c45646d784aa1b0c69e8263004e00b406180e90f5e039c2418d488da304ac09685948d87001c03088f48c17182c64e800700c234d41aa86b9911a34f2305c00706a6018469a80330c16482c4678d511e7e1ae2305c6c3018211ac01a860a8d87045406280611a6a1a24358816087fb018469a802d01861b0a12ac03504aa0ff2361c11121621ae61aa8d3c861f242c0b0425b91623e7c69f808718590956003835300c234d44588115006a00cc072846b091e1224241849104d635346a38d491aa234f40f180890f5e1bd41fc8d3507fe096c3508c9c800f001c2478d4d00c234d423581e3090635243d78115116212246a3808920c1001e01a83f500c20ffc3618fe90d1e1b4464e80071a7a09546a0830f082e482a187c8b900f10956061825505e61c8418740078da232743618fe90d1e1ae481383ff1162094c0038d4101820952368c6f9083a107c69c88d51a91001e1ff88b1000e01d2129c731000f001c12946c380c234d436181e30daa3532361c0611a6a04540af825b193a45c4905459f8f62410a12dc6f9083e096c69c425580c234d402f88b1022a00d42cf82f505e60bc46a88d3d1a7e0784043825520b21ebc6a483f50836353c2c18d31204e107435c8c9d2416454a35bc6b71a61167e0308d3511620454013802d0186039c68f882b01d204346a48c9d1a7205dc0ea815f165e3fa4001868f00e611fe2088d4e886f22dc69e430f914e354212ac6d321ea34c20efc6c10da6084c1aa825280c300d421b8d510b3e1ba40ef84371aa20bec69e82f91a7e084c45880610ff20952030c1df086e354417d8d3d00c2049469b82f91a7e0dec10982f51a8222e418780e5010a22c408a80350da21b4c82886bf20b20a640c784750b7a11fa2cfc1df086e354417d8d3d05f234fc10982f51a8222e407281251a6e04a409388b10afe16246a2882f0dae095221bc1df086e350417882f31a7e34f42cf86d10d8615fc7bc46c38b3e1b440ef84371a820bcc69e82f11a7e084c3c581df01ca00d41fe459f824a34dc0ef84371a820bc469f837b05e634f4109830f01ca22c408a803520a21afc14c818f0b7a170423fc50908a6351a21bc47f1a8a10dc69e81df01ca00d413183fc88ff10dc69e847f193a01740928d3703be0bdc69f88b9061e034404288b1022a030c23e86a920621bac0d6859f0742080469c459f917222b46a7447f824a34dc0ef84371a7a0bdc69f837b0df234e41d088b90db609c469d443791720c3c0928d37010a167c6a6847f086e327438088b9259a20b2350c74b1a9d182e03c83ff07e9167e2cf847308fa35245fd8d448b3f018445c830f024a34dc04288b10d521bac21b8c9d0df234e47fc86111a9d10de18781251a6e021445881df01ca00d406184371a8a161c89a9042886f0ff41fa857f07fe1a82187c12503ba34da0efc1df1a7a01840928d37010a049c4588115006607742cf87db061e1b0c305846b0922124c24686ab1a8a35346a387070a1641241d2837b0dbe10da305c30f0d86167c3ed81251a6e07740ef8d3d010a04a409388b10066030c305857f0b1235144178d3f0de61fbc2de85cf1a9a351c23d850b0fa920be0ee88b1022a00d4109837b0fa63de40c784750da214246a3905108a616f414c47ef907a1bca305c30f0d86167c3ed81251a6e07740ef8d3d024e045401a80330fde213c3058d47105e1bcc7f08d3f0a122212305c0350b3e213c4508d450fb6049469b8085116207740ef8d3d00c21fbc3558707074a182c06185bd229610da427c59f0fb6049469b8085116207740ef8d3d00c2)) (q (ReplayFast.packedGroup 6 0xbc469d82150fbe35146a7830b1a9a140c2bf826902de34d40f086ee8617083c64e800703ca231401d86b885e3021c02e80410572084403a86890d22419c37591ef20ea0bc4185838f0bc61c5a186c16305ee34fc17d8d51005222e46a786110f2634ec82e85bd0b821f246a34257842a083c64e816305ee34fc17d8d5101ae01a40038d470b82016401c83a7075a35142ed840b0b02098c602416380d2030c0b18d49208e351c18682571a890c360b18d4900d2030c241830c84af058c6a480690186095c6a68485061b1f0c073425782c635240348d4f0052083c64e80c30016039c2438d510b020b8c44090a482c701a401482ff041e32740618d4f0016104407382570da235143868d510daa124c246826b1a9a351c1a981e51026058c60580050df61a4c0ef4257841e32746a780291172001c061830d1a8a164c24784891aa235346a3826504be05bc12b86c2861b00a4061870d1aa2124c6a68541041234e2178c2dd0619095e0f18d34805300a46a041df880a1f72014cd4f086e00a400580c30b0616146a88d4505ea2832014c02900ce01a469a8d3d03be095c1aa880884af00a41078c9d00d6351420580691a7a0bc41a982571a7609e46a1425784ae010443041df9a8600a4035806910f609e41a7801a8053077c6a8820f193a030c1fb80291a7a166c176852d216634fc1fe80871ef21b4c81b868907e601e41ad8d35241607841aa88cf0b3d0fce1078c9d0826352c6f588cf216e3532014c3f703be3544005820f193a030c85880291a8a09b469d82f10dad00a6179800b000e030c68f848f07e60fc46a48d4d0dd200ec7f2826700511ba61078c9d05e6002c0618d1f1a92104430787dd0d221b342dd865b0a7a14146a543f787ee10da36bc20f193a102c020846b22cd0fde0ef8d51041e327406182ed0a5a42cc69f83fd1ef240dc34483f71a8a11f436f43f7a192083c64e807906b6482c1d3841707ed14b6176820f193a11ac36b86df0a5a351236fc40b0cf51b5e10783fc83bf002c1078c9d0186077c17a8d4901ce1ebc2358491091a124c6a28d471a9a428c044905522d6010469d826d216e34f235cc3a70071083e10787e88d470d4c1aa87ea841f083c7e08d48841f1ae400380c30d461be469c80c30a8235341078089010a351c4638d36841f1be469c81d50f6e1be469c85431a9615046a688b91a9e34ec10786d71bd6351236bc46f0b0a4aaa36acd51091a351c2498d4d101e0e9404480630f5e11ac10e8d3f05ba079482c905507c91b466a08615117212442448d511a8e1b4410a821d1a76481469f46d18912351c2478d4d0922354445c800703ca20dc361c41101120b8c2358c2d00760e9c7f24503891e43e200bd0370de2140c00b91ec84b30b7c45c800701861a34369807904a6096490546a99a6a07843cf46a382d234d2340c42109690ff61788c9c86b7001c43542f181e634e43d78d490186417a12dc40b23d907660ec922484b30d4c0b741df82220d6a030ce0f1a79009e23586d4800f001c6a281df1a6e009c23d84751a9a3dd46a340278d4634f412d8d4d000e351406180270f5e22e43408d491a8203941fe82f505e214cc6a88d3f0b0e34c474486d0804f001c6a280611a6a1a8c69e825b1a9a077c69b8027005a09640ea8d390df21b0c64e8d510d52265c6a487cd1a824a6c90f46a981a203947ee819922b509660038d4500c234d43518d3d06aa096436b8d510d521fe445886a3208634f236bc2590d4634f40038d451162161c821825b1a9a077c69b8027005a030c0448d47091614647f980e684b3096c6a681df1a6e030c0728259011222cc6a342598d4634f40308d3500be22c482c86d304b2354417c90211a7d09660038d451162161c12c46a384b6353435182f71a7e0bec6a8808711620bcc6a088b900c234d402f81e10d561c1c36880e5018614ca368c1df1a6e001c6a285090a323ecc6a346a384b635340ef8d37025a04ac0308d351162045401986810d46354446886a904d60d4c0f090608d471a8c3688c9d000e1e3c6a246d1800e22546a246c38926432a35bc48b24791a8e12d8d4d0d02077c69b80071a8a018469a805f1162009c01680c31a92265c2428d3901ce075429985191a8e022438b868911be353a340c027005a030c07487af01ce12146a4425b8d6e34f40038d45004e00b4061825b0d8603a43d788b91a9235041ad82f31aa21a0435146c3822a018469a825b115e1ad435b8d3d03c6017c4589061103e34fc17b86a90ce6354212dc6b71a7a018469a81e3000e35144588353116e35046a188b904ee09bc3618c9d1a76010403a869304b630b437d857f25b51b0e13b8d4f0816327235bc6d71a82001c6a286df1aa2161c35b80611a6a1b4436146b780c234d408a82f11a7e0d5435b88ae8dbf1b5c6a080611a6a078c458811505ea1f6c85586a983be34dc01a8033010e022469f86a91a8d1b6e2e7906484ab161c12a46d791721b0e0308d3503c6001c6a288b10ff20952354c48d0b9e0ad40d1845284ab45dc52f83ea83bf077c3548d5104aa34f40308d3503b602140038d4511620454013802d01860bd43ed86c301ce20ac0868111193a34e46a4817708de0d5459746c38d5235440308d3503b602140038d4500be22c4235848d090e1aac6a38d490df60e9440783e48c17) (q (ReplayFast.packedGroup 6 0x362a375c3b307e91ba6010803302a51b9e0688fce8dc700cc01b933b175a0f72370c48108951b7e02a805103991b5e80e83828dab047c0d346d1823e079c0d346c38202013c05b46b986e2403a354c4d1099e3ef2351cc450c851a865f38ae68b5b176416b848d23fd009e0138cbf0d4216cc2d68c8c8d4332fc64a856f197e24e2348c037055a0acc17c87d08cf715ac0dd45e3854a0b5a1dbc3b708a1176e6218c7c8493052412445c1899629122ddd0a11ca23f1c957459f8caa19ba296c5f301bd143e2fb911c8a0731141a7437b9e3e0dec737447f847a42a2124c249001911de01a802302a110de21b8137027225fa21bc9c1026a2aa21fbc4f907ed10c62408463089d106e2778c3a87fb0244245921c87ef13c462043f39c6a37c40b98d0c86bf0d7c4ae439f8662483a1c7c431071e36f40c08cc6871f05ec0ba8cb486bf13bc4a3435b8c7219041b343599eb2141432a8366861b020c16e82bb203d0c2e8d78f2f0ba500a6034802885fb04447e842f19c561d8a16fc32f028646f2134c33104250966155927884af3c2c1aa8e4884ab1084274425397220b62109d1ab1d9228d2107c01f02864d1a0f2c2a50bb1077e01c856b055606ee22185d882c709240a7834e81930ef401c40c38c7e18dc1b2406f88e2079438b406b80ca109454940618a1e0e4c1cd891c80830bd4898402797fa40fc6008c0e8023014c546400f8c02182424685d8800722c401380030f4e000c107800f004e044c0088d4705e2238c6a2401188ee09a2007c003018a0d6c69a802701d2083c64e8111021a352469c800f02ee0182007c2f11a8a11c42398d4d1aa2164c281400d86560d3a003c0850375000e1ad8d35004e03a41078c9d03c2000c6a0810d1a7205dc03086ed0007009c074820f193a01741ad8d3503c2000c82c86d30d6a1c5c363868901a6001c69e83551c1e410c12980c90afe01bc0ef90f91a89001e007835b1a6a07841078c9d001a00ec0208d3b042a009c06880cd0196083c64e800704d615fc01c8a8d074e351c6a290a51a9d0036007835b1a6a07841078c9d00ba009c07480030e2e1a2400380c32076214c69c82132411000e01380cd000e021c0448d3f1a8e000c8e48d3a80070bfc1078229050a009c007806b1a724824087820f193a021c69f801100060bfc1ad8d3501d23e7c2bf800d02f6353c30a841100ea1a2434886f10d9a1b8c2dd86271f522032006c20f193a0044006835b1a6a078401380e92122058c34486910de21bac3718d5107262d92035c20f193a00341ad8d35004e03a40bb90910d121ac4392400f86b634d40f0802701d203341078c9d000e0d4c0078d3d00d6021c044800d1a7e351c10e86fd1a7609549048d3902ee058a12ac0891a8e009c0428d37001a000c1a9835b1a6a083c24a88b70226084c34486b1115e1adc6a64213841e327401380e908fe01d20b1c15f20564242035c35306b634d40f0802701d2083c64e805d0e2e416436386b500d603261ad8d3503c2009c074820f193a017400380c31a9248240888d391a8243041d08af31a6e20a43ad406b86b634d40f0820f193a009c07480cd0196001c6a1835906be00a469d804108fe30b2014c2151039003e1ad8d3503c2009c074820f193a383c1a9835b1a6a078401380e901a6083c64e920b02ee34e4904810d1a8245c46a2840504ae000c007913b0e61009e18580c91a7e023c01382551a8a01ac01481631a7a0b7c1078c9d1172017406183a7042641640448d470912039c17c8d5104b215fc3d8829987fe3f8a12cc1631a7a1c04454421384aa351412c83f504b209546a284891a8e02241fc857f071d032617e8d49004e09546a2802902c634f416f820f193a22e402e808704261f4c91790590afe1b841d3825923a24a746a38d510b8203241c8829884b3083c64e802902c634f412a8d4507fe105c12c42fd804e09546a2806b0052058c69e82df1172030c24182fd1a9e002c07382f91a7e0c2c8a387d2861707743d18d3685fb09546a2830d05fa351c044838f04aa3514185857f20810e3e013802902c634f416f88b9000e030c3519042861b120c06181e510b50c2e6a882551a8a009c01481631a7a083c64e88b907fe106c12c86a11a9e1b9c1cb88ac85fb09546a28c5902c6030c12a8d4500d6411c01482ff1aa20bf40138d3d05be083c64e88b9000e0c2c1ff92a30d5205bc35086570f660e7c7fd430b84aa1f5a013c02902c634f416f88b9041e32741ad86a908d609546a2806b0186233c6a880271a9a11c423b8d491a8e106c82391d10bf612ea12ac00701860c2c062816904a90c2e1078c9d005222e40b18d3d05be1fe436f8d4e84ab00a40b18d3d05be083c64e88b904aa15fc6a786df05e311ec134c0271a99095601481631a7a0b7c45c82691aa211f412a426984d2352401481631a7a0b7c1078c9d1172353c2438585081642946a382f11a7e3de481b868900f2482c21082f788c212d2178c61f1ab509a601481631a7a0b7c1078c9d1172101423787f90cf5095e02e90ae82c700a417f820f193a058c17d8d51061a352412b879b1a89095e134816305f63544014830d1a920bdc69f82db1172083c64e8d4f08220bc41318d3b23a2095a134c16305f63544014830d1a920bdc69f808705b6035c03488b9041e327400380c307fe) (ReplayFast.packedGroup 6 0x99e1338ade999b01648794cc790ea468a1b4c11d06d132fe60f8642943f14a46f28a1e9967090c657c385201232b608f8152995711242e94ca5829a00c42ff4b458166072a471d01717da16bc5f945ff91c613a22fec5fd0bfe039a394c72915c21ca41cd8b44994317f494c848922c1327e11182b2993b3ab450e4c9b97a213a22e3d0ad0b8d32660978c9787a200e264ac311062e039a4f1d1c309d2133434e48fb8a1623ea34ec69d039908de42689e2819302cc0e6819724ba092400682370191323e0a69008991b26a41ed4c87909a4662641c25f255131f61438c6b050516a614385a9050531ae084807e86d73d641b54c5fa3d20daa3e6c2f50f99170631e85c08fd71ba41a7401b80361faa4a6c01b12992bce00d8af294bf006c52f4a3d803628f2459c01b1165238e00d88e29173006c45c48bd803622f23edc01b0fb50e0600d838093cb006c4f2472580361c9212cc01b04b11c3600d870c8a07006c28146a980361aa21fec01b07f91b8e00d86e290e7006c43946a380361a8a287c01b0a1d312600d90468023006c008481d8036207237ec01b0df9032600d80c8988f006c64f4c4580364be2621c01b233530b600d92be89fb006c27e473f80361cfa615c01b18912a3600d8a8c849f006c1274a9380362a4a612c01b1889303600d8c0c983f006c61244a58036129254bc01b152d305600d919e981f006c93e4bad80362eb24cfc01b133d301600d92c49803006c6594bff803649e25fec01b21652fa600d904497c3006c8b949978036265a073c01b01cd00e600d803897a3006c7d34b9d9eb20d9a06ec56301b92e4605982d69717467433041df87a2077a5c4c0a708d12e0600d819b13c6112493e4b77803628f462f803883bf006c1ed8a190346077a5bac01b21a10b1600d82c490f33f8c8b0485d8036485a34ed243039d0a4e02282bd0422026c34e82929083006c0a48c4690430a9442e81e4887b006c05982d7239e0c4c18d91dd039a2bcc2538bf7087a122c21d8821191e00340ac482180660a8492147fb90f205a23a4c14d0e92464a3bfcfe916e91d2632084e88ddf23646c1817b0ddd036e114918a80cb1424225401b80ca006c1ba877e819b08f48c940bf848a462a034c0bf00e5019e4108e3680cb4ae442080db019a01a403380650ff61d2410481fd0f1e0d5470b4b65a5a618f48d6461980ae18625aac2a5070d2d462648fac969f174c2ec82f91f391fae5e284e50fd52d362b082150af92c4e95882d095e7023481a4adb95b6367c07e8d9495b703bc0788f3495b33adc2a18f92959f02640014ac7883227e255ec2b91afd2aae75086151d212aa604180891ad52a2e2e98a8a83633a546cd81b11ccd0fde1cd8b5086bf0fdc1af4aa580c611f482b4a8ba5620b5252fc643147b134426780388faf1f5c74848b38c7a22ca506c46f08e611b47b945879d763aac2c38e8a93d71574462879e93d30794246918c93c30bfc39749df97120e445ec49c39f5631e24e0c505109926ce06980cf0a7126862b582a30ba90c3e0bd830e93070a9416a4973891a2fa24b6c1a309a204ba4a6c08f1bfd251e06780e3097524e60ac9198923b2474757853d1f1d247629f8f8e921701341ef42959eda0a547794907800637a415d8dec8323064431e934291e310dc478813d120d13ce586891309e62c9243ec47310f9242608884ba91f7221485a8c0a91eb0a9444548e38c82132c2668a972325237e92c895d09ee2fd246ac63b0c7e1662467d13708d11c2604987088d9f03c436748c9891a112a463c179195923162ff9160917b1d9493c48b7916e260a013c0271ec922e6118823f0071062e0d9818a916f0e441cd89848d9f115c23686ce80eb0ffc03a48b5916a270c09b8135155522d64a888f3027a2422459c12f10e522c64588e930c223ac2458c6150c1e3a5a173c2eb05ce3b72457c92d03f623c2456d28713b5229e7cf826b05f6222a451c63b0c82232244ac63f0c76190411192b120ca166238fc12b0351074e0e9871e911b07ac104482d806620b20c5c1dd0315221623a92c88f6304443d8404182220102440c1e920bd21ae0758e6c90d300f4834469589021a52430c48d1145216e0d78be090af01a460a46c3838a1b0a368c1bf0da1214e0418e38835707b40d5484f820a4782153c337054d20f60318b54906f0cd4641482f8ca61662416c01f1c8520a607a916a9027007c875480f82ea339a404c33313c11fe67f1910308d1180e3018288820304048b747ef882a441a393c1010e4d1fae02a900a8fd3076c80147e3806a05aa369c6b50da61f8c8a947df80a60ea423283da8fbb14647f047db8296051443947d98bca185a1c0c38116ee467a3ebc6131d451f5687c84288fa7099c11347cd85f60a223e1cf9f07051ede09e81b68f671ecc64c85eb19351ece2f085e5192d1ec6243894c858f026416347af83364d1a3d3c5630ace0ad219dc12706751e8e1e2805a8f3f17642e9879b85f218223aac4e70df11bbe37787551aad1e4e15582268f1f3a14713817719e90dc61b891388f1728fc33b8a3c8ec7489c2ba475b837618f450c474b88564662392d0d10bb11c8623789b28e3f05f4615470d866a0ccc93c4707826a04e44d04701834a06a40f7851c8df3015c99283dc8ddf024c3aa8e23057e38ba376c0930576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58e10281f2819b225c06683c31ad5033600c83191ad6107431381630ffe23dc11e8779100622540668d2291ef006444b841d0632189c0b187ff1ad633bc32d800b11ee08fc1188bd106ee191c4b8898b11a20a241dc806a93174c848ca8a9292e3002c6488d2312f20814067828902da162c2c88bc50fd7333c03041638032225c6b5816312821fac005823113151fae44b8d6b0032058c4a0831900160b44150898a82c7225c00c8d6b00161fac11e87790656058c93f82a112f11fae00c8319083a189c2fc88971ad633bc32d800b12e208fc1188bd106ee25e419c8d3d051201f43f54979877200e220ec019112e25e420e88970032196c4bc83191ad633bc0058991128223dc4dec23117a209540a28984932333bc4bc8019112e12c432d8991192212c418c87ff1ab24ac473e859a93230c6447b49798032225c25883191ad625e411e832b02c60b6406680b692f3006444b8d6b001625e44a08d4313220a84118825f066e089a4c8c00b13170ee442e49798016225c6b58019096225e425487eb130b0ee445c4979863233bc32d897186ee4c1a4b7c5a50ed1027e6b68eff0326027c073441d863208f43bc8803256210744b6c61f0b35259e18c88391b9d257e7728f9f05a125060578978922310a41f783de921f02944bc48e78632239c3bc490d90720f146b448f796263b92473cf9f047a36e2472c1a1100a14843208d86900b0684291480396260a123ffc31905b20b5411892d08fef00841188b948fd700d400f8c2d181e0a740ce80e68f8316944aa47bf86be198a3abc7ff048a30aa3a7c52918c1006644b8d6b0792468c00c8d6b0eae33bc3df85a50e9e2a6c33885eb0856149c1c991991a711efe1c984f912551d5e67784f9122d106e20d85a50ead1d3e5478bcc8cbb068c95045ff867225b200cc0191ad6002c8d184eb0cba05342ff465d912e35ac8d18019079200ac275865d19de4a443a78ff520d604c427484bf218e15c43b6474f96d62b5475687668e8b05341a686cd87960ee4612452f8c6a090c119852e892f166c96b84968d57196c1af463586960d440a48c248a5f2104612834c892f147431c8ba28033125c00c8cef0726127e3de88e4892f006467789851f76239a00cc65b0032225c67784970656127c8d1835f07860e4c1c2818509f245f447b890e893f33bc24b83570c96198c2758b1500320cac0058385030a127c098800d0466090c64d449f945606da24bccef234610b627c806086af1ef448642c786563f9c115d185070501be19687ea803333bc44b8019078a4b9411483ff0afe18342b785b70e1e1c4437f822b156601bc32583c90cc6484c53a406f94aa25dc3e087bf13ba026422f9335058e4b1c07e842f085a3f7c16e806f25a908ae00c92e5045233bc11590df131508ae44b83ff0afe183400c856f0b6e1b349728229078a0f2486f822919de313c4f88afd0fee08ac57282c7258e125c24f8397245d08ae4f891e715f9006600c822b06070e4c53b422b99de296200cc01904560c0c1c989a686073ab41c9897084570064677896e80330c0c3a28911064615fc306889707fe131c2db86cd1f520d042758131026a04cc09d833f238600641158393141d0066191864b06ae0062263c3230c960c9e19f8571137a18d200cc94112ce1d3c4af85290032131c7db4303922215fc306889707fe33bc4c885b7160627dc599880510062bac38887150c8e0c9c04c86bf03f60e8c1c881b906020c0c1cb818f0a5e1aaa4c8ccef236627ca4b7c98f132229444b74911912e0f0c3a2ca5d12221d1453ac39314e91d1652e891121be297448883230e89244667786471f7224423a2c7450681297691c8cef1b8a29744c7920d132129766e28cef25d22acc9068a5c9b8b33bc6e289dd264625ba6e2ccef1b8a25dc116898e9b8b33bc2778dc49ba730ac2be863f0ffd37463bc823d06323e7c98c49bd897e26f26b4c319048235a416c4d599ab20b426e7c241161e3e7c7724897912e192c92c8662912f225c6778af49b9b0f041968cd89b97041416a4c6398c634342058f489b932e646c44dc589be04f452c4dc1947a067c2914dbd952e00326afc57b1abd36ee069831e9b734c0c1424dab978a054a056c0ad08d1369e2ad92b3074e324a673cce70cc5367651e851c9b370cc48c84d93a5ca36263e28247007135fe09192289af7034407284b899df33bc9768d73879235aa6b4c84f1ad135ae32d835f234535a68b781031e29359e20c8271256535860fd88ec9abf13843214d5b959605626accc9105a9355e42786269aab0f546214d53877e00e25d6c3bf175912be25784a701cd35468028bc49a9f27941424cef99de331a6a6c3190e05352e4d988ce99df169467791a309f2255a6a4c3b91525351e665848b0e9b132466447458e8a08b43a64d458992190a6a1c63d0fb609526a0cbd1188d34fe25484b101cd34f646886269a770a841684d39a1fa2f0a4cfcd03133d34de31e856509d233660a78cd89a6b0e9c63d4d318a7234860f785229a3f18f43ed84e89a2f38d40bb8d0c814f11a428e80a7147934161988b9d0709340e02b84e899ff189c7e0828499ef01649984cef99de33ce3de892499df09948d184f90cae33541c8891e999b13246664ced89260bd40734ce789f2256a66cc14700713356198913d0709) (ReplayFast.packedGroup 6 0x6a60728dba81bb037411e81a913b90c5e6da804702120b620d4c0dd23ae0cbc1958641065a49cc0a78bcd1ac206a411e816b0a6231f40b1831726160a2a18bc32d06220c5c4b1826a8dbb1da42d3876c81bb0374121824504661b746b448059ca242842f98f108f57204c0b546dd81ba090c1198bd1179a15a436e83bd0cee2bc46da827b0216189c2f987ab006a15a44024af18dba19dc06e824304662f341de8569006a2f441228af10656190c2828659214217cc42683af1896227c4954af18dba19dc06e823304862f3401a820502d6346a402ca8d18a60c2a36ec0dd0466090c5e68569006a2f4412286dd0656190c4028db5019e26cc5bb892a900b00d42b48bd115e211244028b770a72124c2e94af1806a081449580e1128e283c57586530c052bae01a816b11be14141788d63077a373a36ec03502d615a412282330b7a08146b081a91a8e36d413d827101a20ab436e8aeb0ca616747f18b4e95d715a46ee46dd91be14145f280670dba2bc457785af15d5351e01a816b040a351c3f54d61806a383a6a3c03502d615a410283471c36190c68d80610ca614c43f68e131bcd346e2828a9985e20182507c0e1019e0c7a495c1a7070920ae8f48384888b358449540dd93ba0d2c1a88dcd06960d440908fe7065a336470d81a9029e18fc31d864110562d3c22284411f8e0374867853102c627944b580d10bee30ac2ea8893050125ae1358c7c90570d2c1a881211fce0cb40a7863f12d6034406780d3055a05bc70c8061029e02f47f382ad040a139c178882b141e3f6c69e4a0f840a1ca446f8d8317ca28fc68d8a0e92d73f9c0308c2b06960d440908fe7065a336470d81a9040a433c29887ed02c62a644b18ddf1bcd258e2fe8d4711a924864b58963124225a44a2924d11fd386e224874c9c3318fc6ff8c249c2f409425e82889c27377c54c4e0f8892395a706c35f0a0237a62988de89c0b15a46978fe50c1137fe22085d89bdb109414449499292147a6f4ccc11ec5379e6898ea102ee38ea6efc74f0b4621b26eec2ad1a791b767858f311c921b7473f4db5809601fc024835090c7218c38e430f82360c3a431c4e710c534962858d2483173d1473f8f311c1a062c6da4ddba0563e6a391c6c50f3d03762f980dc84af095c3914dd9927612744984dd5a43217626e9c99516662d0a6e7c53112862a1c7c64d439a8633d26e2c1731c651eae32c87aa804f237c0134c07980e4bba5e6cc251799250e24c84a1128536e62508a989aff3bbc0bd8e269ad30f5c1ee83a90fa200d42b485d905f20ab40a990089ac7238c49e4d519aa2160c2c28f509aa33ba42c08ef49a8f17f41319161088a039a6a1cee9080a3bb269ec00f0ba934ee17c82ac9a7334bc7e4800f0ad23f92697c5d50bae02445ba4d239d6a34bc0bb8e489907015c1ee42cd859a0e22631c0eb01e635d262fc0350046054a622c32b001a0e1402b8cac8a1b0b242864beb8a522faa001c03f007a000a616c26f192530ae025807f029e0d425c3cc63170d30361e784b2970f344c7af84051e9d1596680832b20122e1c31f85650ace2f3666c834c92cb16ac4b24ba392ba07e44e64a5d86960d3402a8fd28f671ecc52e4b959fde2b125c3c4e30c8527764ee835096d7442c2b94b3389424732589ce3d1c6a184c7184aa989922aa41d4852285cb023c04582e505a92c466b18be9227e039a57ec8bd00b52b9641c8d68956700dc18c88b91a752aa62648e0519952a3e8bf879092473f840ac4707a6021c1c4914a75951a2fda478cd5102a50b7e16f8dd0886f23c421b894e94bb18047b34a27848a49d46e942df921a49d416f88bc93572f4415092a8922f0b4416c8f9f144d23ae0fe89aa8e8b23ac0fd8b86829b33bc48b40c9829a0322371c02f0dc51c860798720806300c43a24a5589ca35fa528c10f111920b601a882c940f021455445ad8b5a1752403d23b100d0c36077830c8f030ca43c0406b809a01aa43ec2e310f90a9e01782a684b3023c12c46ed85fe1bb2371c0210dc527de9388c4493e30bb471f4297a4e20a5a31ad2711859093e1278634934f433c62f48eb934e07f447549dd80ae448a113c25f044d26f616c82d706220ad24c8c74d089a038c0ad8d46931741942cd4985a1c225c602b83de89df13bc33249678466090c1a48c9a92bf09941b248f799663f9a277d26509dd225e8548147152d200e80b801999de200c00c889589de468a00cc89719de00642d78b1d1007192c33180191006225444bc3c9112d006600c8cef11ed24a616791de922b05ac86784cd09d123de47b87bd8f7a246247bc64b0032339a3bcc77917a113be2778b0c912b196c1af8fa890eb49844aa48038b5e21d23ffc00b0c7214445e847f7922a0e4c49447798542320a20eccef162e16bc58840cd890e181a00cc897001600646b5841d019a05341e583b9047a3032066ccef112e00646b580cd083a0f0c473441d819a35ac00c889719de196c0058319083a189c4b3895f047e08c41bb87790fee00d40358a0705111fde44b80190632196c67780cd12be002c4c28d6a8ef32f4494b8979200a0f0c6ac906506720dfa20ec019063203346b5889719de196c005841d128226f44af441d8032225c25580cd1ad212c418c8d6b19de196c005895f0fee08fc5e8897904aa40140f9c6591789)) (q (ReplayFast.packedGroup 6 0x3493f814f08f246646c3848f13ca33fa23cc50511be0814415892b0a6233040678f091f0e3e647598ed91c8e01fc176808908f240f46964951900624bc4d68bc720252106024820506ea0cac37089d50b36200c415922d0a0e2104114834904fa32f44a8824511a92106195800d00de317c3f683f48dc31eac68080491ca242842f982ab05522b4c575800d065a1b823dfccc10a891b8602487ab214217cc72882a915a62bac42087bf001a04c41ba8b0505560cac680835f18be1b84139859b07e2039c6c3835f0a02081402b8a8d25d633045d18eb28dc3189c2558d3f0dc2361c18a81a11da6136a420c0490f5642842f98e5105522b4c575800d07522102575c32b1a0209e413786270b3612ac69f83ef0dc2361c9758a968f7f1eac5698e5105563404006832d0c8e01241ba87be95a72bac02483750f5617cc850885104e63944155826f15a6141c91686270902003405f832b0d9a23044208ec90fa2330486e8f3b17412bae02483750f5617cc85088511ca20aac1378ad315c748b48d14ad3801a49fc0a78a8c95a30a8477f4aa387262bea54cc5550b89262e5eb919117a921061958d01131621024eec32b2311262e155838292d30cac6808147029e2dd41c182ab06fd258e1c98b3c86ff2f441bf4917a562262a47ec07b050923de8cc892a885b305c21691a291ab13644b4442d885a305a462c4df062921c627386cc90db474487785d2909b2c2c1c98ba69067044461e831e902f2f5c403c39316811fb60728da88fc713a431c88fc8f9b340466c8dbc8f5701241ba86788f33067c0974737a3322a1a399c19f0a3d0ece2b583b28d9b317c64146918ac623146ea441f883e0e6c1c98b46883f2b441c88ae28837453c6a543b396ea107c0478d2e863b0ecc7f289c8858f3d9475081791c75027e33b8658809301241a68d010a5e0cac8eb802b013e1b32055c19b099e1124291409f813e19dc2ee8049069a3404297832b1fce091411480ab1182438432286751c2615e443640ab813e01241a68d010a5e0cac32990e0813f0d3419591d7009200ac680867901560b1c2fb831d0bea027a18ec07d063a180a055c049069a0cac8eb8c8f015619dc34885651b6a106a055c34d065601248eb802b1a0214bc33c82c70f861ccc220861f0c4211a405589608e670d340248c8f1fce09141eb46dda61a4c3a366c5690d430ea42e9469189fe3f6a188c3ef0621136694284d88aeb14bc2b486911bfd159606880d30c11107e3008b750b9a035c70242f585ea0c7a20dc7cd0c1236ec30143ed84e22e1a1a8c5cf05650d36350839b17ce2d2a1a3c94d07050cbe33a852914f50b1e2f985fb058d0c566288bb486230ebc1f6879e856b2d24084c39107262b4a033c5d91a76174a024c1090622090c15a80610622090c08482b50092019c1888245045219dc3b687690aa215d40b1c5a31e05012603380490622090c10281090ca63f6c33b8315065e0d1c656838502c50cbe1a6832f02d6333c138841f10f5058e1218153195a048c0b1894906a21a841c98a6282c7433c0b1852706a33c0c350839318662ef218ac563223e36ac1a6832f184a05ac1f78ccf04e221ea16bc41b0cc1019e033832b021232cc188406780c20c4411e8245040a042416b87ab05e20d7c13d827117ca019c57343118212277216bc1090a0106c631e934317a104261888233009206c418a834d069601241888109036208cc33b8315069a0b5c19643178eda25bc60b43158c820d1c27441b18362139c80441b18092139c1a68425062904261028311048a08cc024810904e20c5c1a6834b00920c4411e8245040a04241388317069a09ec3438233065a023400588b70ece49240d88833060a205a18bc22906560d1c366800b0af2201a084c3110466012418b834d02120d2e680832c82130424196c3b919b10c5e195831582121b32188c0490696258c7f3863b15461b3416bc00b202e305a084c77d02110ad61958cae81bb32b41c24049840a01240658d011b6a03743cc8109a476036406a82050a6e04243f6924924690426399839b0e6d037691d87ea80930374401804923ae18ec19581090cde305a084c4ff0092475c11e832b062e21c4196927301ba08140a78cd9021237341de831506a23f6c48b8311256a0ad416b4351877a12cc5754315909a1d32084c04909ce49ca024c10900920cac47b40498212037418a8049069a18ec3378803182d01261a880492246054c122803507b90d4610290cf15310c5627f810981ba200c10281090aca0cac8048385058e04c4415818501a230ac18a867705e223cc96e892e862b0cac16380d118560c541a887c30511159608480dd100619dc60b410981ba04241958fe720120b1c1198245028e336407080e5125615941de8539190d15962b28e410cce19e22b2c53923310d464b58564821303740848229046609141218bcd006a0d446da8271019e05bc3f186dd10063f6c394806111be019c6e947e386a236d408480dd23e209c4122822909ce0d3446a86dd8eda1ca436e857886a304241198243179a0d4410287e315310d460848233048608141a884e70fd525ae329850486a31f8c5e6410981ba200c10283510696053c320863b065a327c4b1806115e236d408480d112d6011c7ed88df1b062f9450b4af1a19e0bc24b1c4e706a1) (q (ReplayFast.packedGroup 6 0x51c19591d7048a1d1c8048131025a4364102814f0cee0cbc26c89c10a0a0bc48cc89b31855053e05f80dd1fce340419580490466402433c865505ad051e06e80bf1fce0894804823304860cac8eb8347028e012432a814e828f34040a38bd116ea1dcc0064225825a037405f832b23ae4024098820509b214c4660822703fa3a7a0d8c0490652195494a84fb029f29741b340bf8a0e053c06e8049065202fc0d884ed047a091418e41b18a0e053c31c8cc9017e0ea4664844d1596038c0ad851e817f053c06e804908fe0ca405f81b1047a090c0c8822510260d9a0d8c0dd017e053c28381b10c72332422489708aeb147c0f88948863b090c47841b1809213243be8d61112d053e06e80490362141c2ba893f0caa053c478801f0f01053e0d880dd009215d433b86550a0e0ca40a3814f06ca097411e8271252a13ec18e84b310c62fac6038b3f0ce915d609681b101ba012423f85071df204c411e82451242330429882050ae906c606e8049065202fc0d885070af2162e32a89848af304b405f81b10a0e04c411e822909bb13743b842df89fe4a520d8c12d01ba012423f83290a0e053c0a382df16ea06c432a8ef902623304298820509b215d611381fd1afa28fc4e6839101322d7a283c0dd0a0d06c61b2864304ba06c22b6c25d04c23772283d00f009113762bb862f0aa2137462b44ed932239043a644d989b224ba26fc38d1405136647f8945158623ca113ca17135a2e9c113928a88f309cc16c43f192863762096c12d048a0dfe8c588028697195c13287428693106c28e432f84660d2a196c50f0ba907ce01c84490e4904b60068cef01ba04b4046808f1a020dec412412d847a08cc114812d001a03740f98cef201e0cb42bc8b82862b33bc33042df81aa4d0c0b492f085af051c0a790e1007108f6854800c84573404055852e844b08cc51e8e0f152d07ce355812c833b124c3cf412d801a33bc3324113a4a615d206ec36f001901be68083bd19b100360248375085a1eac096806f13ba0b7c03787ab047a0c6416c800d06560a9c03787ab025a239c06e83c300de1eac0968dd081bb01bc11e800d0f560c6416c804f15a22774096804906ea317c0a9856d03e501be1958d0100de1d5c037802b00de01241958d0106ea230406e9193194a08cc121885d075a43841d484eb0c8a174c2ee8663065d0376024837506be468c0248375062a28dc26f8131001a08a426c406f825a037403780bf022501be19586d701ca038c3f6848d092608ac01988f700dd044e06e832b07061734089832b07060aac0968d0100920dd41f8800d04860dfa089c12d00920dd4089800d0452067423c864705ad0676089800d00920dd411491a3062a136451b41138092317c0ce837506561eac06e85f707060aac2fa85dd025a3404102822506923be4639864d065e1d1c4fb850f1a7e279403d8112869301241a487ab033a037419583830b9e04b47cf84ab0c4213b2112c12d044913b6142868708d10676195804910560dd4102922d0a0e1b34006827d197a2b8c48d8393125d03760ce80dd048a0f2462240dd825a0cac024837501ba200c4c589632322201a06ec19d025a012468087ab06ea037411483490466090c13c862709da2f4412a44ed844a11e651b912f18e5089632382d70cc503760ce832b001a0fc4112807b01b90fc6096804906ea25a2112c00d026201241ba822509d6468c4624225801a04b419587c3050a275c62f819d0f5625c425592810fa90676096832b1a021eac0248479033a09148c587c509d906760248375033a200c3d58479025a0cac4158d01044a08a41a4823304f208ac3f6862701a212d41f88967077a13ac3e685ff0b162a8c5cb458b900628dc4a885790b4e258a1f8c205245a141c18a8cbd11a908960248375033a1eac23c812d06563404276806f0f860e0c1128037006600841f886591a890fc640183f089db1f0c3f68ad31a9d11e613e8e450e5600320cec7ab00920cac4158d0108f20d24119824304f2189c2c584ed17a23efc2e985d7061615a45ba82a919320674257458b848634042ff8a9716ea32aa276c3d70fa20f7223cc04906ea04b41958d01001a11e493f814f1a5e2dd415585d319b2196472044798d9a00321f8c92b01c6114c23c4347870a2b4c36a4227925e07e44d6412d86561eac0968227047a0c6400682d9054f070c1c24227825a1b84015412d8f560cac680858b025a08f418c8ad1001a0b64027832d01b904b62c587ab09da1b84195804906ea275409685fb0bf20e0c8c2828d055e164401b83c3089a200c51b8779233223944d98346825b13b42c587ab06561b844ea859b07de200c024882b1a020dd4113834904f20e1454b86270bfe04b424a825506be1efa113c04906ea1b84401858b0f560cac4ea859b146e0fc41f78b051a0200342c8927f19b2053c4398227054e0a346c383c3089a46643bcc803102e21344ac8a7a8b2300341958d0100de0e145698cad13ca23f22c5c7ab065634044208aeb047a0c6416c800d008e013c142859111a2162c3bc8daa95d70cac37087ab108217ec1c18049230a4b9414685dd06ea2bac4018a43102d2bae4018c6e90831eac420823d0632355c16c4ad381c236a2420c32b0dc22754680804906ea2104282896700920dd442887ab0b361b84401832b1a02) (ReplayFast.packedGroup 6 0x18046038beb1ed5184e4588eaf1d76184c74a431d85420c7229dc37517b614ea412c765007209345d6481787aa2f42248c1e722910d8624883608763445c62c83f90762147205dc0bb11fd11062d58440817725140aa88b501762b3c47948078f8a0f4c6a947f58aba34f23f6c6570fd91fc625784688fdb09946d347d5916a055448343519f6a17341a88c848fa70af478947d18aba4b4a3e6c965126d1efe32a92e50ab609949598837074e36223dec2df25e10ca632a8ccd0666094474383288f5719541ea84e1078232fa3c9d07f1a711e06224819d0b211df61168aba86c319541328363175e030c2cc836102d11de62b4819716ea22e405785e28d73099400686b9240238441434771906e00e23accbaf12f51d5e7ac89488e9b0ef41e88fe48e8f0164026828a8aeb09943a38f590aea19541b2c64106c90b7e7ac82df0da91d1e13283628daf132436b8a190c7e2e72248c6551fb609942b1859915be12448b8473d87a22172395c3bd07a22a4a35cc335023a1ae2392ca230b4e293238dc33123110bd62b282f48a0f141c01c46e1917226aa36bd1ad25a606ec50c89b303de253236ac4c912911b4e8d6844303391b36198931a8d730994617405580aa0942355c2870516098434ec31f1f9a457a332c62508d1194624986268c670a8444c443d845204c421e462f815e0ca2199c33304ba0d922ffc803029a35ac1e883bd202e16cc2fc83c30e5117e693883268b5b01341ee452f8166477429781ca8b43094410b90fa87ef065c1c4419d833a174a1abc3f70c7a0d5a2c8cb9909b514be08f9228893f1f442ea82ab00710fde2218a3486af110c9698e2d11ca14ea193c5ad10b90c5e0cd861917010b061c2833912f90536006814d07260b020a6d017029a16bc18b800b10060c9c52c835707ee27ea1abc5af060708b429742c1a02e053418b85af0016200c1938a8115de3ab41fb8a14829b0c5c4018327029a17cc2968e51051a0b04255862705fe0c0c1c98a590b2227ca181c803029a0c5c296835706063ab450542c190060c9c2b192d3202e16cc24f8393064e11544f6898714a62bdc3f887f5045a0b0432381fb0a5219d42a4839710f9127e5388ae11d5a28120a6c317202e15bc24f83930c8e3ee40a6449f8b4a002c401832715da29f47568a1107ef0a942fc91890a0617fa18bc49f062e405c2d7839307ed127e3178317202e16cc3948803064e12ac24f85f30c4e0e4c756839b063227fa24fc96f202d0c5e80b8a590b5e127c18b8add0b42246218bc3270b6615bc394849f100612ac57383170be64ce431343178cb60c5a317ca590726299a2ffc339117117e615285e30a0602c431a45db864246221c0c2a50a062df48c483870c420e022e3c5510ca116b61558634815b12bc056457188862082193c54b064e08a41f0452fa1be2c8a193c58b06fe0c9c2978393163914be1bf83271771131e19b852e883f12fc8634327864e33bc5c5441d8ac6311a193c327001a405c20f8571098e0dfc20f864b083915c62d787bc883f16bc55a4327864e2bfc1c9800d100629cc7568a251a9a107a193d0170a9615c48d183930c960c9c58a4571a02e152c40183570ae23944146849f07222b546a6933d13e515c62d28b1e8a97003426bc30314b110762d791a309ae2ecc1c9841c89af4b9c99184d71326152c2b890de864f0c8c1934591845a0b022c5ccef202d15e62748d031d7114be2b587928a0f00bc55944ed803e13b2175c35505d50c762b3831c8a0715a46ff40cb801a3b92053c0cb014d140600690f289db03546e044dd8ace34da26dd26d16ed136607289ea8983149c48e42eb85d61b4a1c0c08d070101ae1dc806a8937171c8e1447f83ca27a42254143806a050c28144418bca126a1baca8d1b390dbe24d90db0bba2fe21a4c1a315510cbe94483848653007c0a5869c863b0ccc3e94307a562030c2be42df83e2332a16bc3cd07762172162c2ab10b90a9e1e4805a848b124c8d74243854a16b211ed2e100a6178a119c6d717d2189a115d18b0031083e067830683630f0c6938bd0829318cc51f412d81c61132089c42b0e35037636f934680df0664107405180a224a2024c63f1165003602480dd001a0ca432b895e809301bc024800d0caa0dd47f38233065640246808385023e2072024c06f06ea24fc024812d001a11fc54a86770caa1d641b88131029208a41199253022614bc337860109d608ac0d886dd09b6130444785db1eae31820d8c5311eda384c7b5412d801a04b411e806f06ea06c416f423d80de19541ba84e70cdd089e27d9294825b01bc35c800c80df089c006836f201e11fc1958d01009219e4037852f00561f44220861f054e11a2037c00d06de089c23f80492152090c119900f065634040378347070a2b4c51e811f058a10fc1a4406f801a0dbc0248227215208cc807806f06be04b412181530a0232b40918a191bd108ae51e843f0a4614745ed81c3229e11a2113c12d028f2dc41c88bc0817f13dc599404981ba02fc0a3832b1fce40246478245044e162c024422781ba051c19591d7017e00ac06e80bf028e323c096822b1c19089655387d4829f032c03f414781ba04b40a3804906521cf43ac90a9045204c42c584dc828f02fc06e8d99001902fe05f80dd1fce0cac1c28243201232b406e80bf1fce)))) (q (q (ReplayFast.packedGroup 6 0x44408580550cb208d4301866b133d086e321821b02561bf21e9d14f09021b1428c861f01c2462c02c83a90aba1754607899b24310ec6031808908ea41621bbc1cf0396047c708431783f223b216fc1f911d5052616f800b003233bc2d985631ca217cc0a487430b2e087418b85ff0b750c5e1bb83170e510dde1e584171a91052632282df0292198a158c02b05610b7e401834b0cbe13ac2b193430be64284728865b073e0ec46028217043a1d242cd8fc709f20b7c1bb914312250526275865b003233bc72890a10be617fc1d88c051342085c3a484f9029246cc48143b18296340c8e186390b750e7e395821d078621421b4cd0b1a22142c66b436186d201bc02c83c504a101be037836086f700341bb406f86d2085c04782d700dd0d460bc817b19d501be1a890ed06d2023c10b835d17fe01641e48f851f7e16440378a51247d0d461b48217011e0b5c90d83510c4d0da633b805b06c3085c00689ee86bb00ac8084251842e00341284359a22a136490c42f7854a0f4c281863485db08b40068a64802f462c2de856f1d4646bc17680171d310bb68d783a92316222c10b80590aba3a8400582ed183e0d62176d1af09120ea44458ea30aba15bc75082ed07ea3a8475183c9082a105c74d8e9d1fb6183c17b862713850bb62de8f9f10da14d474283ff1d360bb42c1860f08e617c42db87130e310bde8d7918b05ee3a64244826d21f246bc2ae8851105e0f2420b835f1d390d662448fe318b20f1432b8a5f0d890bde8d78ea3231616f42b7801788fa3a8400b8cdf04e23a1413d8e9122321c643e783ff08063a6c085848105ed005e2c0840b002e16dc308860f1d223a6c13687871d0a318c4f840178b0211f438787150de21a4c1f38009002e3a14138826d19be1cc474843358d621bc423d874119750cce5818393173d0ca694d8565228a182216eccbd0ebe0b74407817f19850b763af88c719610a06377876684d3073c24881cc84c31c7461881cf046f4a6c562405581a244aa025c3fb07f2034c1ae4027804e003e025800f00aa08dc46f8de904c21be211bc04b2529015694a88df05ba37a2025c5050cee0d8402a800f0a0a16a402580cf0eb1015600780550eaa0dac1b14055801e141432a84ff04c208dc23b8055050e22e47fe836880ab1954199867700aa0a04507875884c30b7c1b14237801e14141308655066608da130c3fb01c61d6211bc67709fe0ca41de83d1175e00e2007c00f004f196c2829259111d003e007823706320dec33b850511be0c6479b8de904c2009c4a086f904ba28f41348145180a1ef429d8c1d151509866f491c31be61e2445a4237801e19dc46f850504ca08dc13a8271008e3d9480a8725149108de007867711be14146f4825d04c2009c16e80551d9a218c1eb85050992270416f82370a46454417842dda38637cc8b48c4084c3237c28280270e5631048b486f91be5009e46f8505040a2e8c74e400f85ba0e7c1328027252a0cd42e68755035a0994013929509fe12cc130825d06d60d6426483b1170e387c3de800f05161d1c45c86fd06ea1e0429d8bdb1366301c1048d151e7a35dc6fc400f89fe0dac1ac84c909d612cc35581cf199e0b2c1f889311276003c604926a8d574a6c8a490cb1b851736013929509fe21c410284b30b9a0b7c1d88ccf170e24ca2e6c9f906510d66259853111320fcc95d8db917d50ca610284b30a6222641948beb1a2237d40be8e9e866b0994013825d252a0d6419a839f84ea0dee138930a86b31d5405984ff039e07341de86ab03ce0e7c1ac433584ca009c94a887104ca009c94a84ff077a0fe410284d50caa115412e86ab0a6222c43a2837b170e1c7c136823f11722f4460f8115066a119c32182d50d5e173436b471f84ca0fe45c3820504ba009c94a84ff0d5614c4458828b0f6224241fc8b870e8a14c410284ff09aa11541e8874d183e119c08a86af0daf0d64903877502fa23b42d38d1286f708141bd46ab804e195436b84c9066a325a1bdc53111622fac6888df502fa24ca194c205145633f216ec265004e098412e82dd252a0ca402388c109fe21c41028047004e19540268e1f07b601fc54690e1075a034c4d985650f3e466419888a30e3e2104458837b0eea1d142d388ec86530994013929506521d5412e89ef0d550ca6194847705350ca6132825d040a12cc4fc8e1f13de2e1c1458a0f02d2333c49942dd84ca009c94a8329008e0b74460c7551167073c0e681e71b7d0b761328027252a21c41328027252a13fc1de8329008e09c413a865504ba01347e084e10072307c2348adb066a190c2de85d105b922c67508e131d3d1abe54386ae85bb08141ac877505ba1d1447688b10b46169c4d848b19d9e369478f82931cdd0ca61328027252a13fc45887550caa1aac68283288f130dac71b81e10f11009e282802691634a5443883bd040a09744f792950caa09941fc845509aa098412e828b063e040c08889b3170e0f442708039022a0cd436b8beb1a2237d474f817d0d5d0b767488e831d1a35d416e90e28d5f37d46d186af1d3d226629884b307e22a1c7ae4897890e182219ac335200d223e6778f6490fb344474f8ef11ed63d3407989f090c745e447f43658c720d923c4ce371a1e0d4c1c78df30f12045c919437b86f634ac5b6484d9dd211ec77848418a62) (ReplayFast.packedGroup 6 0x16ec67a810d0b96378c0bf85f19dde1736212804d18fa09ec4b045cb823a42142dd8cf51de23f042ba45bb80da07d40c18eef02fa378c2d9878e8b6f00340aa45b3801a160e08e82c48aeb15047764561824e3dba270c5431dd904364d984e11dda3bc42a08e85020e0434144453b9cb63d64713453599ea3ba428dc40b1de513860858111051113660cd8b54896328f46088038894b0dcc2ba449b86ae00aa222c2310b210b7e16f88ae862f0c5c2224097812e2d1404691dd023e09045d640979756025c94d849b077e129224dcbf7021e126a252c0970f4a209494d84532536432c5cc449b97ee0f1425d44978ce61522195d07f1ab106f643781bc859b1e8c70e414384920cac0cb8ec3059a050a248c0a923961e12244c29d05a911de25283c714e9109e2528bf683e7068c0f943e38c023c821e9c46109650e7e88f85fc86fb265409e8b18869f1464644412f8c7a18fc09742c589ce48a210fc21f070509b6010903284c3021c896425987c6096413a827b1aa23b3c7798a611ed9096668a85811a2509361b0857c833b067428e42439f46198211ec373034908062ae8b21054a090c0dd823c834b1954682414f8ab6194c616400f834a003c5c740bb84820dfa007c0bb17da003c5f7839116ae053c2ee85e50bd62fcc5f888f5143a19dc02d89af17ea02ec5f6888b051a462c11492c717ba0f3c5ef922d2341053e0a790df15ea0e445ab820117e609345fa8655066202ec5f682590aba1dcc433918b1032091c11a90e1025200e212cc14f21be2bd41c88b5704022fcc1268bf50caa02ec5f6800f0c020dcc4df82411da10936007930917dd08060a790df15ea19dc2c58bf4829f053c11480bb17da462c5f8800f15322fba0a7c39116ae0a341c985ed15e9051e2ae8ac120d502ee05d8b5707222e3a05dcb8f028e2fc405d800f1b362fba0a3c00f167e2fbc0a3907117e9051e33b8b8f001e2fbc5f985a30bca2ce450e92770e0608a486f871b15e9003e5c781470cb6053c433839315ea00341b9800e834b00345444147829e09340a385f30cee06920a7c7ed25ca08a457a800d21be2a220a3c201028e2fcc8508fe3029e313412bc46100dd053e1008563001a2a245f6814f15ea1ca48c68c9c829f051c5f9834b0401051e0a78bf5001a2a2412b8a1d028e082c5f6422b8646405c98f822a84af20e4306814f049b238c5fa42158ac621e49884201829e06964018bf4829f00344338b8f028e02ec1b98026828f2e3c70180bb87262bd201dc405065900a605d838b0afe132c26684c90c8218f431c929b040a3f7427086771fb622cc4f181cd032608248a480d10052260c0a385dd029e112c2ec82ab058a207401d83cb069e1bac1308beb034a0dcc1008c2914a608b44f6420195f20e4c5c941a59db63b546788ed710523b2a0a7c4cb07a217e20a3c4c90c7a4c442ea9161073e3f1a014c607005620bc01482d881770e2c04fc4cb0c7218f41e48c93099a190401492e4803b00740a7406f813e0ea405d8fc708a23224225918b091a387431382c904f601bc1368fef04f22e1c00b887d0a82302205dc6770176237c1e4835e81770ea404f80bb0c4e25cc2e5857d00b218d4006857d045219dc0a38a6923460e445414147a0d6468c5b840bb875208547ba8147017609b40d285f320f6394442892eb04b10696226848d092d02ee0a382151eea0ea40488dc90175062e1268239007102ee18c8201028e08541d4809104ae062c0d280bb23a106960ad91590752027c05d8ff7089a200c33b8fef034902ee8ac815b2436003433b8621160a09ec13c888b040e333c40180ba84af051c10a8f750752024412b433b822e32da196c00300e508060a382151eea0ea4048820104af4bac6c44201828e08d41d4814724360854310888b089a038c06992d70cee016428d8f75013e024401c8dc7040242b409283c91006069613d8279199e2e1c49e4147842a0bfc1d48091085615f4972837f2316158433b814707aa0a9c62189f7024a08ec0d287e517ad06961d181fb116d051e2be83a92316113407186770ac218fc10a8f75028e400402d869b034a0d3c0ac414786fe0f344fb8146847718dc31f931525e1085611d82150af908ee2ae8cfa842b18841d48091042a122c28f84d11b110856226855d0baa0164607921a8317067c6c4409fa42a462c24086c507a6024411d84b1084e027c0c582570dfa42b48c580590b2218e42ae870d09620cec69f832d20fe215c0068214867705943cc42158caa18e428f84b107921084211819f024a34fc287928322b6085212bc37d2429085616e835f017633bc12b418ba316016404883a90aba1c3425883c9084219dc19d864314be134428d8215042e08e468c888b065a188c0f4920106be071c0c5862d19de1f544ba433b8d521a8a10cc2190675109e02c9231192208e42c8409fa42a0f4c24086c5013e15748c58059012208d451e821b0a3d027e11d84b1242a462c24086c507a618e4213841519f2027a213c215114e1bf4728873310ad08ee90a918b09021b141e9855d0122109c2648ccb043608ec10a899f08ee25ac45344778f56141211dd2150aba462c24086c5084e13241e98ccb043611dc32a805b19961324282899f0476126a23bd215075212042ae918b0d8a109c26483d31996086c1fa8cf9096a)) (q (ReplayFast.packedGroup 6 0xfc0d6806b0be23ba415b8091008a101407b80730d161ab43428141022a004c0c5822f1d79077608685cd00d707747788eef00d601542cf847080d70774778806b1b0a10ac0868cf506c20a6407a8eed1dc61204231862509710a7e086820683bb01ac6c2846503b907262de81ad1cb6015408681c907fa0a7c8938edc83bb122c0ee806b1b0a0154086916f21960722185cc15071107760358d8503ba3bc4245851923fd07760ee8472853333d407b836083bb01ac6c2884f021a01ac6c281dd1de23bbc0e0846e83bb118c28c81ef069e10c401a80230ad2406405c906d231901ae0358e850b9e3bc4185806b1d0a01546f181b508fa00ea035ceef00aa378c022806b19ea0a64774840910d60fa472d81b303ba0d7c01d43e9885601ac1f483af8d6e3bc214cc42b00d60fa47788cf506160ebc02a8de303660a64305406b80aa167c77780551bc63bb401d81b31cb61adc03545cf8a7e3bba1f4ccf501d60d867778eeb08e2149c02a8de319ea00fc022810d0902118425a84b907fe01cc34486f10f921fbc774884d1de60d841f481d11aa21a942e782e68b971dec28f45478816054e73e8ee8807701546f1853b007501ae29e8ef080773bb401d806b1ddd00ee77680f100aa378c02180450bf233d401d8eeb21ce480a01dc5f919ea13ac77680f100aa378c0218093008a17c47748d430076054c344868b0d7a1ab40a0862d0be23ba427585cb0a8d18b677680551bc615047788f7521ae216c72d453b822e046429d460b80aa378c021804510d6054c22a8fc7069e14240ee8e5a8bf304342e645cb808a150419a8e851c4e3dbc09285ca8be3105c7f145bb88c216ea0eec0551bc606cc08c86890d7a07740c645cb88aa01546f18e5b0366011424c8e1519ea3dfc15b81e900aa04340b48203003e4d1a2ddc481021a1a0223ec0551dde11f42cf8cf48b671ce46c2459f875201342118cb888fb01546f185431dda14fc7788bfb1f7e3ba4284840903a50d7e2848fbe86bb03e485d430d809a0c32187cfc119e90c3620c807e86173dd472d415390d603ac83c405582a60c341ff8055008a1084211841519ea3ba41878e2706163bac1498c0b1b0a1bdc4278fe903860d72185ccf51dd23bbc185810d090212e433b835e861f0c340a9805508423bbc1af859f219d054e0a98eef1dda150c742830f1de207ac1f2c10d0411058637886b107ca00540b044739dde11c629e8eec861f3bb40a9853d1ddd093e67a804521d1054e77681531d0a093c2d98e26849f0c3420b8ee9084a1c8467a41539dda0c341ff8055008a043402b8425082e33d4774824f1f86054c7e98ef1022a389c3bf8cba849f3bcc0058eed19ea03dc7748045035a07140df8d851cb600f443586890d161af434b809d2406115477583a9251a093c1628583022a389c0ed8335031a3d1c778430d861a01544238eee861b015427f430b808a119c2308d85061a3baa02ac4e71dde0154776806b821a150c29e8e85111a3bc202ac06b021a139c3f78eef00aa0ffc21183b91de60c2c7df87c9090212e41b080e1061e3bc46658af308df14fc742430f83a233d4777834f1cb607ac0f88e851c4e03cc18743618c1a16f40058ee9021a039c28782db1dea354423e8a28861701542118cf500d604343f78ee909ce3bbc2728eeb06163bc42988d21229d0c2e022853f061a3a143618d8480ab01ac08687ef00ae227c02a84b3096a3124243830b1de619dc2cd8d51003231ca1aec7e91cb50c362048293a17221aa0c0c94b1c4d05d62038ef280d704340358e8509ce3bbc7e084670786118467a8d851dd600f40ba8ee90906341a0bac409074a11d406386890de20f92091c9570f822572035c04508c23bac52884e50a3a3bc43688e5b0a16254a022c5bb1d0a048c67a8181008a3bb484785bb1d0a0114776812319ea01ac6f14123808a3f04776406b82e622047134045808a16ec1028e84808b01142dd8e85021a07146f1806b19ea05cc8538e2680d7043402285bb1d0a07146f1806b1c4e05d42f8406b8b7638547424045861a0d74071804519ea35fc8b88d850b763a141ae81e71cb607ac7788ee9008a12546a1830d1c4e0a4c7758cf51afe05cc6f184e700ae046c03580d508e2038c02f80f106c2048c0d690310c42283c9898edc8247396c0aa81530dd2317c6b6812310961b6c2de883d1db901162dd8e8506ba07ac77881e71cb6038c1868e2700d636140868fd7009a09ec03f8eef001a3af41ff841902ea3ba41b08de314aa01140aa83c319961b14775829388ae23ea022c04501c603c40d68dc322da0a4c7758edd0752182a1b0c6731de90d7603585bb22923a12186c5bb1d0a07a47ac8b59021a43da035cee31b0a03c404185bb1d0a0434006847305123f5c0268eef1de62584141861508323ba4031846f0bf2389c0ba8de300d605440aa8033023e0f2472d89ef03b60adc170901e80d716ec7428fd71dde05d46f184191dd211bc031810d1de61854005800d1b0a06b40df8e5b03b60c3476e821700d64c941ae890b08aa3f2c2e5435d801a29542bd899b078a0d841ae8fab041231e407181eb1b863f6c39145f9821a16ec8538e848b9703c434f809c83033bbc6bf818116b2378a239c10d07fe2582238c47308e23bd427e8ef08b7704342dd8cf50b96389c0bc85f08b97) (q (ReplayFast.packedGroup 6 0x562038c29d08ed01ae2fe80de80d3003452c4063913e453a02ec4230c05015609b813514ad013e1208200808b013c08f81c302a101068f48db70b9500ee87888688027130456c8f8e8003043402280551bc6004c775803b1d0a00040208cf5007e01741ff8415074e3bb477980f7001601cc34586ad00d2115422b8d85246204040d680530e4e396c08c814109aa0f7c03187651de212c403540638002017420a806308e501ae01d8e8500d21154000805d082a3bb40098eeb08ae36140298045008233d407b87271cb63bcc005846d021a07ac24780e71fe20b6c0c04069808a010467a805d07fe01546f1803f0002105477680f700e61a4c38580131dd611b477980631dde00ec74284a30a7a3bc40f5818a80c7017420b800080bb00041d383f5091e3bc473e8eed18f6010467a803b1d0a004c775804500ba3d6437283651cb614942858ef3082224d202ec0011cfa3bb4000848f1de2389c0f1804119ea03dc77a805d00263bac04480630d1a1b62031c04119ea03dc02a8de3007e0114038404180020434186400180763a1400081e907c90006020800100aa378c713811700263bac77483a508ea018c01d8e85011201a4605808b0d661bfc34b8885086614242de806b1de2142c72d80c7035a07046c28043013a03bc051867d1dc60adc106828f204a3b72063c03b1d0a079c1ff81a7003e3fb2035ce270002022c35986970d7e01ac06381ad01ea03b472d40f5835a00ec74280551bc602340e084fd1b0a3b8c02180ef013903b601d8e8503d604344a68edd00aa378c08b912480d73ba40098eeb074a11d4713806900d60faa063c03b1d0a07ac14f408b9c4e01546f1804523a501a602a8de3008a1bdc7f491d28083389c77480131dd601546f1804519ea00fc29a8c0b0dee1bec7f4869300d23e6a000ce2700023bb422a8ee9021a01046c2808b19ea108c6118ef103c600ec742808b19ea3f5c77780551bc6004c77580451f361aec37d81751815022e0098eeb008a146c14940419c4e0004776845500263bac774847500763a1402a8de3008a213c0e08e5b03b601047718fc119ea00fc07a808b1dde108496c84b28117102403981610d11010631285be8003115402a8de3022e004c7758ee9074a018c01d8e850112011408684571b0a014c08092310e4e06b472d81db008203dc07e8cf51dc63f5c16582cf1dde3b7475e800104221a0a020c1db00aa378c08b8ee900763a140098eeb00821acc35a86bf0762063416d850b1de207ac5f084931dea0b8c1748ee305963b72020c1db00aa378c0228f9a807700ec020857480d73544779404180823f0467a85471de501060208e5b011a01ac0f6830f00263bac01d80551bc60114086805d007e03cc03986890de2076416d80e70906302c774406b807601546f180451c4e3f0467a803f01e601cc344833502a5010601d80131dd601546f1850b03a60c3a01dc0131dd63bc401d847508da3ba45fd8eec807701ac777803b07fe3bc488881b28077022c77a81d700d63bbc0098eeb011201546f1804119ea00fc07980c703921a2c34782e105ce1a5c3658ee3007636142a182cb18623bb2020cfc101f500ee0eb80551bc601140da803b16ba0d7415b80411dc5022e0eb806b1dde3bc40098eeb011201546f180450bba0bbc0458d85008603b40da803b03ba07245fd8ee900c60e94552917504b21b1c1ae8ee2839301740e441dd8116361401d806b1dde3bc45fd81b382ea3ba2045c06b1de204340d983ff01163bb42428ca683670bbc0eb806b1dde004c775808900aa378c0d98cf500ba00fc07981c9a036031a0d9c06b1dde3bc408685431dda12142338423096903ee03584e11ddd022e77783ff08024444774406b9de204340358deb1dd2173428d8cf480d73bc407d80551bc6011408685f919ea00fc07980730d161a5c0358485096a115423385b280d7011402a8de31de217e467a803f01e601cc349870b0d121af4358868d00263bac6f58ee908ea018c0448eed00763614029808b1c4e045c0ea815f0e2e01ac0f78e5b0732434a045cef1007636140298eed1bd63ba402280551bc617e467a803f01e601cc34486930e161a340f881d700d7022c0098eeb08ea0e9437883e700c60224086871705b60b840738ee309263bd413085e71dba01ac251403b80aa378c0da803a81f70ffc0098eeb1bd63ba41d2847500c601546f18045021a10842128eed19ea3bcc07d803f00e6093c34486c10de21ac41f38d5103ae207c76e894d03de07c472d8e27023206bc8698bb1071a057a0c5c00b021a18543078ee319da3bd2078cd310a6102de284845280d71154910401380d601546f18045002636142f88ee9016e3bb401d80f1036a06cc7428e5b1fae33d46a1832d0d12062c7138335075d062e0928f6e816f16ec0354013875201ac02a8de3008a04342328053016e06b40ee8cf5007e004c1ff84211dda03dc039868b0d5a062c1ef84d50a7605020c5c10d08ca48c43b28011031601ac2f88ef300a6043423280b7091612347788b991aa2166c3a7418b80d6004c086846524621d94008804500aa378c0ee8cf5007e0ffc2108eed01ee01cc3448053016e0ea48ff844d173206640e44013821a11940098eed090212d2009c10d08ca48c402980b707520f643ef856f09aa01546f181dd19ea) (ReplayFast.packedGroup 6 0x5a42988d5d1b5e2a1c29f81771b5a32a427381de830302a40358181032a0edc22883b50ee619dc1678310832b020415289e90ef2214a0c0c081089e260c152885303263252054c06b0302066c26c80a90336281c0ca800d2376066c5039325159629aa0cac19b039610ec8658a6a8303210c1c888228153072c66581eb0da901ae33b80a9062a01ac054818101662d54044918310ee413c43f4181810a02248d288ba815301ac0598195015221641c98391101a4a9441840a9816602a40c080b30356127414f41ab810a02240438e751cc20b2c4308e651cf6184473c41958d2a083c8b24181810a021c40a9187001a1f1a054c4d90112021c8c1830e80d719dc03581ab032a0664054819b01660c4c18840a9815202bc0c085d30bb20a8c4a68590835706ac18ac2e310920e4441342e3810a02248d241ab80d619dc0578197035606040f241ab8cee02cc18880850112021c8c188d70a2a22ea035c677016601ac18881ab076e113c22880e3006a0ed480c8773059f460c42c823b872620320d5c31103360c4a035c06b1eea02bc22280b3047606ac41d829f8722206a11dc0b305c6065c00841ab8112020c22e406b8cee020418a81ab015202bc05984d90326065c152870300d60b8c0c087928357020418a8bab1eea19dc34a81c1015e02cc04383a906560b4416785911f8e06ac225829f01ca12342b1823b115209ac77e8e130b0e150479542cf815202cc16789a1032a111c1cf8fc88657070405782a30596174401c8faf0256190c32a86530cd21c1218ac67701660214044808706220c548c188d71062461c8bd87e1144e232a18ac19b19010c4e8c18859072220c2188c089010e220c187d1b110fd0c3670481488607022404391b0829300343f340d9a30e20d2018c56f100617fc01880d91c3e43fc18692fb0e51036618180d701b200c40a6856f061e1f2c47181490c922882187c527029a4bec50f87288607035c2ff88f9006217fc401856f1c3e43fc18683030e510c3641087df0dfa178a181c5ff09ea3ea457f41238c7a133426484cb05c611fc317803881b34bfc97d80311006035c2b788e30e52286c324852d17c500c601890bd01b104260068a7681b33ee449240319006053406b865b01b2042409189f306f6244c01884f903fa29641d189e11f49048e325814d01b215bc32d926919ce05247d484f902464992084c39115aa3eec48f40d989de16bc2d280d925fe042206cd2ff1006035c61d8c3f0a5a28ba06bc64701ae0c540a640d7801a405c67785a50b5e036406b830d02920c0a186cead163d036680b85af0b4a035c55a81491561035e006865b1542162c7568894811f023c04880d701b21812183c9b503f62e9a177c3a705350ba65ba82e905510bb67eb807f01fe073a174c3a903c90b9e84182d885c700dc167c56b059d0b4e047829e859f0a8c14f42a980723054886429f8baa23242ec42998072494c0a84295a0d6240a12ccd2306a20962149cf3307423a62147c6330055099e1bf87b284c30344843425999a2060c710405387ba014c16c425192063fd448f4055920201544c4813912ed093e4fc871c84970034558422f85a64ac41424121806605140908346842315240fa81cf0126117a106c5af18e507ce02c850083db15742ea87f50aca0caa0efc00d06ed07761b9800d03b7089c01341d984960dc20e9c44301e246b20e4c49301e103b60768d5a8387075c1ae4143805a050a0d9cd6725c906c62b38266834f00cc2764191836213a20c5d26d06e906262b483108303158c1d94175975624320b9c7c506e619542ae92e31756462c05187bf0ada0d641d4877082c31f141208b0f063226f48328d5682a715740f286fd05ee4bca0a0c5730a9e0dba09bc3730f7d04661688bab060d043633a85270e96170a081c31309110406116834281fb22b41d18bd881f705cc68940f793fa137c50b40f58e5e0cfa04ec09d13f903be27d91b712b903b6039892281cf26a414d40c786e63412058c70922f9029e26491b4814701642be408b86fa299201dc3531ebe344c7b28da51e3e0004207803a80e701cc0c4808b077a13241e783c303be0f4460a849b001a24e40638d870835022e039849b0116110c05380a31862352a045c677001a01cc24d818901da239407380ef078e014c2348665095e33dc2f6826310061f0c320808b0a4e02c2077c0e701de00dc31a40ef80e603b424d80f5119e062432e80d3147a03ba07ac0ed0312197440384ab094e0f7401b84cf01df03c41ba40e781da0624039865d100e126c25e80ef04a203d425586e301ce0dd207ac469119e1a1c081828481df12f40108059009a37f2076c00d00e610fc3e480c702b200843ee8a13070d028e0c484430146239423482a9095d039e47280730936106a06fcd510529031e0ac8189088610fc3ee8c150709029e0c4844301462d9447282ab0c3e029c28740b1a35a46a2051c44303221d6c33d85d703e606842fb850f095e2e2204ec2ed166d022e639867113b2316c5eb899d25ed01ce04e8189011601cc06380b30162028c28b80f0818f0c640398493094e189a051c5230c82443451e409d8632027421f809111720b6416880b1054200e204ec43f0066007c4fb407380e64bac936851d099e022c0588506811723942348665091212ba039c571001a))))) (q (q (q (ReplayFast.packedGroup 6 0x50663383930282162c5964141831608a463383930302191c02c866120d6050456b418b86fe319a0c0c00d0b16296a0a6d01718cd05069718c67000e16d43e282d7001d04ce2ae818a8233153c2b941018b62050207ac22b15d102c633b8b2c800f02c433b80068163001c07a8bcb0162003453c89a525d207e41e4800f09ea3ea42c58ae881eb319c05880f507924bb207ac64701ea04048dc89b882034ba42c5883e81eb00342c5839314b502c62c5823b029a2c9a003c00701622de41c88bc881632edc0068aad000e02c41c88998816303d40588ab903f60e4c1c88ad714022dcc1d182ff04820dcc08c40f583f602c41c9839115ae03d4007822716c62b2448f40f5894216c40ff40b187260e4456b858b16f5001e0808007016200341c98a7881630e4c92f8135124d001e0808007001a296c5748b2d03f603d45958ab9074627d417f80b1051a177c594883914da2c9a058c383070e0c840c280b1067d03d60068a5b15d22cb40fd8ab913ea46241d1832105fe03d2080c007131a0e4c4d240078662162c00389d10caa093415e40078b16001c0ca8bca800f092c2c58c6502020cc40fd82bf23120e5c1ca8385070606141468195117e322c2f085c5036e060431485570ab204ec09983090bd2001a15fc195148d0af61978366849700342c58abf032b1954198838525120dcc1b34101801a040455c8a7882030404125829f032a1d4a14fd3231751092e0ca87531786249c1e4824a82034af460981010b622ea45e58227001d0a760fd92f7081a1522126c37313a1092e05f800e8487298c11ec393163508ee1a9814d138a003443a8aae8467160406b420d8b4608320a9d26112b9032e3b280cb02a60802035c06b235d02ae6c580ab157a36520edcf891f2e142c73f40539412014a0c5c24d059905d694d90c482c300640b040cb80322c3c18c82412562032a00cc175003236446c38839161e0c64120829d05b2062c328823283171214588884e82eb18fc4cd40198032266a09fd2eb0315006611e8175047a18fc33b8ae506320904039823b027e141416c81db109e004c00c8bc119823cea11ec63f150a157c3b2894110b908ee1e7922c841701cc07681590872361c29941db8dce3fbc5798384827f0c6c8fb40d781ae30ec0068ab11592255a06bc13f18d20f240078bbb01ae30841ce895681af092c09f8c6901ae025c4e381db187604f48fe81db187613c44ab41db827e0f3c634413f827e076c2c58c7283b7255c0ed8c3b001a2b2455841ff892e185a0edc13f001a15bc455837303b504fe5dd8393163d035e12580d718e228ec09f8c69041631cc0ff8b1f257a16c4007822712ae1df461d41ff827e31a47568a3a81af19dc09f8c691476035c639413f83fe255c51d867718e204fc5dd41ff98e600340ff8ab08473162c01841ff8b1608ac58f41f98cee2ed42c587948397075c17081c30d96072a0fbc19b0dbe1eba0f6c81704720c7202cc22900b1001e003902e83bf001c59741cb800e1a9a094c007203d0146667895c8077156c519865725ca359c1dd803b00160f3460f91f319de156c20b8fdb0252362201dc55b1466380c2ad865707de164c41b803b25c6364a01dce030b260f1420a841708320a1c01280510a1a00ea094c129178a0e3c4ae41ab840a0bc20cac1f903f6249a0c0d33717950526147885c81b30aec15f8ec08157362c37682bd1d89026e00381d5022e28e437a86b30d6a1a5c364809b060207fa054cf690b0a3d3204cd1e3213d02267df8c4c810f176c7054085833600ac055855d014609341854083953e260404c89e6800f001c2c587fd0726210a040c2a505ee07b202cccef0485001e040873b001a1f1c0418059026a001a040d17f00b301643b780850ec2020433b91bf0f2102160438059010a022405491a50f0502a68bf8087010a02248d28848810f210c8bf808700b2022404180a90ae21ddc06c845b0f21036633b8080815301643b583910edd021e0408089010e19dc054885523622162054c08100b219dc054830322fe1e32054c059151d020642f80590f2e021404181b903ee1d7202cc05901b2016404088110152380441a40a980b20c32040c0590292016405487bb00b202040428089010e060446e917b119a025c44485151186460c4168afd11c1060602c8e09106a136406cc2e3118502a602c8085010e036415b802b00b2437c75682292316233202cc18100b202a41718393100102a611e80a880b302a470080a900b200ac1ab81810cee06543d491830f69065633b8083010e0b0c11d418180b202a401582e310920d5c41d867723062162054c059001a06540c080a8832b205470487c6830319dc1c88831060a130c39a40a98f420e443ce406b98b2037a02cc05901520c5202cc0a900d6060433b8195035612b402c41ab8cee06540428083010e038c0c98d65054a4bf202cc06b0152060433b8195010a020c04380591aca35bc43086731ae10166319819700d602a40c081ab14ea016402b8269239d06ae33b8461032b02040448083010e11a46c78a0710420a740c980cd084e36c47e281aa8303060403581951d7e01ac0418089140e021c6c78193054a02a433b81ca832b06040ca41cb810602240438d8f23b214dc6d881ab8ce636ba0cac06b140e02a40cb81930112020c50386d11af2) (ReplayFast.packedGroup 6 0x3e458c41d381f2285a0e5c0f9168506ee07c89ac836f03e451f41b381f2279a0d5c0f91301069e07c89cc833f03e44ca419d81f222720a9c0f902a506562d3800e83172e6400341818992001a07cd2ed1ae608e466340cb81f2072a040c0cb0101053632189e903ca3e540f282a51461051e85092e51ca217cc16482570c4d048e26484cb0c7a0b4c091413f8992084a099c3bd0e7901c60c98197016649ec1738070824b140c45c410d8a3a001a084cccb000d02160428132815b31b463a8109024a051c084883918aa202c0ec8ba90c021b744a781fd021a025c056813e828f162c62e413f983237ec0034125821220e45d4800d001e180436e894f09ee07f48e2810d1c02001a086c155086e29fa084c2410212043434c82730c6e3352086c3c902120404086850511be099a086c10107820f241fc800f079e0dcc25985a904ea2e1a084c3c905b2011c0848373051504261e4800f079e0dfc61a8bd9073a2572080c80b066207b48f940f596ce2ea206dc4e5190502fe870829a815b20b445e40a7814e2efc33b80b0814f003453b80db177202b400785b1014e4af450540a7815a003c25080db177216c40068a77014e2e6c30e876305fe08a48e789a3017e2492056c0a717360f0c5d4800d01ea29da053c10901b62ee40538bbd0202003c0568ba901eb2b2449240ad893a02c427d8227015a2b9c92f81312386001c492817f1fb1029e24e80b10aa617844e7933f24ce001c2d1800f01ae029c57389250c9e274c08640db816203d45cd800d14ee036c4228125134604fc41c813715ce0e6c0158b4a827f02c433b8bbf177a178409f80d6821b04345d4413f9bf6001c2aa864d153219d41468527153638a42158b4b083e1472092c0b10cee2efc07a8b9b001a29dc09280d70882003c1e4829e824b02c4422813715ce498449240f5801a29dc06d80f513464c8c09f40f5816219dc5df8bbd0bc21f1442280970056282c5a582b305220d341b9813707c5036e08481251346036c07a8c4f027f0f3c5d44125816203d41e2800f0cee2efc09283570942298c2a284f712490496092810881eb2e6c0068a7701ea268c8c58229016219dc5df813f093a051c1a28b4b026207dc5318210827f2c848358b4a824b051c5a540f5a31608a40068a77068a04d449240b199e62f02056c4fb24d6089c573925f23ea298a053c00d14ee089c94a8ba909d624942528139246e001a044c37b035501ae1bd8ba3040a3a7a033d2af122d018e3fc8483096d01662828a92808308d41208247214217cc40283a91fc627dc044403b800e00ec02c80410aba018c2e9806f0cf1018e03183bb00b21574051918b00ce01bc2fb9115042e27dc5d582ac80cf018c1dd80410aba028c8c592e30f8a266c51e89f706b2377407082fb00ce196410d894880cf4b8c2ae80a30f8a28f43ab836280c71f1402c80a700c615740518a8d09b601ac078406380b2029c2ae80630a3a462c28f821b0082196402c8033014e018c28e855d014604fc28f8067024a0d8a033c55d114e266c037856c80c71574436800f00b2462c033827100c62e1a033c55d0146016405380ad00ce476c2b28e0680cf01ac02c806f00cd02b602c855d0ba601bc2ae80a310da003c2598b87136601fa035c4470489019e97191af222a148c3cd819f1366143a02cc55d0146462c97183bf08861f440dd82f9042e28f401c8a19235a069c0d18493129a019c056879e8077001c01d88390aba028c035805907821f144fb8805008219e2035c55d0146462c1df84430d221f144fb40598aba4b8c05391c7235e147429181ef136617f201dc0070aba028c8c592e3077600ec3e2899b0e7e0164035859b22aa098c4fb921880d701042f9867880b328f40068229082e106403585890b1e305410c838f00b101ae51e915500d6165460a889280d7455414489f72435010605880410aba028c3e2800d231608a41dd89f700b30a5448f4041a5c6157405187c5147a2eac33b918b01620f1439f83bb13ee05cc020805906b2194c0d9821b178a01aa02cc55d01461f149718a3d01620eec4fb867702e6067402c876881634b8c2ae80a30f8a28f45d58677001e02c4369819d10da12cc5468b8700fe03444d992eb1bb902c6971855d01461f1451e86770ca63f6c650800f2316074c6d3917109660fb2035cccf0c36081202cc4470892157433b92e301461f1451e857f0da62eac02c8c5900d615941948fc90c121e6c05c89f701c20bec0b9816d000237b43b38ca3058d01ae2bf855d00d617544538773112501662bf86770aba028c8c5800f10da12cc5c3807f04e215940354007976e00340038aac80630dcc1139253004d001e1c9895300b207f400380310ea602c205dc5ab001d001e4a980f50062001c00784fb159230da003c23d01ea001c92980bb00620ffc0ee84fe81eb08f494a80308177016405d8007012e0e4c4a98059006202c458081fd0486219205dc39313e901661c880310caa0dcc6828b688063001c02c8c67029a200c05d82b7026600c407a40bb8062053407a80bb0062319c4018059000e04cc520403198ce00c40a6c58b18cd02ee05d8c6682832c8400c405980b2200c633405998ce162c02c814118fe00c46334141829a319c67780590b5e03d65938393178501660068c67028229e40c5805901e9)) (q (ReplayFast.packedGroup 6 0x1441a4805901f10146020824d082a0f2c02d87ff00820d2407c8421082a01441e184b922ba48ac1dc83cb0846016c24a800b045600341228113069e01946a484e9028a06c412f824b050a3ab445c81b680cb002c0d391e7036e4c9c0f2841d130610b2028c05b0906121c2cd826500820d2407c805100b30c0c12640518772038c02c816709ce015c7e0805b0906121c2cd800b04be2a4c02840599f820b0c02d8483090e166c071800b00b201941e5816d05ba3fbc12f8d4880cb010402d84b304be0f440c8405988421412020c08900b2024c020801f009a015c03280d301c605bc161850504060b72032c04107aa03e41e8802300b2022402d889f096a453c487800d092a01940c0810d0856020c22c82cc80830104049842c80830274044889f229e016c73e87ff00b2213c0068495012a03e497280410486024c02c806a812b00342b78e1f21fe2a34850810d03ca094c04a409d8126003402d83cf08c203e485081e50aa615dc2168073067e0272028c2c3040a0dec17884e700a1024e02d80890b82024c07b800b077a307c13286571cfa29142cd88730bf612bc0b2836c81ef099432b800b1cfa369c43d8e1f1801024e1328e7d01f90166044805b00b2008c1e8814b128204a407b8265012504a63e4832b100a066c30d40f780b2250402d90a1005603da07ec59b0c4633da07bc05900b642840f28941001a03da02cc00b0112003402d809304c6099412f80fd0c7601641d490a103ca04fc157838301ef0a9c07c855303da224407b40fd80b6024c12f8089001639f402c861f075a165a049ce7d12da016a044c05b001610841e584150112352412f896c81130f241e1809300b60f2c20a87ff001a03e425483b90842108c24a800b00ca09541a787c9069633e412f8039023a0224161406580ca42840f280958aa615dc99382cc8127108c02d831901260a14145826506f5024e02d83cb082a1ffc1e480f907721084211800b045222e41188d4904aa04741618205241a0bc40f2834b06f5020e1f082390366479c0d5405b868e020c0498335079e0d240b083350432074c02d849523ce06ea049c083068e0f2404982bd001a03e42a881f91122074a049c00d068e0f2407c82bd0aa208341e584210016024c4278095086a15da04ac2ff063203f2049cd490462093409f82a32665020e1a382bd092a0e4c0068135084610841e583c901f208342a88083012a117c2bb809304524ca41264095878608aa041c0f90aa20f0c24a800b0106352407c85510aee027412e8c0305fe130c161408381f215dc166845f010608b40ff8291049e02542a483a3072e0e542958128826b00341a38335079e0d2402d816106a2084c11c823b026a06f21a8c347066a0d2402d8161057a02ec24a81a723ce0a7a0b0cbab02c10d3e078810c868f0cfc1a34349879230321a3c347069219dc591434980164a5427d867709660f3c0ee4347868e168c06b4347868e0cfc1a483c9252a2c721a4c347067e183405d84b3079e4a545984347867e183400584fb01760c0c25983cf03ba2cc21a1c18109d10cfe1c980a6866b0af40ca80f8865f0c547af432d83d6452a195c48100c901de1ff807680f30ffc03c426787fe099a18ec3ff07cd003e201800e863710040074315880a003a189c409001d0c46208800e861f102c007430d881a003a185c407001d0c26250800e860f103c00743058826003a181c5b1001d0c062848450800f147c00342fb8a42001a172c523000d0b8e292800685a710ec00341a18342001a167c449000d068e0d180068337066c003421f89a2001a038c08d00e105d695381748243197409041738cee05ca10ec21d043d036e1d580da854f19dc15342bfa686127a15dd19105790ae636692dc837b08e41098219057e06f206cc2bb01b2363415c8d9681b303643e9424f83fe07ec0e941f7849e003a0f6c1ed03ee0e340fc42bb9d82360415d8ec6826b04d416142cd847208b411d42b3801a01ca14ec499001d03be19c83f6816305840f280f9027e090c2a980ef0162003a121c52712720aca077c1e502c203e403982e50aa603bc14e824281df13ac33f80ee853b132468183b90692141a129c1e502c203e4995920c816302c40d3829d0ae5090e0f28007045602c49258393051a17b4125407382c2079407c813f00e614c40ac8243109e483411483190aa6189c58382d084871994129413f82c20b9409f80b3048601cc29881590cca0b9c0994243827e0a5412141998332001a121c1f9048641ac21e8ff4852b0e44123423d872608f209fc0a7027e0e4c125413f83ca058407c855303ca08ac0588391048e0cc409f800705660a54925872d0a250586153816085970a9c33c42c99bca001a163c839057903e607c8c6e80d703e4035408381f2020a028c0f900a1022e07c808a858703e44ae42bf81f20c1a04ec0f9013903de07c80f681fb03e407e42bd81f231ca159c0f919810ab607c89de853f03e43c5429b81f21d4214ac0f911b50a4607c87b884cf03e42dc425781f23102126c0f918f1092e07c8b24848f03e45b8424581f22ada121c0f916a5090607c8c1a847b03e4585423b81f228b211cc0f9153d08ae07c8c26843303e45d3421381f226d2108c0f913b507fe07c897483f303e454141f781f229ba0f6c0f914c9079607c8c7683b3) (q (ReplayFast.packedGroup 6 0x6401181991aaa02442be4023812e0274042801903020f040114091810a00641e080850032025c0c0808d054e0274048857b013e0334019819903160b94011848b2196071c56680d11bba036421640cd810a006404b8181011a3622048c085012e0604066808d811a0242066c085028a362400c40c9834e2ae41264097852a027400c80850a52025c11581a703f615241e4829c813b00641e780848033006407c81b7001a027200cc019052a029a058cfe3012902b62828342814b022c1fe4099a29a3d7204ac181021902060c0808081170384806408781761f62042c679001a0914043839101160214123408b84ae4c8c0d34087801a07e40648ba8810303b4011407386062daa020c4e3037e0104086406f862a37146f7406380c612ca027c04f061e003c686404f865e344a011c2e51596001a00cc00d00e6008c12280190c820e140c281a704ae4b7c05340198032013c33c806f00e6008c0d3802301f207941228553010e02541c992f703f6458c293808b010102565d4829b23f9021e04380a6811705643db818505c5021e0f282450aa60e4c0fd80870a4e056417181850f6e095a043c1fb048a1524040813d057213ca040c1fb048a0adc0ce81d906624a9415c83a30706061409d82e1072e0a340dc86cf0b9101ce33c804f001a0202037c06f0cf2022c02782b280df022c037833107060a34011801901f2013c0f28073030a290c2f78455056e03d404a89b7033a021c8be81fb072e010c6628fd8812b1314039408b8cf201bc1988383051a01cc0c2804f03ca008c9978219001a091405880ef262e0902037c00d00dd021e4db92dd175101be039818500460914043806f0a524792043c04f0cf2020605880a680e7013c0f28679003203e46b68387051a020403980948103008c6b692a5048a0e14190834100df022c1c9829a809f19e49388023054a2df48c4833900de013c067812506323562027cb7d0bea49c42878be9009e260a037c2a50c420b42027c2a507060ce41c38821019e02947a182cf1829006600c800d04890066027801900de07946cd82c680330cf400c808701f901be19e80190e36026200cc0230032051c38d8080809f013c00c83cf00de2082027c33d009e079404c833102020aea04cc087048a026417b91890c76033204cc02301ee079407e80ad0132496c16140fd97520e4c0ec40878046091407b813d24be0d040e58099010e079207bc19f072606ea077c241027a084a04cc63106420262076c11f0e0204b40ad40e59c6a3d6c0bd81791a1a416c74d40dd866e085c1c140ad8ade16f426a8211055a02b40a981ca81b3060440486570ac60f545a782cf1a8103362ae814d1ffe0802064cac90585025e33c8085804649c40428096813f0b2c04bc00d01f2025c04ed1b30489024604882e4812f19e43068023053d0216042802a812b45ec217822a8047025407c809703ca154c011819b070a1904172842b11dd025e011819b16a9008e0118b55012e008c04a80f903ca4a9404e842f047a086204ec55311dd008e33c818500460274294809f0192484412040c9801a04fa04ec09d03ca027e5be85dd0c55027621791a4812f008c33c4095828219e2020c0411ea5024e0cd80930316001c04883b50c320aa2049c19b05f5008e059810324e20e041478023028609246b68a75032612ba011c381051e49c404980b302060254105815901da0ce47ba802314ea265c5a24095a4e202cc08180970fe211a40c984ab0df20732049c6770702032403940899bee27e46f7830f001e32d46f8810b09a5020e6998d2519b501ae0358ea71d5e0c3c672406b80d60c540078cea80d733841888eaa80a338d40b88e9a80833d742858e6a8037002c09b801b0016027c2ad865307820f541e482051b4e097c01c8643178a305409392e5029e09c43f5401b9072002c04f855b0ca6190c2ad8653079e0f0400592e51b26006c09580dc806301040188677069100c6020805900a22a54018405180820164028806b00b6194c7e0800b1cfa020c07280d301c6121c988816d10e61f6c02482551c3e065c23384a704121e9c8ee831f0111020e020805900a201ac02d800b010621cc3ed82551c3e119c33b8ac5039d022612a80ef03e602243b3408380820164028806b00b6194c005859d044219dc041408991b20c3c06c40838112020c321408987720ef4259408380722a4c0958bc509f608dc70f8467038d01ae02d80410ca6002c5e88e7d0a210166028805b00b210543ff805900b601040288421082a3f6c3298677078635ec107884f1f82002c12a813121b201ac24392992622166c4dd856710e61374137811f252a09cc1c286f3045e020a035c0590842010402d825500a2105432986770786083c1dc884f1f82002c86c806b0126158c04440938d463e82044d22b02623f6c6bd800b019a4c442cd89bb0ace21cc26e826f023e0b6460786f301070a04128406b80820164210929480b3016424280410cee251c29c40599cfa0814035805900c901ae0358fc102120d7c0418089061e3a942858e528113334c2858ce280d739f4020805909662e544a3805100d63d0c019811f03223f04032866d1d320c3c66f408399d20c3c754406b80b2251c5a883d3229e0432032c74506060b7a02cc6770081014602083cb07a219dc25940418082) (ReplayFast.packedGroup 6 0x1ec1a6402f8c1e160404b4021806e00bc010803e81630d540ef4023816e008c01b80b10b5902de00680b7068609b405b8023021602ec03d803701a60fd405280cf0a720b2404a80c10eda1da40ca8012818300dc019802f1b12462c6f040b78f8a43fc0698023021600dc07f8469016e030413e807b04ee131c1a640c181a600dc011810b21fe03fc23480b7004200bc0198b7501a6034403c80430c12017c15f834c80471f14060802301a6033c0c390ff03ee044408284610a7202541738037004200bc60a80cf01a200cc1c283831e860aac1584023818207dc05d80cf006605a4062818700b601ec01140c583ee0314058805b0045031601b802f0042017c60f8b4d06d90306069803707ea0292040c0810182347418d8d2c81830c1c18a8f7c8177043c08380d3006e0fd405281f6816308d437140a580aa144200cc173003100a601480188137053c00c4099826e006203dd295003101e67ed801880ef19a400c406d8cce006202fc65500310156329801880a313ec00c40438cde0062020c66d003100fe193828e802b0c9c0a4400b842a0062004c95b1e1a035a002c0090016005403e803f25364a9c70a8af32196001c320835b070a001201fc019002a002401f8043000900fe01f800b03360102002c00500c100fe01f800b001a0424020818b12f900fe74d803f002a002c0068005120614e40e881ef03e239ac71a811b00a201841bc818f0d821af435a82eb0d8e057c000832304ea3cd40e181af0681014600c80090086005201fc019002a002401f8043884a4a5201fc00b000a018401f8e6b033628aa01fc00500c20de401f8df101c605b471a811700be075c23580150016063c0d786c101960bac79a8275000100fe004801500f6002c002800d00860184028815102ae066c0c0803f0591014601a81a3181d010e00c82271c2216dc0cc821f031600fe24582e4802b0064004800b001a00144818d0d007a13ec0218353002a3d74020818b007e3a6c4be80f31eb2066c03c8e35123e1a2419286b106760d0201fc0150012002c01e8f5d0082062c02183531a1a00147b78e3500a237c401f833b205601da028c00d0589005600a90811d35005600c80410012022c021867706a6002c01e84fb1a1a3d7c002800d01e601e434486f10d62014435c93252112475488d8e351ec23d240ea815f002a096a028c3531be20dac78e8e3480870064004800b007a13ec00680051206010c030805102aa37c402a83930e0d01464d9819b014a0b02021c009001600f46868005001a3d74020818b058a05ac6f88e35007e078c6ed8076808308145158e9a807b00647ed866f0852089431c8c59021900260048f5b007a3d241858f5e807b27e400c8fdb001313fc01e80091e9243546f88005009e002c023804d09a63f5c6358d9f01d226cc74d8f35008606d47ae810908f63d6404d8e34807b006486a86771ebe002c00d80b11e92013c0238fd71166019474d400b8a520262004cfe3000a445c39b8f5c800b0144686800500123f8c048400980123a6c002800b00a20fcc07284ff040a4a6c2718041037e0cb4172400b80123a6c0f480511a1a00140b4803525360fd40484009801a0144686818302fa345c0048f5a800b01446868f5f0016001401e806d1c6a05ec20b8f5a80db0064953929b0dca226c32a80250ac2272201ec019001a01446868e9b02fa345c0368df11eb2089c08e897d02a9001600680511a1a10a40028e9b02fa345c004c5831be1001600c8f491ebe00142c08f610afe19dc19440058032014421484fb01763d247af800b1a1a00f42b783c504ce1c3c38a86f10d26001418e8009019a01d46cf80e901e648c474d88bd133605d436181c1025d001600c8f5f00a210a427d80bb007a15bc13387150d261c4435f83c5035a3d2468680c5018211ec23a80751eba3d4c002914d1f22063473540bb801a0144686820502aa3a6c0be8df0807b0144214800d1ebe002c686803d1c6a160c6f8817d1d364a6c95386e51136009406b403d803206b4028842909f60034686815d02ee0fcc74d81c5264a4a346cf845501d600f483c80cc80a304942128125022602ec02890d51be102ee0928425017613fc09240bb80323d6400681250252044c74d84fb003a011c6d981dd038e19dc09b82df062e02ec7af41298032047470884fb21b2033c3f941258032044c74d8f5b02f205fc71a8df1252a433a089c0191b7e07ac7ae8fd70cee3f6c1948c0880db01b40be8d17219e37c2081cc1505420e0a058d111016103f607e8019014e07ec33b924715221532080c10703ed03f600c82270a9503e61c9806881ef0dcc00c40c780322ea407a86550722031c5b0409f886e027a07acba901df0e4c58640ed8cee006206cc22d1496171c4fd40a5814a45340cd83850c820b92066c0eb00e9032618187cc815b066c1724091809e02447a7409f801a081416f81551bad02761c98b168037006c00c409780322f4c1c88393170a069459d409186223d22046c1bf040902163008189114102067bb8f8d062634a2011c25900c1006633c80850046058400c4023801a029c122809701220214056809d0046025c0468019010a04c41a2822925ca0f0415e918b010a079404082430ce1024604283c90031023601180c9036d008e00c80912316021404b8181011a)))) (q (q (ReplayFast.packedGroup 6 0x1468280d702c64b0a002c00f01ae029c076800109d6005c028801b03fa001400c860118ea17ac8e283911d462dbc102908105910066001805f000200648c583311abd001618485e5000a08dc13088971d45006e000801700a2035c076804b12b5005e053800300be005c1c88d05123d005e00180a700be07f400b8ac9072234145b0401781ae029c076800109d6003455a85e5238a0e4401d8a690c023a8c1029081012600aa007c00109d60034007805112aa30e49608aae801f000c00688a5004d000e0768002800f3dc47c0850b1ce1000e001816b02da038c09380e100021dec0368643005e158c3038b5b000605ac01a801f006605b40708001052e049c071877b00da190c01787a7134e156c00b80cf003616340038073001d001e001816b006a00043bd801f00660a5c6db91e9000e13ac02890d70569005e01a801f000600cc0708297019e1dec50780b51f3a204c00b402f800605ac01a801f006605b40708001052e01b4071812704d618244e480df0ed1006e0008003084a36ca007c04f012202a2001c0a7001e00bc972805501da000402c805d079e006c2738da7000638ec6fb827101f5017602e8059801e00bc972822901da00040068051078a1084002808b120a437c4898abb161900be06b80ed011600bc025c309010d00be000805101de03e41c98ac91225003e02c80a70726003c03380f4801f01640008051005e0034007804b0eaa0014000805125360fec840806f01da0ca47eb92bb0ce63452025c00100a203b411b400f80d23f04017800100a201a4025800500ea0004028800f1c763a840b884e7011101d60008e331d32139c0b88dee80d3003400080510eaa333a017c059000200bc02880a701ea0e4c033cac900d1016605380438726244a017c0ed005e12cc002829d06122e941c98b08805f015407680011a4e010c02e805901661fe4052802f17ee04cc273806704d249ea017c05d008600bc02cc00101da0f4403a807f00b206a418f913305e62d6a03ac3d1000203b406884e705da1a7402cc00d05120a2c12f89ee808703b400084eb001a01d402c8043018e2ad491189ca808703b402c800109d6010c053854d03f60e4c4c74059800a2e5403c807b0e8a016203dc30314563a8203ccb9505be016602c8ea080eb0c2410282df1d42003c1888e9919be011c3fc403f807e2f3a039c9091b9612ea02ec4ff0001010e00084eb00e603d201fc393166900be0768001001a08dc3aa91dc8007000402884b307e20012000c001008618e403d802f000a00fc03c80ed0846000c8a7816d05e20024294805d0d2a043202ec41501ae14a4086848108c202dc91582d500b9000e000802f000a108c04284d5008618e4076807b007e01e400680e1019e038c107860308aa1184233831f01e20adc2978155000647a41788903264623a2001c001008618e4086803f06d21dd40018c6300ea1a2c34b80a11b4235d429f8da2810b01ec017800500f202147b2805b01e90216000807b005e001401f807901da03d41e1805b21363a8429f8f68800301ec053802f000a01e4820803f00020a4c5f2830b149d000601780051f8200bc0028111015600fc000807901da010c31c894705fa02140b682f1019214a47b440ab81da029c045c393164500f607e897e805f01e406b802f229a01ec24a803f0002022c01e876d0b46004a01ec0ab008618ec03d807901da00f2045c0ab008618ec03d807901da3c0c01ec3831f3e00f420c90f905124c4c0d4403d80f601e47cf8495000203b4006928f085201f405b80df0c020be441085a1063e0a0a017c0ab008618ec31c807b092a01e4076803d083200bc086808b016202dc1c18f02816f3e7c43080de8163010c31c8007021a125401e807d0c7601ec01f80010026127430a85a306661db4169838303422ff479c408b80f2035a017c0ed00f2022c0588f4b1eca00bc7b340b181da01e4045803f0162150c74c82331d4502c62a18ea08117022c8ea40ab80f227e4055830d06363d3a055c07913f23d2c0078f648153134c68440a3899a132c370802a813f07dc04bc10709a500fe03d803f069902164a3914f09761204086403f80f6010c31d803f00f20e141c181e71f3e36fc989403fa53601e4953807b01da3f34021863b0c06041c57983850699005e05587668003010c31d86370f8a028c01f8a85012e0eec000885d0409000603d80430c7600fc04b80ed00f218dc4cd83c500ba00143e180010792028c0068017010a0bd42b28601085202e401d8377229a027c55583170a5202a200bc07b008618ec01f809701da01e431b899b078a017441587c5150a2ffc08a87c300020eec1e480a30afa003416b8383070a02f404f81a3229a392c0588c590602037c18b8016816300148d78e17055e143456382db15b62c4c3eb8a0d02f20784058409780f2010c31d803f01da0e1406080b7128e361c0f38096818301ec021863b007e01e43e18637133603b417a856512c102de03c80430c7600fc54286370146266c3e280ed016e02ec5ca8101040d02ee01586a110b902de03d80430c7600fc03c87c30c6e266c07680b701a606a44b040b780f6010c31d803f00f21f0c31b899b01da14e404b8833171a12ea04bc9f9008618dc2be800503ee09ec04b800f0025025e14980a680bb35ec443805c807f) (q (ReplayFast.packedGroup 5 0x1e00580ed000a134c011801d009a2f440088017008e0b6400683db0af20eb405d40058006002c48a8005001a006407680090002001c009801f00d6008416e825901ce1eb406d80bf00ca26ec0e4800b010214a41644021803e03b400583f1004a020401085290f5a0d0a012c00d0006002c8a68181068601842bc87ad0159007e001800b122a03b47f1801f07e24444010c00b012a14a47c98f8d060a34a200fc00500160bbc16e4013800e000c004800100162454002800d01da0ef41e8801f221e1fe4009802105ba0114607834c80431fdc181892d0726246200fc00707a203b4693800b077a00240008005003201ac288872b0072326c3a2806502322f12003c009003203b4031851101da12cc693800b077a251c8a7806307a200c423080391936025408f80068013000c0058915000a03b40fb89470966453c02d846104b202542948008800b03b40058005046e027a000c3c925ca0f04000400f801e0f2c1dc820524ba0054001834c801f0ee41e58003001a08140a2800f0531000604d8000803709dc000401980ee000200bc27f0001004613e800080170104000400783b6020c1898006800b00040208055040a494c94d92a7000a03b40058d1f002213a401484cb015e02cc549812304be3c6a008c00b001a08149298005038a052c0a28011002e0a6445c8cdc802f00440058055040a05140a5808d000a20e40069253000600dc1de8d4905d23232008c055040a002c0e2929b24a6347c953800501da181c54e83a7002d002e0028839001a00640058011264a25c200bc00100aa2f142cc88b908f10046953929b040a001400186e50032002c00b849115e620e40e680af24a601241ef8055000a003494d800301da00dc01a801113520e9c4108a9c802f000441c827d047e24441eb400b90724a9c102805501662fdc1d4800b04d207348e7927b00a6079c03888d30f4e086a005c00d24a6015c00b800b17210066102925325364a9c00280ed046e16fc08783c301662bcc0e6800d264a005c5c883c700174c9492980550016055a00bc00100aa09e411f88b924f6002e00a87a71789001600080f7000a4a6c865800b06860234084400b802e03b4102929b219608dc04b834d0056002c69a85290101005e002838b040a0f2c6a4800f80420d32002c0ed03ea000c0028ba9002e003c9564017813a2ea2007c75317510016001800d014e010c1c98ac914b1000e07b8001800a000c1328363000600141328001050e009400780ed0006003406a8165141e02648e088b907de009a007c00300be0d8c06187fa8003000421280050006003400e8099004d0016001805f01da) (ReplayFast.packedGroup 3 0xf2400180ed002a00fc01e80d907c100563098317263a1d12009c01914aa0a640a8822305a200aa004c001000e01f400b801107960f0c0058033005a326c6a4812122de0b62003c00107720f2c00680ed001649c400a8c0f16fe13a464d80dd16a2040c10e8a0f0509001600083b90796002c0078003122a0f0c00c80ed041e3f04018825900c249c400a8c0f0c6a2d4411184e9023e25e2000c00500023f040034001800a011c00d800b13f21fe400082ef0fc5001e0028011002e011c16c801d0036000c005801901da134c02680d101a6008c5e89113069a002400383c123160abc31a400980160ef4234899f181d))) (q (ReplayFast.packedGroup 2 0xc1a680070036005c008800500020ee41e5800b001e00341e4801901da00240478703098e305464d80391a922f443218131023e158c1c48efb002a00748f5803c8013000400384190036005c00883b90796003400c80ed0016002400984e9097e18f4320859d150a18044d580a3003b0014000800f001a) (q (ReplayFast.packedGroup 1 0x29c0018042800300340018001000e001409c8ba90726000409c8b0c800f000c26b4005801a029c002800307262962002d25f159200040018b0c8003) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34021 : (runProg 6 (evenMask 217) (s34021,get4 s34021 0) p34021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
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
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h43 h46 h48 h54 h58 h61 h63 h64 h76 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4339,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z5227,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1823,Z5695,Z1823,Z1823⟩,⟨(R Z2872 u127 127),(R Z7156 u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z194,Z4540,Z194,Z194⟩,⟨(R u84 Z1017 84),(R Z5349 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2007 71),Z5826,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3322,Z7396,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z362 71),(R Z4784 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,Z5456,Z1184,Z1184⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6818,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3665,Z7617,Z3665,Z3665⟩⟩,⟨⟨Z561,Z4950,Z561,Z561⟩,⟨Z1490,Z5574,Z1490,Z1490⟩,⟨Z2619,Z6952,Z2619,Z2619⟩,⟨(R (R Z4088 u43 43) u107 107),(R Z7830 u116 116),(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4386 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5253,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1855 98),(R (R Z5720 u43 43) u107 107),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u128 Z2913 128),(R Z7200 u116 116),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z271,Z4584,Z271,Z271⟩,⟨Z1054,(R (R Z5373 u43 43) u107 107),Z1054,Z1054⟩,⟨(R u48 Z2047 48),Z6717,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3382,(R (R Z7451 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),(R Z4824 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z5477 u43 43) u107 107),Z1235,Z1235⟩,⟨(R (R Z2345 u110 110) u125 125),Z6868,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3854,(R Z7651 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z641,(R Z4981 u96 96),Z641,Z641⟩,⟨(R u31 Z1614 31),(R Z5603 u96 96),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2665,(R Z6997 u28 28),Z2665,Z2665⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4434 u43 43) u96 96) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z5286,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1903,(R (R Z5759 u43 43) u107 107),Z1903,Z1903⟩,⟨(R u121 Z2963 121),Z7274,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4642,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5403,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),(R Z6746 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3445,Z7505,Z3445,Z3445⟩⟩,⟨⟨Z462,(R Z4853 u76 76),Z462,Z462⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5504,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2463 48),Z6890,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R Z4004 u76 76),Z7717,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨Z680,Z5018,Z680,Z680⟩,⟨(R u98 Z1746 98),(R (R (R Z5623 u43 43) u96 96) u107 107),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2735,Z7050,Z2735,Z2735⟩,Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4464 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),Z5323,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u98 Z1951 98),(R (R Z5791 u43 43) u107 107),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7338,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z330 71),Z4723,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5431 u96 96),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u98 Z2164 98),Z6786,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3524,Z7577,Z3524,Z3524⟩⟩,⟨⟨(R Z515 u43 43),(R Z4878 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1377,(R (R Z5542 u43 43) u107 107),Z1377,Z1377⟩,⟨(R u121 Z2542 121),Z6917,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4055,(R Z7762 u28 28),Z4055,Z4055⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z5199 u43 43) u107 107),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u98 Z1764 98),Z5664,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u63 Z2827 63),Z7081,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4350,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5237 u96 96),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1827,Z5700,Z1827,Z1827⟩,⟨(R Z2876 u127 127),(R Z7165 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4547,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5354 u43 43) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2016 71),Z5832,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,Z7420,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z366 71),(R Z4797 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1202,Z5461,Z1202,Z1202⟩,⟨Z2295,(R Z6841 u28 28),Z2295,Z2295⟩,⟨Z3689,Z7627,Z3689,Z3689⟩⟩,⟨⟨Z615,Z4956,Z615,Z615⟩,⟨(R (R Z1498 u94 94) u125 125),Z5584,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2651,Z6970,Z2651,Z2651⟩,⟨Z4102,(R Z7838 u116 116),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4392,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5263,Z864,Z864⟩,⟨(R Z1869 u116 116),Z5727,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2939 57),Z7220,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,(R (R Z4603 u43 43) u107 107),Z287,Z287⟩,⟨Z1064,Z5379,Z1064,Z1064⟩,⟨Z2062,Z6725,Z2062,Z2062⟩,⟨Z3388,Z7471,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4832 u76 76) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),Z5483,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6875,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨(R Z3976 u76 76),Z7677,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z650,(R Z4986 u96 96),Z650,Z650⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5608 u43 43) u96 96) u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2671,Z7018,Z2671,Z2671⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4439 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,Z5301,Z907,Z907⟩,⟨Z1914,Z5766,Z1914,Z1914⟩,⟨(R u57 Z3020 57),(R Z7288 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4680,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,Z5409,Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z6757,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3471,Z7518,Z3471,Z3471⟩⟩,⟨⟨Z483,(R Z4860 u76 76),Z483,Z483⟩,⟨Z1328,(R Z5511 u96 96),Z1328,Z1328⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z6896,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z7749 u28 28),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5025 u43 43) u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1752 98),(R Z5629 u96 96),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7056,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4264 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4482,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R (R Z5331 u43 43) u107 107),Z961,Z961⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5802 u43 43) u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 Z3104 128),Z7352,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z334,(R (R (R Z4742 u43 43) u76 76) u107 107),Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z5435 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6790,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3548,(R Z7590 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4892 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1391,(R (R Z5551 u43 43) u107 107),Z1391,Z1391⟩,⟨(R u121 Z2550 121),Z6925,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z4064,(R (R Z7766 u28 28) u116 116),Z4064,Z4064⟩⟩,⟨⟨(R u71 Z736 71),Z5208,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1790 u43 43),Z5670,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u63 Z2833 63),Z7114,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4363,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z5242 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,Z5709,Z1837,Z1837⟩,⟨Z2885,(R Z7172 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4566,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z5360,Z1032,Z1032⟩,⟨(R u71 Z2022 71),Z5857,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,(R Z7434 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z370 71),(R Z4803 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),Z5467,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6845 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3794,(R Z7633 u28 28),Z3794,Z3794⟩⟩,⟨⟨Z626,Z4962,Z626,Z626⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5590 u96 96),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2657,Z6978,Z2657,Z2657⟩,⟨Z4111,Z7845,Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4411,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),Z5271,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1893,Z5745,Z1893,Z1893⟩,⟨(R u57 Z2946 57),(R Z7238 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,(R (R Z4616 u43 43) u107 107),Z292,Z292⟩,⟨Z1073,(R (R Z5385 u43 43) u107 107),Z1073,Z1073⟩,⟨Z2075,Z6733,Z2075,Z2075⟩,⟨Z3422,Z7482,Z3422,Z3422⟩⟩,⟨⟨Z440,(R Z4838 u76 76),Z440,Z440⟩,⟨(R u121 Z1274 121),Z5494,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6880,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨(R Z3990 u76 76),(R Z7683 u116 116),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨Z654,Z4999,Z654,Z654⟩,⟨(R u65 Z1700 65),(R Z5613 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,Z7026,Z2678,Z2678⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4450 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,(R Z5314 u96 96),Z915,Z915⟩,⟨Z1922,Z5777,Z1922,Z1922⟩,⟨(R u57 Z3033 57),(R Z7297 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4700,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5420,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z6762 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3500,(R Z7530 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z487 u76 76),(R Z4866 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5518 u96 96),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u57 Z2509 57),Z6900,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4028 u76 76),(R Z7753 u28 28),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨Z705,Z5034,Z705,Z705⟩,⟨(R u98 Z1756 98),(R Z5641 u96 96),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2764,Z7064,Z2764,Z2764⟩,Z4274⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4506,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),(R Z5340 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),(R (R Z5808 u43 43) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z3228 63),(R Z7381 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4748 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z5441 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2255 48),Z6803,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3642,(R Z7594 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z547,(R Z4924 u96 96),Z547,Z547⟩,⟨Z1424,(R (R Z5557 u43 43) u107 107),Z1424,Z1424⟩,⟨Z2564,Z6931,Z2564,Z2564⟩,⟨(R Z4072 u96 96),(R Z7821 u116 116),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩,⟨⟨(R u71 Z749 71),Z5212,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R (R Z5676 u43 43) u107 107),Z1797,Z1797⟩,⟨Z2848,(R Z7132 u28 28),Z2848,Z2848⟩,Z4321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4374,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z5247,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1848 98),Z5714,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7195,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z267,Z4574,Z267,Z267⟩,⟨Z1049,Z5365,Z1049,Z1049⟩,⟨(R u48 Z2041 48),Z5866,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3375,(R Z7446 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),(R Z4810 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),Z5471,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,Z6864,Z2336,Z2336⟩,⟨Z3821,(R Z7645 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z632,Z4971,Z632,Z632⟩,⟨(R u31 Z1564 31),(R Z5598 u96 96),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2661 u116 116),Z6988,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4116,Z7850,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4422 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R (R Z5277 u43 43) u107 107),Z897,Z897⟩,⟨Z1898,(R (R Z5755 u43 43) u107 107),Z1898,Z1898⟩,⟨(R u121 Z2956 121),(R Z7254 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,Z4636,Z296,Z296⟩,⟨Z1077,Z5391,Z1077,Z1077⟩,⟨(R Z2080 u112 112),Z6742,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3428,Z7487,Z3428,Z3428⟩⟩,⟨⟨Z456,(R Z4845 u76 76),Z456,Z456⟩,⟨(R u121 Z1280 121),Z5499,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6886,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨(R (R Z3998 u76 76) u96 96),(R Z7694 u28 28),(R (R Z3998 u76 76) u96 96),(R (R Z3998 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5013,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1740 98),(R (R (R Z5619 u43 43) u96 96) u107 107),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2690 u20 20),Z7038,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4245⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4459 u96 96),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z942 u20 20),(R (R Z5318 u43 43) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),Z5783,(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7304,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4712,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5425,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z6772,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3517,Z7561,Z3517,Z3517⟩⟩,⟨⟨Z491,(R (R (R Z4872 u43 43) u76 76) u107 107),Z491,Z491⟩,⟨Z1369,Z5526,Z1369,Z1369⟩,⟨(R u57 Z2525 57),Z6906,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R Z4036 u76 76),(R (R Z7757 u28 28) u116 116),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩,⟨⟨(R u7 Z714 7),Z5052,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1760 98),(R Z5650 u96 96),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7075,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4284⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4524,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1007 84),(R Z5344 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1993 7),(R (R Z5814 u43 43) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R Z7390 u116 116),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4773 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5448,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 Z2261 48),Z6814,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3649,Z7613,Z3649,Z3649⟩⟩,⟨⟨Z553,Z4946,Z553,Z553⟩,⟨Z1447,Z5563,Z1447,Z1447⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),Z6940,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,⟨Z4080,(R Z7825 u116 116),Z4080,Z4080⟩⟩,⟨⟨(R u48 Z771 48),Z5218,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R Z1815 u107 107),Z5684,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2857,(R Z7136 u28 28),Z2857,Z2857⟩,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4345,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z806 u76 76) u112 112),Z5233,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1824,Z5696,Z1824,Z1824⟩,⟨(R Z2873 u127 127),(R Z7161 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4543,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5350 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2010 71),Z5828,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3323,(R Z7401 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4790 u43 43) u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,Z5458,Z1196,Z1196⟩,⟨(R (R Z2292 u76 76) u107 107),Z6822,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3666,Z7622,Z3666,Z3666⟩⟩,⟨⟨Z564,Z4952,Z564,Z564⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5575,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2620,Z6955,Z2620,Z2620⟩,⟨Z4091,Z7831,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4387 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5256,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1857 98),(R (R Z5721 u43 43) u107 107),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2914,Z7203,Z2914,Z2914⟩⟩,⟨⟨Z272,(R (R Z4590 u43 43) u107 107),Z272,Z272⟩,⟨Z1056,Z5374,Z1056,Z1056⟩,⟨Z2053,Z6719,Z2053,Z2053⟩,⟨Z3384,(R Z7452 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4828 u76 76) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R Z5478 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6870,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3866,Z7667,Z3866,Z3866⟩⟩,⟨⟨Z644,(R (R (R Z4982 u43 43) u96 96) u107 107),Z644,Z644⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5604 u96 96),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2667,(R Z6998 u28 28),Z2667,Z2667⟩,(R Z4204 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4435 u43 43) u96 96) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),Z5287,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1905,Z5762,Z1905,Z1905⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7276 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4643,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5404,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2091 57),Z6749,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3446,Z7508,Z3446,Z3446⟩⟩,⟨⟨Z472,(R Z4856 u76 76),Z472,Z472⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5506,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u48 Z2472 48),(R Z6891 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R Z4008 u76 76),Z7727,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨Z683,Z5019,Z683,Z683⟩,⟨(R u98 Z1749 98),(R Z5626 u96 96),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7051 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4260⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4474,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),Z5324,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1954,(R (R Z5792 u43 43) u107 107),Z1954,Z1954⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7342,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4734 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5432 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z6787,Z2166,Z2166⟩,⟨Z3545,(R Z7578 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z519 u43 43),(R Z4881 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1388 u95 95),Z5543,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2544 121),Z6919,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z4056,(R Z7763 u28 28),Z4056,Z4056⟩⟩,⟨⟨(R u7 Z723 7),Z5200,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z5667,Z1765,Z1765⟩,⟨Z2828,(R Z7097 u28 28),Z2828,Z2828⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4352,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z5238 u43 43) u96 96) u107 107),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1828,Z5702,Z1828,Z1828⟩,⟨(R Z2877 u127 127),Z7167,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4554 u43 43) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5355,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2018 71),Z5833,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,(R Z7421 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),(R Z4799 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),Z5462,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,(R Z6842 u28 28),Z2310,Z2310⟩,⟨Z3696,(R Z7628 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z620,(R (R Z4957 u43 43) u107 107),Z620,Z620⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5587 u96 96),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2652,(R Z6972 u28 28),Z2652,Z2652⟩,⟨Z4104,Z7841,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4400,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,Z5265,Z869,Z869⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7224,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,(R (R Z4604 u43 43) u107 107),Z288,Z288⟩,⟨Z1067,Z5380,Z1067,Z1067⟩,⟨Z2068,Z6727,Z2068,Z2068⟩,⟨Z3390,(R Z7472 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4833 u76 76) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5484,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6876 u116 116),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨(R Z3984 u76 76),(R Z7680 u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z651,(R Z4988 u96 96),Z651,Z651⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5609 u96 96),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2672,Z7021,Z2672,Z2672⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4440 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,Z5304,Z908,Z908⟩,⟨Z1919,Z5774,Z1919,Z1919⟩,⟨(R u57 Z3022 57),(R Z7292 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4683,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z5412,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3472,Z7519,Z3472,Z3472⟩⟩,⟨⟨Z484,(R Z4862 u76 76),Z484,Z484⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R Z5512 u43 43) u96 96) u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),Z6897,(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,⟨(R (R (R Z4016 u43 43) u76 76) u107 107),(R Z7750 u28 28),(R (R (R Z4016 u43 43) u76 76) u107 107),(R (R (R Z4016 u43 43) u76 76) u107 107)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5026 u43 43) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1753 98),(R Z5630 u96 96),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2757,(R Z7058 u28 28),Z2757,Z2757⟩,Z4266⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4484,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,Z5334,Z969,Z969⟩,⟨Z1977,(R (R Z5803 u43 43) u107 107),Z1977,Z1977⟩,⟨Z3107,(R Z7357 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z335 7),(R Z4745 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5437 u96 96),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2242,(R Z6791 u116 116),Z2242,Z2242⟩,⟨Z3550,(R Z7591 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4899 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1392 u95 95),(R (R Z5553 u43 43) u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2551 121),Z6926,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z4067,(R Z7767 u28 28),Z4067,Z4067⟩⟩,⟨⟨(R u71 Z740 71),(R Z5209 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1791 u43 43),(R (R Z5672 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u63 Z2836 63),(R Z7116 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4364,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z5243 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z5711,Z1838,Z1838⟩,⟨Z2888,Z7173,Z2888,Z2888⟩⟩,⟨⟨Z247,Z4567,Z247,Z247⟩,⟨Z1044,Z5361,Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z5858,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3359,Z7439,Z3359,Z3359⟩⟩,⟨⟨Z386,(R (R (R Z4804 u43 43) u76 76) u107 107),Z386,Z386⟩,⟨Z1212,Z5468,Z1212,Z1212⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6846 u28 28) u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3795,Z7636,Z3795,Z3795⟩⟩,⟨⟨Z628,Z4963,Z628,Z628⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5592 u96 96),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2658,Z6981,Z2658,Z2658⟩,⟨Z4112,(R Z7846 u116 116),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z5272,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1894,Z5748,Z1894,Z1894⟩,⟨(R u57 Z2947 57),(R Z7250 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,Z4626,Z293,Z293⟩,⟨Z1074,(R (R Z5386 u43 43) u107 107),Z1074,Z1074⟩,⟨(R Z2077 u112 112),Z6735,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3424,Z7483,Z3424,Z3424⟩⟩,⟨⟨Z446,(R (R (R Z4840 u43 43) u76 76) u107 107),Z446,Z446⟩,⟨(R u121 Z1276 121),Z5495,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6881 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨(R Z3992 u76 76),(R Z7690 u28 28),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨Z657,Z5000,Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5614 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z7031,Z2680,Z2680⟩,Z4240⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4452 u96 96),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z938 u20 20),Z5315,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,Z5779,Z1923,Z1923⟩,⟨(R u121 Z3046 121),Z7300,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4702,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),Z5421,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2131 u107 107),Z6764,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3501,Z7548,Z3501,Z3501⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4868 u43 43) u76 76) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1341,(R Z5519 u96 96),Z1341,Z1341⟩,⟨(R u57 Z2512 57),Z6901,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4030 u76 76),(R Z7754 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u7 Z707 7),Z5043,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1757 98),(R Z5644 u96 96),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7069,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4276⟩⟩,⟨⟨⟨Z163,Z4514,Z163,Z163⟩,⟨(R u84 Z1001 84),(R Z5341 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1987 7),(R (R Z5809 u43 43) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7382,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4749 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z5444,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2258,Z6806,Z2258,Z2258⟩,⟨Z3644,(R (R Z7595 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z548,Z4927,Z548,Z548⟩,⟨(R u84 Z1429 84),Z5560,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z6934,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,⟨Z4074,Z7822,Z4074,Z4074⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z5213 u43 43) u107 107),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1803,(R (R Z5677 u43 43) u107 107),Z1803,Z1803⟩,⟨Z2852,(R Z7133 u28 28),Z2852,Z2852⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4379,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1849,Z5715,Z1849,Z1849⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7196,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z268,Z4580,Z268,Z268⟩,⟨Z1050,Z5369,Z1050,Z1050⟩,⟨Z2042,Z5869,Z2042,Z2042⟩,⟨Z3376,(R Z7448 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R Z4811 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R (R Z5473 u43 43) u107 107),Z1224,Z1224⟩,⟨Z2339,Z6865,Z2339,Z2339⟩,⟨Z3823,(R Z7648 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z635,Z4973,Z635,Z635⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R (R Z5599 u43 43) u96 96) u107 107),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2662 u116 116),(R Z6990 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4192,(R Z7851 u116 116),Z4192,Z4192⟩⟩⟩,⟨⟨⟨Z35,(R Z4427 u96 96),Z35,Z35⟩,⟨Z899,(R (R Z5280 u43 43) u107 107),Z899,Z899⟩,⟨Z1899,(R (R Z5756 u43 43) u107 107),Z1899,Z1899⟩,⟨(R u121 Z2957 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z297,Z4639,Z297,Z297⟩,⟨Z1079,Z5393,Z1079,Z1079⟩,⟨(R Z2081 u112 112),Z6743,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3430,(R Z7488 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z457,(R Z4846 u76 76),Z457,Z457⟩,⟨Z1282,Z5500,Z1282,Z1282⟩,⟨(R (R Z2453 u107 107) u127 127),Z6887,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R (R Z3999 u76 76) u96 96),(R (R Z7695 u28 28) u116 116),(R (R Z3999 u76 76) u96 96),(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5015,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1741 98),(R (R (R Z5620 u43 43) u96 96) u107 107),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R Z2691 u20 20),Z7041,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4247⟩⟩,⟨⟨⟨Z88,(R Z4460 u96 96),Z88,Z88⟩,⟨Z943,Z5319,Z943,Z943⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5784,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z3071,(R Z7322 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),Z4714,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z5426,Z1129,Z1129⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6777 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3519,(R Z7564 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4873 u43 43) u76 76) u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1370,Z5528,Z1370,Z1370⟩,⟨(R u121 Z2535 121),Z6910,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4040 u76 76),(R Z7759 u28 28),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨(R u7 Z716 7),Z5054,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1761 98),Z5653,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R Z2771 u125 125),Z7076,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4292⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4532,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1008 84),(R Z5346 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z5823,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,Z7391,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z343 7),(R Z4774 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z5452,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2282,Z6815,Z2282,Z2282⟩,⟨Z3651,Z7614,Z3651,Z3651⟩⟩,⟨⟨Z555,Z4947,Z555,Z555⟩,⟨(R u31 Z1461 31),Z5564,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u98 Z2596 98),Z6942,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z4082,Z7826,Z4082,Z4082⟩⟩,⟨⟨(R u48 Z774 48),Z5219,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1816 u107 107),Z5685,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2858,Z7153,Z2858,Z2858⟩,(R (R Z4334 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4347,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5235 u96 96),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1825,Z5698,Z1825,Z1825⟩,⟨Z2874,Z7163,Z2874,Z2874⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4544,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5352,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2012 71),Z5829,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3325,(R Z7413 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z364 71),(R Z4793 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1197,Z5459,Z1197,Z1197⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6828,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3668,Z7624,Z3668,Z3668⟩⟩,⟨⟨Z599,(R Z4953 u96 96),Z599,Z599⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5578,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2623,(R Z6961 u28 28),Z2623,Z2623⟩,⟨Z4092,Z7834,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4388 u43 43) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R (R Z5259 u43 43) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1859 98),(R (R Z5722 u43 43) u107 107),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u128 Z2924 128),Z7204,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z285,(R (R Z4600 u43 43) u107 107),Z285,Z285⟩,⟨Z1058,Z5376,Z1058,Z1058⟩,⟨Z2057,Z6720,Z2057,Z2057⟩,⟨Z3385,Z7468,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4829 u43 43) u76 76) u96 96) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R Z5479 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2347 u125 125),(R Z6872 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3868,Z7668,Z3868,Z3868⟩⟩,⟨⟨Z646,(R Z4983 u96 96),Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z5605 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R (R Z6999 u28 28) u116 116),Z2668,Z2668⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4436 u43 43) u96 96) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z5288,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1909,Z5763,Z1909,Z1909⟩,⟨Z3018,(R Z7285 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),Z4644,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5405,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2093 57),Z6751,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3447,(R Z7512 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z473,(R Z4857 u76 76),Z473,Z473⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5509 u96 96),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z6894,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4010 u76 76),(R Z7728 u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨Z689,(R (R Z5023 u43 43) u107 107),Z689,Z689⟩,⟨(R u98 Z1750 98),(R Z5627 u96 96),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7053,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4262 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4478 u43 43) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),Z5325,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u98 Z1957 98),(R (R Z5793 u43 43) u107 107),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7348,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4736 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z5433 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z2171 98),Z6788,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3546,Z7581,Z3546,Z3546⟩⟩,⟨⟨Z531,(R Z4889 u76 76),Z531,Z531⟩,⟨(R Z1389 u95 95),Z5545,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2547 121),Z6920,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4058,(R (R Z7764 u28 28) u116 116),Z4058,Z4058⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5204,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1787 u43 43),Z5668,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u63 Z2830 63),(R Z7105 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4359,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R Z5239 u96 96),Z811,Z811⟩,⟨Z1835,Z5703,Z1835,Z1835⟩,⟨Z2878,(R Z7168 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4556 u43 43) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5357,Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z5854,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,(R Z7424 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4800 u76 76) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),(R (R Z5464 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2313,(R Z6843 u28 28),Z2313,Z2313⟩,⟨Z3756,(R Z7630 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z621,Z4958,Z621,Z621⟩,⟨(R u31 Z1554 31),(R Z5588 u96 96),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2655,Z6975,Z2655,Z2655⟩,⟨Z4107,Z7843,Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4404,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,Z5266,Z882,Z882⟩,⟨Z1877,Z5730,Z1877,Z1877⟩,⟨(R u57 Z2941 57),(R Z7225 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,(R (R Z4612 u43 43) u107 107),Z289,Z289⟩,⟨Z1070,(R (R Z5382 u43 43) u107 107),Z1070,Z1070⟩,⟨Z2069,Z6731,Z2069,Z2069⟩,⟨Z3413,Z7480,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4835 u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5485,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6878,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨(R Z3986 u76 76),Z7681,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩,⟨⟨Z652,(R Z4989 u96 96),Z652,Z652⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5611 u96 96),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2674,Z7023,Z2674,Z2674⟩,Z4215⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4446 u96 96),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z909,Z5305,Z909,Z909⟩,⟨Z1920,Z5775,Z1920,Z1920⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7294,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4687,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,Z5413,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6760,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3489,(R Z7527 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z485,(R Z4864 u76 76),Z485,Z485⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5515 u96 96),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z6898,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4020 u76 76),(R Z7751 u28 28),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5027 u43 43) u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1754 98),(R Z5639 u96 96),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2758,Z7061,Z2758,Z2758⟩,Z4268⟩⟩,⟨⟨⟨Z141,Z4490,Z141,Z141⟩,⟨(R u84 Z997 84),Z5336,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),(R (R Z5804 u43 43) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 Z3116 128),(R Z7358 u28 28),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4746 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z5438 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2253 48),Z6794,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3611,(R Z7592 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4921,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1393 u95 95),(R (R Z5555 u43 43) u107 107),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2556,Z6928,Z2556,Z2556⟩,⟨Z4068,(R (R Z7768 u28 28) u116 116),Z4068,Z4068⟩⟩,⟨⟨(R u71 Z742 71),Z5210,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1792,(R (R Z5674 u43 43) u107 107),Z1792,Z1792⟩,⟨(R u63 Z2839 63),Z7124,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4318 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4371 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5244 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1845 98),Z5712,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2897,Z7185,Z2897,Z2897⟩⟩,⟨⟨Z262,Z4568,Z262,Z262⟩,⟨Z1046,Z5363,Z1046,Z1046⟩,⟨Z2030,Z5860,Z2030,Z2030⟩,⟨Z3372,(R Z7442 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z387,(R Z4807 u76 76),Z387,Z387⟩,⟨(R u84 Z1215 84),Z5469,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6847 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3799,Z7639,Z3799,Z3799⟩⟩,⟨⟨Z629,Z4964,Z629,Z629⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5593 u96 96),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2659,(R Z6982 u28 28),Z2659,Z2659⟩,⟨Z4114,Z7847,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z5273,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1895,Z5750,Z1895,Z1895⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7252 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z294,Z4628,Z294,Z294⟩,⟨Z1075,(R (R Z5387 u43 43) u107 107),Z1075,Z1075⟩,⟨(R Z2078 u112 112),(R Z6738 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3425,(R Z7484 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z452,(R Z4841 u76 76),Z452,Z452⟩,⟨(R u121 Z1277 121),Z5496,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6884,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨(R Z3995 u76 76),(R Z7692 u28 28),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨Z663,Z5010,Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z5615 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,(R Z7032 u116 116),Z2683,Z2683⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4455 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z5316,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,Z5780,Z1924,Z1924⟩,⟨(R u121 Z3048 121),Z7301,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4704,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5422 u43 43) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2136,Z6766,Z2136,Z2136⟩,⟨Z3503,Z7549,Z3503,Z3503⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4870 u43 43) u76 76) u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u31 Z1358 31),Z5522,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u57 Z2518 57),Z6903,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4032 u76 76),(R Z7755 u28 28),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩,⟨⟨(R u7 Z710 7),Z5045,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1758 98),(R Z5645 u96 96),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7070,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4278 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4516,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1002 84),(R Z5342 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),(R (R Z5811 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7383,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4768 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z5445 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2259 48),(R Z6808 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3645,(R Z7596 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z550,Z4935,Z550,Z550⟩,⟨(R u84 Z1435 84),Z5561,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6936 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4076,Z7823,Z4076,Z4076⟩⟩,⟨⟨Z758,Z5214,Z758,Z758⟩,⟨(R Z1813 u107 107),(R (R Z5678 u43 43) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2854,(R Z7134 u28 28),Z2854,Z2854⟩,Z4323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R Z5249 u43 43) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,(R (R Z5717 u43 43) u107 107),Z1851,Z1851⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7198,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z269,Z4581,Z269,Z269⟩,⟨Z1051,Z5370,Z1051,Z1051⟩,⟨(R u48 Z2044 48),Z6713,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3378,(R Z7449 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4813 u76 76) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R (R Z5475 u43 43) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6866,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3824,(R Z7649 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z637,Z4975,Z637,Z637⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5600 u96 96),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2663 u116 116),(R Z6994 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4199,(R Z7852 u116 116),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4428 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),(R (R Z5282 u43 43) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1900,(R (R Z5757 u43 43) u107 107),Z1900,Z1900⟩,⟨(R u121 Z2961 121),(R Z7256 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z298,Z4640,Z298,Z298⟩,⟨Z1082,Z5394,Z1082,Z1082⟩,⟨(R Z2082 u112 112),Z6744,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3441,(R Z7491 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z459,(R Z4847 u76 76),Z459,Z459⟩,⟨Z1288,Z5501,Z1288,Z1288⟩,⟨(R u48 Z2459 48),Z6888,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R (R Z4000 u76 76) u96 96),(R Z7696 u28 28),(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5016,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1743 98),(R (R (R Z5621 u43 43) u96 96) u107 107),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2719,(R Z7043 u28 28),Z2719,Z2719⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4462 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),Z5321,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z5786,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨Z3079,Z7325,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z328 71),Z4715,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5428,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z6780,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3521,(R Z7568 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z493,(R (R (R Z4874 u43 43) u76 76) u107 107),Z493,Z493⟩,⟨Z1375,Z5530,Z1375,Z1375⟩,⟨(R u121 Z2538 121),Z6911,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R Z4043 u76 76),(R Z7760 u28 28),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5193,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u98 Z1762 98),(R (R Z5654 u43 43) u107 107),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2825,Z7078,Z2825,Z2825⟩,Z4296⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4536,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1010 84),(R Z5347 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1996 7),Z5824,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,Z7392,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4775 u43 43) u76 76) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1177 u95 95),Z5454,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6816 u116 116),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3661,Z7615,Z3661,Z3661⟩⟩,⟨⟨Z557,Z4948,Z557,Z557⟩,⟨Z1464,Z5572,Z1464,Z1464⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6943,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z4084,Z7827,Z4084,Z4084⟩⟩,⟨⟨(R u48 Z777 48),Z5220,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1817 u107 107),Z5693,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2863,Z7154,Z2863,Z2863⟩,(R (R Z4335 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4348,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5236 u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1826,Z5699,Z1826,Z1826⟩,⟨(R Z2875 u127 127),Z7164,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4546,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5353,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2013 71),Z5830,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3326,Z7416,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z365 71),(R Z4796 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1198,Z5460,Z1198,Z1198⟩,⟨(R (R Z2294 u76 76) u112 112),Z6835,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3670,Z7626,Z3670,Z3670⟩⟩,⟨⟨Z609,Z4954,Z609,Z609⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5582,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2632,Z6964,Z2632,Z2632⟩,⟨Z4100,Z7837,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4391,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z5262,Z859,Z859⟩,⟨Z1862,(R (R Z5723 u43 43) u107 107),Z1862,Z1862⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7217 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z286,(R (R Z4602 u43 43) u107 107),Z286,Z286⟩,⟨Z1060,Z5378,Z1060,Z1060⟩,⟨Z2059,Z6724,Z2059,Z2059⟩,⟨Z3386,Z7469,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4830 u76 76) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z5482,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,Z6874,Z2401,Z2401⟩,⟨(R Z3974 u76 76),Z7672,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z647,(R Z4985 u96 96),Z647,Z647⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5606 u96 96),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2669,Z7016,Z2669,Z2669⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4437 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),Z5290,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1911,Z5764,Z1911,Z1911⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7287,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4674,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5406,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2100 57),(R Z6754 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3469,Z7515,Z3469,Z3469⟩⟩,⟨⟨Z476,(R (R (R Z4859 u43 43) u76 76) u107 107),Z476,Z476⟩,⟨Z1322,(R Z5510 u96 96),Z1322,Z1322⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z6895,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4012 u76 76),Z7731,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5024 u43 43) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1751 98),(R Z5628 u96 96),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7055,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4480 u43 43) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R Z5327 u96 96),Z958,Z958⟩,⟨(R u98 Z1963 98),(R (R Z5794 u43 43) u107 107),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u128 Z3103 128),(R Z7351 u116 116),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4738 u76 76) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R (R Z5434 u43 43) u96 96) u107 107),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u98 Z2177 98),Z6789,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3547,Z7587,Z3547,Z3547⟩⟩,⟨⟨(R Z540 u76 76),(R Z4890 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1390 u95 95),Z5547,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 Z2548 121),(R Z6922 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4060,(R Z7765 u28 28),Z4060,Z4060⟩⟩,⟨⟨(R u71 Z733 71),Z5206,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,Z5669,Z1788,Z1788⟩,⟨Z2832,(R Z7108 u28 28),Z2832,Z2832⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4360,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z5241 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z5705,Z1836,Z1836⟩,⟨Z2884,(R Z7170 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4565,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1030,Z5359,Z1030,Z1030⟩,⟨(R u71 Z2021 71),Z5855,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,Z7428,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z369 71),(R Z4802 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),Z5465,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6844 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3793,Z7631,Z3793,Z3793⟩⟩,⟨⟨Z625,Z4960,Z625,Z625⟩,⟨(R u31 Z1556 31),(R (R (R Z5589 u43 43) u96 96) u107 107),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2656,Z6976,Z2656,Z2656⟩,⟨Z4108,(R Z7844 u116 116),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4408,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R (R Z5268 u43 43) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1879,Z5741,Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z7227,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,(R (R Z4614 u43 43) u107 107),Z290,Z290⟩,⟨Z1072,(R (R Z5384 u43 43) u107 107),Z1072,Z1072⟩,⟨Z2072,Z6732,Z2072,Z2072⟩,⟨Z3415,(R Z7481 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z436,(R (R Z4836 u76 76) u96 96),Z436,Z436⟩,⟨(R u121 Z1271 121),Z5486,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2415 63),(R Z6879 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R Z3988 u76 76),Z7682,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨Z653,(R (R Z4993 u43 43) u107 107),Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z5612 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,Z7024,Z2677,Z2677⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4448 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,Z5308,Z910,Z910⟩,⟨Z1921,Z5776,Z1921,Z1921⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7295,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4696,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z5419,Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6761,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3498,(R (R Z7529 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z486,(R Z4865 u76 76),Z486,Z486⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5516 u96 96),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2507,(R Z6899 u116 116),Z2507,Z2507⟩,⟨(R Z4027 u76 76),(R (R Z7752 u28 28) u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5032,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1755 98),(R Z5640 u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2761,Z7062,Z2761,Z2761⟩,Z4272⟩⟩,⟨⟨⟨Z156,Z4498,Z156,Z156⟩,⟨(R u84 Z998 84),Z5338,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1984 7),(R (R Z5805 u43 43) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7360 u28 28) u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4747 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5440 u96 96),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u48 Z2254 48),Z6795,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3613,(R Z7593 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z545 u107 107),Z4922,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1422 84),(R (R Z5556 u43 43) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2560,Z6929,Z2560,Z2560⟩,⟨(R Z4071 u96 96),Z7819,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩,⟨⟨(R u71 Z746 71),Z5211,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1794,(R (R Z5675 u43 43) u107 107),Z1794,Z1794⟩,⟨(R u63 Z2840 63),(R Z7130 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4320 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4372 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5245 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1846 98),Z5713,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7192 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z263,Z4570,Z263,Z263⟩,⟨Z1047,(R (R Z5364 u43 43) u107 107),Z1047,Z1047⟩,⟨(R u48 Z2032 48),Z5864,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3373,Z7443,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),(R Z4808 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),Z5470,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2334,Z6863,Z2334,Z2334⟩,⟨Z3800,Z7642,Z3800,Z3800⟩⟩,⟨⟨Z631,(R Z4966 u96 96),Z631,Z631⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5596 u96 96),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R Z2660 u116 116),Z6985,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4115,(R Z7849 u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4416,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z5275,Z895,Z895⟩,⟨Z1897,(R (R Z5753 u43 43) u107 107),Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R Z7253 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z295,Z4632,Z295,Z295⟩,⟨Z1076,(R (R Z5388 u43 43) u107 107),Z1076,Z1076⟩,⟨Z2079,Z6741,Z2079,Z2079⟩,⟨Z3427,(R Z7486 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z453,(R Z4843 u76 76),Z453,Z453⟩,⟨(R u121 Z1279 121),Z5497,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6885,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨(R Z3996 u76 76),(R Z7693 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5012 u43 43) u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1704 65),(R (R (R Z5617 u43 43) u96 96) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2689 u20 20),Z7037,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4244⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4456 u96 96),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z941 u20 20),Z5317,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1928,Z5781,Z1928,Z1928⟩,⟨(R u121 Z3059 121),Z7303,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4711,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5423,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2140,(R Z6769 u28 28),Z2140,Z2140⟩,⟨Z3505,Z7554,Z3505,Z3505⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4871 u43 43) u76 76) u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5523 u43 43) u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u57 Z2524 57),Z6905,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨(R Z4034 u76 76),(R Z7756 u28 28),(R Z4034 u76 76),(R Z4034 u76 76)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5049,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u98 Z1759 98),(R Z5648 u96 96),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7072 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4280 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4523,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1004 84),(R (R (R Z5343 u43 43) u96 96) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1992 7),(R (R Z5812 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7387,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4769 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5446,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2260 48),Z6812,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3647,Z7612,Z3647,Z3647⟩⟩,⟨⟨Z551,Z4937,Z551,Z551⟩,⟨(R (R Z1443 u76 76) u96 96),Z5562,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),Z6939,(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,⟨Z4079,Z7824,Z4079,Z4079⟩⟩,⟨⟨Z770,Z5216,Z770,Z770⟩,⟨Z1814,Z5683,Z1814,Z1814⟩,⟨Z2855,(R (R Z7135 u28 28) u116 116),Z2855,Z2855⟩,Z4329⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5250,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,(R (R Z5719 u43 43) u107 107),Z1853,Z1853⟩,⟨(R u128 Z2912 128),Z7199,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z270,Z4582,Z270,Z270⟩,⟨Z1053,Z5371,Z1053,Z1053⟩,⟨(R u48 Z2045 48),Z6714,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3380,(R Z7450 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4817 u43 43) u76 76) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u96 96),(R (R Z5476 u43 43) u107 107),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6867 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3825,(R (R Z7650 u28 28) u116 116),Z3825,Z3825⟩⟩,⟨⟨Z638,Z4976,Z638,Z638⟩,⟨(R u31 Z1574 31),(R Z5602 u96 96),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2664 u116 116),(R Z6996 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4430 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),(R (R Z5283 u43 43) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1902,(R (R Z5758 u43 43) u107 107),Z1902,Z1902⟩,⟨(R u121 Z2962 121),Z7273,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4641,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5395,Z1088,Z1088⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨Z3443,(R Z7502 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z460,(R Z4849 u76 76),Z460,Z460⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5503,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2461 48),Z6889,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R Z4002 u76 76),Z7714,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨Z679,Z5017,Z679,Z679⟩,⟨(R u98 Z1744 98),(R (R (R Z5622 u43 43) u96 96) u107 107),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2731,Z7049,Z2731,Z2731⟩,Z4253⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4463 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z5322,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R Z5790 u43 43) u107 107),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7331,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z329 71),Z4716,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5429,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z6783 u28 28),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3522,Z7571,Z3522,Z3522⟩⟩,⟨⟨Z514,(R Z4877 u76 76),Z514,Z514⟩,⟨Z1376,Z5540,Z1376,Z1376⟩,⟨(R u121 Z2541 121),(R Z6915 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4044 u76 76),(R (R Z7761 u28 28) u116 116),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R u7 Z720 7),Z5198,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1763 98),(R (R Z5663 u43 43) u107 107),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2826,Z7079,Z2826,Z2826⟩,Z4300⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4539,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1013 84),(R Z5348 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1997 7),Z5825,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,(R Z7393 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z361 71),(R Z4782 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R (R Z5455 u43 43) u107 107),Z1182,Z1182⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6817,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3663,(R Z7616 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z559,Z4949,Z559,Z559⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5573,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2613,(R Z6949 u28 28),Z2613,Z2613⟩,⟨(R (R Z4086 u43 43) u107 107),(R Z7828 u116 116),(R (R Z4086 u43 43) u107 107),(R (R Z4086 u43 43) u107 107)⟩⟩,⟨⟨Z779,(R Z5222 u96 96),Z779,Z779⟩,⟨Z1818,Z5694,Z1818,Z1818⟩,⟨Z2864,Z7155,Z2864,Z2864⟩,Z4338⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34021 ok34021)
