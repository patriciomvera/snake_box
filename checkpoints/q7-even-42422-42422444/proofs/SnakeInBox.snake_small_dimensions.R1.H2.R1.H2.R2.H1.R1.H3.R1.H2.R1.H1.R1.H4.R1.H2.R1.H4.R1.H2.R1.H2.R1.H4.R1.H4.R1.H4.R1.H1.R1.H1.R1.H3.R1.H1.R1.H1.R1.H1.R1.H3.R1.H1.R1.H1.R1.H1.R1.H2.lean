import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37875 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085067) (lf 7674755344256643710998) (lf 57349)) (node (lf 15235063971) (lf 954857684640120876) (lf 8781560015069509140550) (lf 15235063971)) (node (lf 48933166964805) (lf 1144026463994478656) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196222757368004680) (lf 7453205256490795139080) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1663115) (lf 1053944576715079738) (lf 8781505950983259668512) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 9150422829054728552500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968260748) (lf 8855473093253559795784) (lf 114362968260748) (lf 114362968260748)) (node (lf 16174948529) (lf 7969903241739952013320) (lf 16174948529) (lf 16174948529))) (node (node (lf 14027071633) (lf 15435874311) (lf 855775195645329446) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 9372026952319524274228) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48384216547396) (lf 9372026969911710318676) (lf 48384216547396) (lf 48384216547396)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 1080949679992520732) (lf 104465953521726) (lf 50031738740763)) (node (lf 35738356211743) (lf 1080989262411497526) (lf 35738356211743) (lf 35738356211743)) (node (lf 17047478478) (lf 9371999957110039068772) (lf 17047478478) (lf 17047478478)) (node (lf 3178821) (lf 7453250299084138692628) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138823) (lf 900818886352863243) (lf 828753601236353050) (lf 1138823)) (node (lf 12148056227) (lf 1144008871808335916) (lf 8781623070961850581072) (lf 12148056227)) (node (lf 48933703852041) (lf 15301640256) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857655943338) (lf 828753600028393480) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 112710479093893) (lf 126453166161984) (lf 7453232293481722200100) (lf 112710479093893)) (node (lf 8633913990596238000266) (lf 8855337974269622157364) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 1035940071327055948) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 17046683659) (lf 792726999885283370) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 5771886646) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 1080990361923141718) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 909828289194442764) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 8486403079600620503068) (lf 972888582535184458) (lf 18143888236557)) (node (lf 4362584112) (lf 1026922976333267002) (lf 4362584112) (lf 4362584112)) (node (lf 15772442819) (lf 5903588682303826657288) (lf 15772442819) (lf 15772442819)) (node (lf 3211601) (lf 828747003898052630) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 1080962875676033076) (lf 7674755346455666966554) (lf 2483134469)) (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1144046255204073536) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090855) (lf 792708305771692040) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 647199) (lf 13690830859) (lf 1071957877390688292) (lf 647199)) (node (lf 792728653582860428) (lf 9371900851529957670964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226540187664) (lf 8634112166567665778764) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 66528440295513) (lf 6272568601973985820684) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117110136348821) (lf 1117024658312331376) (lf 8191264189316566958122) (lf 117110136348821)) (node (lf 101716973625493) (lf 13690830902) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564360392) (lf 9150612001129799385178) (lf 14564360392) (lf 14564360392)) (node (lf 3244315) (lf 7969903243938975268876) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 1080949679992782876) (lf 999903577189679166) (lf 2214846491)) (node (lf 42336097181763) (lf 9371900854828492554298) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892455) (lf 7969660047360073564168) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 7969732112650693017622) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 126453166161974) (lf 7010555469509138186272) (lf 1368199)) (node (lf 11879620745) (lf 9150666019036560490540) (lf 11879620745) (lf 11879620745)) (node (lf 8634004080183119200394) (lf 1035937872303800392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 8191210127429340741640) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473613) (lf 125353654517846) (lf 828759099599880230) (lf 3288473613)) (node (lf 11879702695) (lf 128654940913716) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 128657088397396) (lf 5839167571) (lf 5839167571)) (node (lf 17114783983) (lf 8781343810401557757964) (lf 17114783983) (lf 17114783983))) (node (node (lf 10134634630) (lf 7822230220953321111580) (lf 7674755358550294872112) (lf 10134634630)) (node (lf 34088820293674) (lf 126450683002934) (lf 34088820293674) (lf 34088820293674)) (node (lf 120410684874907) (lf 128658296356966) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 7305604288900155785236) (lf 3195179) (lf 3195179))) (node (node (lf 10625612834976808796176) (lf 8855473069064303984668) (lf 8191327250706466537534) (lf 10625612834976808796176)) (node (lf 98530627489893313900199942) (lf 8855473085556978401338) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 8781325793804024987656) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 10470121500) (lf 936849887629803542) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 548869) (lf 1053936880133685292) (lf 8781559988681230073878) (lf 548869)) (node (lf 15235113123) (lf 1116987273641377836) (lf 8191327255104513048646) (lf 15235113123)) (node (lf 57729796874311) (lf 1035944469373550656) (lf 57729796874311) (lf 57729796874311)) (node (lf 58830516477995) (lf 6125057697579801018376) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 42333143932933) (lf 1116994971498381370) (lf 87967910101024) (lf 42333143932933)) (node (lf 96218878664867) (lf 12080119860) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 9371999941716876279880) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 7969930263337716285448) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 15704580202) (lf 8191246172719034187814) (lf 5570207763)) (node (lf 132503030849709) (lf 918836583665713206) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530389) (lf 1117012562409111638) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260675) (lf 7305676342096147333132) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897410068490) (lf 837755298369716252) (lf 114361557975108) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1117019159478976566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 8855491124144743727206) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 909828289731313684) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 98965106901044) (lf 765696606027989018) (lf 1204363)) (node (lf 125906229436579) (lf 9150503889449974857772) (lf 1071975465952804952) (lf 125906229436579)) (node (lf 114912455614601) (lf 16643981376) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856929895) (lf 7453232278088559411208) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7526974222789667537028) (lf 139647305891904) (lf 7969759141945038684196) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 112162266251316) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 119860458373196) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 7010429357724455305228) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122323) (lf 1117018061242564708) (lf 1071957877793341482) (lf 46732801122323)) (node (lf 12148170899) (lf 126450682822710) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 1144042956669141078) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 101164465848332) (lf 3162383) (lf 3162383))) (node (node (lf 17594132414476) (lf 8633995046589074866204) (lf 114361558171728) (lf 17594132414476)) (node (lf 1597507) (lf 9150485882748046737466) (lf 1597507) (lf 1597507)) (node (lf 57731139264581) (lf 6493884492663606050824) (lf 57731139264581) (lf 57731139264581)) (node (lf 3244383) (lf 6051252714582900473878) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9463472261) (lf 1116991672963498036) (lf 6493992592248802672672) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 126455380754476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 8633995070778330677320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735783) (lf 8781442887394336833544) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187975) (lf 1080976070084001868) (lf 7674701308757696561188) (lf 1187975)) (node (lf 1433647) (lf 1053941275965440052) (lf 1433647) (lf 1433647)) (node (lf 132505178595529) (lf 9150639015030982262860) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121024600) (lf 7969669056758351577100) (lf 8121024600) (lf 8121024600))) (node (node (lf 954862087519248530) (lf 6641602571436743295004) (lf 855785096081817648) (lf 954862087519248530)) (node (lf 101167217803412) (lf 1144026463994478646) (lf 101167217803412) (lf 101167217803412)) (node (lf 136354006204616) (lf 9371981937213971415130) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277089) (lf 972854492306014220) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 125354795368476) (lf 7674737351848366751806) (lf 2080595991)) (node (lf 46734412161093) (lf 1116994970223034426) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780423) (lf 6051207670890045292552) (lf 65428391780423) (lf 65428391780423)) (node (lf 774704907143184412) (lf 7453232285785140805654) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 9740205138888510980100) (lf 139647305891894) (lf 101165807730720) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 900818886352879668) (lf 101166882275492) (lf 101166882275492)) (node (lf 1679437) (lf 125357748158536) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 936823494653018120) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 139646433148939) (lf 891813892429758502) (lf 5435957257)) (node (lf 12819226795) (lf 8486529193584326639668) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 8486529211176512684116) (lf 6107586627) (lf 6107586627)) (node (lf 17114718399) (lf 7010483400919983849484) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214780937) (lf 8633886960198017777692) (lf 8191291214212866113584) (lf 2214780937)) (node (lf 105015911276715) (lf 14630469686) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410617757850) (lf 131957099724906) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178801) (lf 6272613642368306118676) (lf 3178801) (lf 3178801))) (node (node (lf 10805805200) (lf 9371999917527620468764) (lf 8781650082664010203198) (lf 10805805200)) (node (lf 98531217821735768159698950) (lf 9150666026733141884986) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 6272586614173472079880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1080949681804935196) (lf 1071957876451164182) (lf 1080949681804935196) (lf 1080949681804935196))))) (node (node (node (node (lf 286739) (lf 1116987273641295879) (lf 6272613645666841002010) (lf 286739)) (node (lf 55528894275619) (lf 9150422824656682041388) (lf 7969930299621600002122) (lf 55528894275619)) (node (lf 57729259986953) (lf 704576) (lf 57729259986953) (lf 57729259986953)) (node (lf 58830449360938) (lf 7010501413119470108680) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 81000834017446539126980612) (lf 112159514787904) (lf 7969903254934091546656) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 1116991671687970868) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 8043735291414593568844) (lf 5302214727) (lf 5302214727)) (node (lf 64877763379250) (lf 972852293282758664) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10403094675) (lf 16107044875) (lf 8781559997477323096102) (lf 10403094675)) (node (lf 132503030833297) (lf 12482723894) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295908500) (lf 15704342614) (lf 14295908500) (lf 14295908500)) (node (lf 3350935) (lf 765688909446594572) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 9150422815860589019164) (lf 130854232637508) (lf 120409073868947)) (node (lf 140200551866543) (lf 1117024657037197366) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181459491) (lf 9372063008604333998182) (lf 7181459491) (lf 7181459491)) (node (lf 3342663) (lf 7453340371076686266388) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 12080021515) (lf 909828290133966874) (lf 1597587)) (node (lf 12148056197) (lf 8486457131592242069548) (lf 12148056197) (lf 12148056197)) (node (lf 972891882211819656) (lf 1080989262411497536) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856897103) (lf 8781397851398063046664) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 139275) (lf 13422878792) (lf 7453277329477995986980) (lf 139275)) (node (lf 26391299309580) (lf 9150503893848021368884) (lf 26391299309580) (lf 26391299309580)) (node (lf 8781650092566125297862) (lf 128656551526476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 7674512144379207122956) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704687637) (lf 1080990363735162982) (lf 7969849217236121141290) (lf 5704687637)) (node (lf 1482805) (lf 109956934729782) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 125358956118106) (lf 5973401673) (lf 5973401673)) (node (lf 3293455) (lf 7453340366678639755276) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 8412670146501176623132) (lf 1071975470918910040) (lf 88521223397517)) (node (lf 5033746499) (lf 9371864826031473524794) (lf 5033746499) (lf 5033746499)) (node (lf 57181383442468) (lf 7969624018563054534664) (lf 57181383442468) (lf 57181383442468)) (node (lf 3211625) (lf 7453205264187376533526) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11074117765) (lf 102258474139659) (lf 6272640670563140157472) (lf 11074117765)) (node (lf 1035923583015338118) (lf 139649520484396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 8412670170690432434248) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994831) (lf 936849886690279432) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695883) (lf 14228185172) (lf 7453376408669798318116) (lf 1695883)) (node (lf 7449485359) (lf 8412697181293080428596) (lf 7449485359) (lf 7449485359)) (node (lf 132505178546321) (lf 9372062994310682837068) (lf 132505178546321) (lf 132505178546321)) (node (lf 136905708208312) (lf 6051225687487578062860) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3691175955) (lf 8412490002516081475612) (lf 972878686393663536) (lf 3691175955)) (node (lf 531458844581576726) (lf 1026937269984591926) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 51683154083914) (lf 9150666044325327929434) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309861) (lf 828744804740546580) (lf 3309861) (lf 3309861))) (node (node (lf 6375596055) (lf 136349911810076) (lf 8781541996272953114686) (lf 6375596055)) (node (lf 46734412128261) (lf 128655343566906) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407143526599) (lf 828744803935240200) (lf 131407143526599) (lf 131407143526599)) (node (lf 837755301926486044) (lf 7453250300183650320406) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1138699) (lf 954865384912748602) (lf 972878685319921696) (lf 1138699)) (node (lf 101166882259080) (lf 981883680853508148) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388872717) (lf 136352864600136) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 1071931485487398920) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940489) (lf 1035947770391609434) (lf 999900283486847014) (lf 9731940489)) (node (lf 16040583343) (lf 9371972909123995729972) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 8634112170965712289876) (lf 14295916691) (lf 14295916691)) (node (lf 140204310257855) (lf 720652913172807692) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5972959253) (lf 837755296490635292) (lf 999895881279586352) (lf 5972959253)) (node (lf 104466155454634) (lf 15301640246) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825364451407) (lf 139654083887216) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326257) (lf 7453205263087864905748) (lf 3326257) (lf 3326257))) (node (node (lf 2885984291) (lf 7379508371979579588652) (lf 108858631045188) (lf 2885984291)) (node (lf 127007486173379) (lf 13422362688) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 7305604282303086018568) (lf 66528037642343) (lf 66528037642343)) (node (lf 810742500255236140) (lf 7969849206241004863510) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 1138821) (lf 98959670804491) (lf 7969714100451206758426) (lf 1138821)) (node (lf 55528894275589) (lf 11543248940) (lf 999910174930747466) (lf 55528894275589)) (node (lf 57730333745221) (lf 139646433148992) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411765419) (lf 8191093033839028895752) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293082253) (lf 1105984) (lf 8191327234213792120864) (lf 95118293082253)) (node (lf 129205167022243) (lf 109963242962996) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 9150539935839179931724) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 16643981323) (lf 8781650069469870669862) (lf 12013723795)) (node (lf 3691421747) (lf 1116994970222805046) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1053967664244621398) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 7969786150348663422988) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 1080949679992602652) (lf 999907981276201030) (lf 8043618171440365453450)) (node (lf 17047216302) (lf 918836583665762362) (lf 17047216302) (lf 17047216302)) (node (lf 15369789603) (lf 9372063014101892137072) (lf 15369789603) (lf 15369789603)) (node (lf 3260747) (lf 909808495569223700) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 1035926879670681652) (lf 7305766421785276301338) (lf 872488965)) (node (lf 125906229502117) (lf 9371900847131911159852) (lf 125906229502117) (lf 125906229502117)) (node (lf 118761216090248) (lf 1117019159478976576) (lf 118761216090248) (lf 118761216090248)) (node (lf 110621361578709332567834670) (lf 7305676339897124077576) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 253963) (lf 1053952273028038728) (lf 891813892295540772) (lf 253963)) (node (lf 97318390292621) (lf 8486457135990288580660) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 8486529206778466173004) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130791) (lf 8781316788803793485836) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 1080992562758418538) (lf 909820588183814186) (lf 117108525670547)) (node (lf 29140413874196) (lf 1053952271081603126) (lf 29140413874196) (lf 29140413874196)) (node (lf 8120901717) (lf 136354072559706) (lf 8120901717) (lf 8120901717)) (node (lf 3293463) (lf 76972793823244) (lf 3293463) (lf 3293463))) (node (node (lf 87971467575444) (lf 9371900838335818137628) (lf 891817184522174526) (lf 87971467575444)) (node (lf 15235342531) (lf 8412670162993851039802) (lf 15235342531) (lf 15235342531)) (node (lf 15369781412) (lf 6124985639985762959368) (lf 15369781412) (lf 15369781412)) (node (lf 3244399) (lf 6272631657866327261206) (lf 3244399) (lf 3244399)))) (node (node (node (lf 319495) (lf 116557561364534) (lf 747685506053357600) (lf 319495)) (node (lf 12416589991) (lf 8855473077860397006892) (lf 12416589991) (lf 12416589991)) (node (lf 129206509461699) (lf 9150539933640156676168) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773452495) (lf 1071957875511640072) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927837190414745734) (lf 119856096297046) (lf 972867686445547556) (lf 927837190414745734)) (node (lf 4228243495) (lf 9150566944242804670516) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118928) (lf 119860995244116) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 69826908110942) (lf 7305604284502109274124) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 47832446984211) (lf 9371720694350722990108) (lf 7453340386469849055280) (lf 47832446984211)) (node (lf 16644513972) (lf 1144030862041055286) (lf 16644513972) (lf 16644513972)) (node (lf 423388398255423514) (lf 128658162139236) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3260711) (lf 675621314945531924) (lf 3260711) (lf 3260711))) (node (node (lf 2214830097) (lf 8855464061865049227292) (lf 909831585313407038) (lf 2214830097)) (node (lf 1630279) (lf 8486529196882861523002) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 7674521149379438624776) (lf 135805726941351) (lf 135805726941351)) (node (lf 85771235803164) (lf 7969786155846221561878) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 614411) (lf 12483387450) (lf 7453340377673756033056) (lf 614411)) (node (lf 58826892337187) (lf 1116991671687888948) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724082829) (lf 8855464086054305038408) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129386946608) (lf 8191246156226359771144) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 10805715081) (lf 1144034160575987723) (lf 7305766428382346068006) (lf 10805715081)) (node (lf 62126769446959) (lf 8855491096656953032756) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 8855491114249139077204) (lf 1744981) (lf 1744981)) (node (lf 2089201) (lf 7969732107153134878732) (lf 2089201) (lf 2089201))) (node (node (lf 48380659286024) (lf 10469425180) (lf 909831590682116158) (lf 48380659286024)) (node (lf 855786745484361882) (lf 16643981366) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202699612367) (lf 9150621013826612281444) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244351) (lf 7453223277486374420500) (lf 3244351) (lf 3244351))) (node (node (lf 3422904355) (lf 8633886968994110799916) (lf 118754235842628) (lf 3422904355)) (node (lf 1035941177416278150) (lf 1144024264971190336) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129454227529) (lf 828750301493461000) (lf 62129454227529) (lf 62129454227529)) (node (lf 900814488306286599) (lf 972859988790247446) (lf 900814488306286599) (lf 900814488306286599)))))) (node (node (node (node (node (lf 90117) (lf 11543863340) (lf 7969903249436533407766) (lf 90117)) (node (lf 11476983971) (lf 981879282806997036) (lf 7969930297422576746566) (lf 11476983971)) (node (lf 57729259987013) (lf 116554004594752) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044872) (lf 7969714090555602108424) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1155085) (lf 1080966172666970119) (lf 891800691847757856) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 9371783757939645825076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758972044) (lf 9150620998433449492552) (lf 13758972044) (lf 13758972044)) (node (lf 132507124760752) (lf 8191264170624869285896) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14027202705) (lf 15436144742) (lf 8781505954281794551846) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 9372062981116543303732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48384216547348) (lf 9372062998708729348180) (lf 48384216547348) (lf 48384216547348)) (node (lf 3195139) (lf 8191102043237306908684) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 1116978477548355612) (lf 1071961177267748926) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 1117018059967332406) (lf 69823350956087) (lf 69823350956087)) (node (lf 139652943790286) (lf 9150666049822886068324) (lf 139652943790286) (lf 139652943790286)) (node (lf 3195205) (lf 7674611227969055965204) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 918833289358835764) (lf 7010510430214329516058) (lf 1204359)) (node (lf 15369281699) (lf 109962706092076) (lf 999913473465630800) (lf 15369281699)) (node (lf 57729796874249) (lf 15435874368) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207784521898) (lf 7010510420318724866056) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112711552835717) (lf 128652189450304) (lf 828755800930730020) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 9150485879449511854132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 1080976068271849548) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 6272559594774731063308) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 17046790270) (lf 909828291207708714) (lf 1220629)) (node (lf 92484965266054652776169490) (lf 119852807749686) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 65426780905495) (lf 1117019159478976598) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260685) (lf 936849886958714892) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 9150485866255372320796) (lf 111063023288394) (lf 15944730714125)) (node (lf 4362584096) (lf 1035930175722225722) (lf 4362584096) (lf 4362584096)) (node (lf 15772442787) (lf 6051162634893771505672) (lf 15772442787) (lf 15772442787)) (node (lf 3244369) (lf 7010456384819777716246) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 1080962874132037643) (lf 909811794104107034) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 8412697176895033917484) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 1144050653250650176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735787) (lf 7453277314084833198088) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 647215) (lf 13691347020) (lf 855774093717782564) (lf 647215)) (node (lf 96768634470540) (lf 981883680853770292) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396716465226405969936) (lf 8855473095452583051340) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 66528373178456) (lf 6493929530858903093260) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 117110136283269) (lf 1144046255204073483) (lf 909820590197129258) (lf 117110136283269)) (node (lf 101167217918116) (lf 1035940071326974006) (lf 101167217918116) (lf 101167217918116)) (node (lf 16644776148) (lf 9371972930014716657754) (lf 16644776148) (lf 16644776148)) (node (lf 3277083) (lf 8191264172823892541452) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 1116978477548617756) (lf 104460584517694) (lf 2214846487)) (node (lf 46734412128323) (lf 12482953274) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616135) (lf 8191020976244990836744) (lf 61029942616135) (lf 61029942616135)) (node (lf 3187075) (lf 828753600967917590) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 131948911968267) (lf 7453277327278972731424) (lf 1630343)) (node (lf 12416491657) (lf 9372026947921477763116) (lf 12416491657) (lf 12416491657)) (node (lf 8634058124478226456714) (lf 1117002666804428872) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9372026984762365821102) (lf 8781505937789120135176) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5435957261) (lf 126452897726550) (lf 7453277330577507614758) (lf 5435957261)) (node (lf 12819243183) (lf 131953475846196) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 131955623329876) (lf 6107603027) (lf 6107603027)) (node (lf 17114783967) (lf 6125039685380314759180) (lf 17114783967) (lf 17114783967))) (node (node (lf 1237126) (lf 98966515908636) (lf 909823888732012592) (lf 1237126)) (node (lf 34088820293658) (lf 131948912230454) (lf 34088820293658) (lf 34088820293658)) (node (lf 122060489244874) (lf 131956831289446) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244331) (lf 7453178241490100633620) (lf 3244331) (lf 3244331))) (node (node (lf 10805805200) (lf 9150620974244193681436) (lf 972881980096708670) (lf 10805805200)) (node (lf 98531217785703672605851654) (lf 9150620990736868098106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 5903651732698609958920) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1026906486276390940) (lf 972878684648833046) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 548871) (lf 1080958476085460999) (lf 8191327228716233981974) (lf 548871)) (node (lf 8338730055520019054755) (lf 1144008871808253996) (lf 972886378143219782) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 1080980466318344256) (lf 44535120453641) (lf 44535120453641)) (node (lf 60480320979018) (lf 6272631650169745866760) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 42334217805837) (lf 1144016568389681163) (lf 7453376406470775062560) (lf 42334217805837)) (node (lf 102816082665643) (lf 1026919677798383668) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 9150666034429723279432) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 8191291192222633558024) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 15704342539) (lf 7674755353052736733222) (lf 1812127763)) (node (lf 16174686383) (lf 954865381221548086) (lf 16174686383) (lf 16174686383)) (node (lf 14497259730) (lf 1144034160575987798) (lf 14497259730) (lf 14497259730)) (node (lf 3293443) (lf 7453250294686092181516) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 8043618171436002656284) (lf 118759604551748) (lf 102814874558611)) (node (lf 96114251527134608856825886) (lf 1144040757645852726) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6778806339) (lf 9150639029324633423974) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 936849887495585812) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 981883684142137396) (lf 7010555466210603302938) (lf 1335435)) (node (lf 12148121765) (lf 954857684774584364) (lf 1071978764487688286) (lf 12148121765)) (node (lf 119310502125705) (lf 17046683712) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826572574827) (lf 7674593206973476683784) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046280383705464964) (lf 954873081225707592) (lf 765702103586127908) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8412634130898297126964) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 9150566957436944203852) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 666609715228344332) (lf 8523800679) (lf 8523800679))) (node (node (lf 3557007381) (lf 1144039658134208523) (lf 855777392252665898) (lf 3557007381)) (node (lf 12550824099) (lf 131948912050230) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 1117024657037197398) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 1071957875780075532) (lf 3211535) (lf 3211535))) (node (node (lf 15944663597068) (lf 8855355975473992138780) (lf 1071971072872398928) (lf 15944663597068)) (node (lf 4765294659) (lf 9371846811632964010042) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264549) (lf 7010393326728413020168) (lf 57731139264549) (lf 57731139264549)) (node (lf 3318163) (lf 828750302432985110) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 1144013269854748679) (lf 828752502127362080) (lf 10000343173)) (node (lf 11745419427) (lf 128654404042796) (lf 11745419427) (lf 11745419427)) (node (lf 113813212455107) (lf 9150503904843137646664) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058063) (lf 855785093397463048) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433745) (lf 1144026464867303500) (lf 8191210142822503530532) (lf 1433745)) (node (lf 3288719403) (lf 1080962874132316212) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579145) (lf 9371999943915899535436) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712130777) (lf 675616916899020812) (lf 16712130777) (lf 16712130777))) (node (node (lf 954862087049461892) (lf 774704901438930972) (lf 891813893100847152) (lf 954862087049461892)) (node (lf 34638307581975) (lf 116554004594742) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 8855491117547673960538) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 8781650055176219508748) (lf 3178789) (lf 3178789))) (node (node (lf 4228112411) (lf 126454307012636) (lf 7969885257028256448574) (lf 4228112411)) (node (lf 55530505183301) (lf 1144016568389910586) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231)) (node (lf 810733704162213916) (lf 7969741119849947774998) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 13490004101) (lf 102263910039610) (lf 891813892027105312) (lf 13490004101)) (node (lf 96768164659336) (lf 918833285130797108) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921925) (lf 126457259802696) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 972852292208853000) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288604689) (lf 14630838362) (lf 909828290939273254) (lf 3288604689)) (node (lf 16040452267) (lf 8634103146174271488052) (lf 16040452267) (lf 16040452267)) (node (lf 6107586579) (lf 8634103163766457532500) (lf 6107586579) (lf 6107586579)) (node (lf 17114587327) (lf 7305631306099873546252) (lf 17114587327) (lf 17114587327))) (node (node (lf 5972959255) (lf 8855247889082935050268) (lf 8191327243009885143088) (lf 5972959255)) (node (lf 105015911276699) (lf 1080983764853276726) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 136355146301546) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 828750302298767380) (lf 3211569) (lf 3211569))) (node (node (lf 1319056) (lf 9150666010240467468316) (lf 1071961172301643838) (lf 1319056)) (node (lf 113812943986883) (lf 9372026955618059157562) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454243941) (lf 6493947543058389352456) (lf 62129454243941) (lf 62129454243941)) (node (lf 1116978478555529244) (lf 7305766419586253045782) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 548899) (lf 1116987274916986924) (lf 7010483408616565243930) (lf 548899)) (node (lf 29140078338053) (lf 9371783753541599313964) (lf 936859780147445834) (lf 29140078338053)) (node (lf 48933703852101) (lf 125351037157440) (lf 48933703852101) (lf 48933703852101)) (node (lf 495454789460115498) (lf 7305649318299359805448) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 81000834017453136398098442) (lf 5771886603) (lf 8191264183819008819232) (lf 81000834017453136398098442)) (node (lf 129205167038635) (lf 1144013269854847028) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 116561923440716) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 999873891047030792) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 16107266160) (lf 8191291208715307974694) (lf 12013707411)) (node (lf 16174686353) (lf 1026922976333217846) (lf 16174686353) (lf 16174686353)) (node (lf 14497259668) (lf 16107044950) (lf 14497259668) (lf 14497259668)) (node (lf 3178761) (lf 8781415867995595816972) (lf 3178761) (lf 3178761))) (node (node (lf 837755303000948874) (lf 9371783744745506291740) (lf 909835988728627270) (lf 837755303000948874)) (node (lf 12819316910) (lf 1144046255204073526) (lf 12819316910) (lf 12819316910)) (node (lf 15504023779) (lf 9150666053121420951658) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 936830091722784788) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 12080734260) (lf 936849887898239002) (lf 1597603)) (node (lf 15369412773) (lf 8634031084182186917932) (lf 15369412773) (lf 15369412773)) (node (lf 114362699792520) (lf 1117018059967332416) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129856897071) (lf 6494019600652427411464) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385041) (lf 13422362635) (lf 7969786163542802956324) (lf 385041)) (node (lf 24741830492172) (lf 954862082821095476) (lf 24741830492172) (lf 24741830492172)) (node (lf 1712209) (lf 131955086458956) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 7969660049559096819724) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 1117019160754192486) (lf 8191210146121038413866) (lf 46732801187861)) (node (lf 29140480991253) (lf 13422362678) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901719) (lf 126458467762266) (lf 8120901719) (lf 8120901719)) (node (lf 3326223) (lf 8191210129628363997196) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 122058139566174) (lf 86322065875085)) (node (lf 6644392003) (lf 954865381355978810) (lf 6644392003) (lf 6644392003)) (node (lf 55531914428452) (lf 8190984947447971807240) (lf 55531914428452) (lf 55531914428452)) (node (lf 3309929) (lf 7969714098252183502870) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074183301) (lf 102263909990454) (lf 828753601639006240) (lf 11074183301)) (node (lf 11879637157) (lf 8486529189186280128556) (lf 11879637157) (lf 11879637157)) (node (lf 129206375243971) (lf 8486457146985404858440) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 972878683709308936) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433735) (lf 14227767307) (lf 7674755351953225105444) (lf 1433735)) (node (lf 3154468903) (lf 8486484157588052852788) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360118984) (lf 14227783764) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2089087) (lf 6272586616372495335436) (lf 2089087) (lf 2089087))) (node (node (lf 5838659603) (lf 8633850931400998748188) (lf 101166881767472) (lf 5838659603)) (node (lf 531454995955236886) (lf 1035944469373550646) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 51683154083866) (lf 9372026973210245202010) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162407) (lf 7453160227091591118868) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 139648446742556) (lf 7674755366246876266558) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 131953878499386) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 7010438362724686807048) (lf 131407143526567) (lf 131407143526567)) (node (lf 85771235622940) (lf 828759098526138390) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 106507) (lf 102260353220619) (lf 999900283084193824) (lf 106507)) (node (lf 1400875) (lf 12080037940) (lf 1400875) (lf 1400875)) (node (lf 43985633099844) (lf 139651399532616) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129789796432) (lf 7453376393276635529224) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 10805715085) (lf 1053962168901124186) (lf 101166210678822) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 8855473082258443518004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 8855473099850629562452) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 828752500785184780) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5972860937) (lf 85766202376220) (lf 8781650074967428808752) (lf 5972860937)) (node (lf 104466155454618) (lf 15435874358) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825364451359) (lf 139654620758136) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277107) (lf 7969714097152671875092) (lf 3277107) (lf 3277107))) (node (node (lf 3422855203) (lf 7822230229749414133804) (lf 972891874627551300) (lf 3422855203)) (node (lf 927851487757353094) (lf 1026930672914726976) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129454243913) (lf 7453178234893030866952) (lf 62129454243913) (lf 62129454243913)) (node (lf 94567328563244) (lf 8191210135125922136086) (lf 94567328563244) (lf 94567328563244))))) (node (node (node (node (lf 1204357) (lf 837768496066019380) (lf 6272631660065350516762) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1035922479140831276) (lf 1071967769371410506) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 14630469696) (lf 48933166948361) (lf 48933166948361)) (node (lf 129207851638955) (lf 8781388844198808289288) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112710479126669) (lf 524299) (lf 972865487422292000) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 8412616116499787612212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 9371900864724097204300) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 16644137080) (lf 7010555475006696325162) (lf 14161207443)) (node (lf 3959857203) (lf 109955995140150) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1117018059967332438) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 792710507210866700) (lf 3326217) (lf 3326217))) (node (node (lf 981886983751221386) (lf 1116978477548437532) (lf 108864000032838) (lf 981886983751221386)) (node (lf 139650796044462) (lf 954865381221597242) (lf 139650796044462) (lf 139650796044462)) (node (lf 15772475619) (lf 5460866824533992112136) (lf 15772475619) (lf 15772475619)) (node (lf 3293515) (lf 8781559987581718446100) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 1053941277911760948) (lf 7453340374375221149722) (lf 2483101701)) (node (lf 125905692565637) (lf 981879282807259180) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1144040757645852736) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 7453250292487068925960) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385035) (lf 1144024265575612488) (lf 909828290805055524) (lf 385035)) (node (lf 95119232770189) (lf 8634031088580233429044) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 8634103159368411021388) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783975) (lf 5682272791614206427148) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283283) (lf 1117021359777448042) (lf 7453376411968333201450) (lf 117110136283283)) (node (lf 3557064724) (lf 1080973869248479286) (lf 3557064724) (lf 3557064724)) (node (lf 8120901705) (lf 139652607492186) (lf 8120901705) (lf 8120901705)) (node (lf 3326231) (lf 7453376395475658784780) (lf 3326231) (lf 3326231))) (node (node (lf 87971467575436) (lf 10469687324) (lf 909831583300091966) (lf 87971467575436)) (node (lf 14161633475) (lf 8486457139288823463994) (lf 14161633475) (lf 14161633475)) (node (lf 15369781412) (lf 828743704423596040) (lf 15369781412) (lf 15369781412)) (node (lf 3285391) (lf 6493992586751244533782) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 1105974) (lf 7010528447911373914144) (lf 581639)) (node (lf 11879637129) (lf 9150620983040286703660) (lf 11879637129) (lf 11879637129)) (node (lf 129207314800843) (lf 9371900862525073948744) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773452463) (lf 7305766411889671651336) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187857) (lf 1106006) (lf 828755801064947750) (lf 1187857)) (node (lf 7449468967) (lf 9371927873127721943092) (lf 7449468967) (lf 7449468967)) (node (lf 1080978823360086160) (lf 8412697198885266473044) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 69826908110910) (lf 7453178237092054122508) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 47832447049751) (lf 810733698457960476) (lf 7969849220534656024624) (lf 47832447049751)) (node (lf 1531963) (lf 119852807929910) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 131956697071716) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 5903651739295679725588) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 9150611967044938924060) (lf 7969930293024530235454) (lf 4362346525)) (node (lf 56630687899719) (lf 8855464078357723643962) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 7969669054559328321544) (lf 131407143297191) (lf 131407143297191)) (node (lf 981870490002604060) (lf 855785094336987158) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1155211) (lf 1026922976333217803) (lf 7674701306558673305632) (lf 1155211)) (node (lf 58827831877675) (lf 1144013269854765108) (lf 58827831877675) (lf 58827831877675)) (node (lf 13960323274) (lf 9150611991234194735176) (lf 13960323274) (lf 13960323274)) (node (lf 16175194321) (lf 891787499989942280) (lf 16175194321) (lf 16175194321))) (node (node (lf 11879456905) (lf 1144034161448697946) (lf 7453340380972290916390) (lf 11879456905)) (node (lf 35737416605713) (lf 9150639001836842729524) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972369429) (lf 9150639019429028773972) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040049) (lf 738667311682322444) (lf 2040049) (lf 2040049))) (node (node (lf 1269787) (lf 1026906483658768412) (lf 936853188446388286) (lf 1269787)) (node (lf 1564735) (lf 17046683702) (lf 1564735) (lf 1564735)) (node (lf 14967062734) (lf 9371981942711529554020) (lf 14967062734) (lf 14967062734)) (node (lf 3277119) (lf 7674584206371291693076) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 9371756731943835041836) (lf 7674755370644922777670) (lf 11208532131)) (node (lf 1035941177349128326) (lf 954875276826345536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738633) (lf 7010483398720960593928) (lf 66527500738633) (lf 66527500738633)) (node (lf 94567328825388) (lf 82470351962134) (lf 94567328825388) (lf 94567328825388)))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708683) (lf 8191264178321450680342) (lf 155653)) (node (lf 12013854883) (lf 11543167020) (lf 8191291226307494019142) (lf 12013854883)) (node (lf 40136939708425) (lf 14227767360) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 8191075019440519381000) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 1080966172666970123) (lf 909815090625675296) (lf 24740957921293)) (node (lf 90068884532267570048622602) (lf 900818886352961588) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13960323212) (lf 9371981927318366765128) (lf 13960323212) (lf 13960323212)) (node (lf 974947) (lf 909801898499457032) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 15435874315) (lf 909818389160558630) (lf 1204243)) (node (lf 11216124835161333678096) (lf 102258876825654) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 46734747664404) (lf 14630469718) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227907) (lf 828755799320117260) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 1144000075715231772) (lf 108863999754308) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 1144039658134208566) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 9372026978707803340900) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 7453277320681902964756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 954862086109429812) (lf 7453232287984164061210) (lf 1335431)) (node (lf 99517413499043) (lf 9371846803936382615596) (lf 8781650092559614853200) (lf 99517413499043)) (node (lf 57730333745161) (lf 15704342592) (lf 57730333745161) (lf 57730333745161)) (node (lf 1071985919098699946) (lf 747672309497905160) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552966797) (lf 131950724382784) (lf 7010528450110397169700) (lf 112711552966797)) (node (lf 1417261) (lf 9371846808334429126708) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1117004865827684428) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 6493920523659648335884) (lf 8121147495) (lf 8121147495))) (node (node (lf 3556941843) (lf 1035953267949748324) (lf 936849888971980842) (lf 3556941843)) (node (lf 12550840499) (lf 524342) (lf 12550840499) (lf 12550840499)) (node (lf 4353827965996922093590) (lf 1080992560946430038) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3293453) (lf 972878683977744396) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 9371846795140289593372) (lf 972891881070067792) (lf 18143888187405)) (node (lf 35738289045536) (lf 1080966172667019322) (lf 35738289045536) (lf 35738289045536)) (node (lf 8634112179769926238370) (lf 6124949611188743929864) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260753) (lf 7453178242589612261398) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483200005) (lf 1080962875944468532) (lf 972862188887408666) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 9150566939844758159404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 8043699260418551283784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090831) (lf 7969786148149640167432) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81605370723245044590002182) (lf 1026932874555457612) (lf 7305766427282834440228) (lf 81605370723245044590002182)) (node (lf 95119165653132) (lf 12080300084) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912858317001) (lf 9150621000632472748108) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121139304) (lf 7010438364923710062604) (lf 8121139304) (lf 8121139304))) (node (node (lf 810733704834072708) (lf 1144046256076603504) (lf 8781559999676346351658) (lf 810733704834072708)) (node (lf 101167217918100) (lf 1080976068271767606) (lf 101167217918100) (lf 101167217918100)) (node (lf 136354006204616) (lf 8855473103149164445786) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293467) (lf 909804097522712588) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 119857237147676) (lf 1071961172301348926) (lf 4228128799)) (node (lf 55530505150531) (lf 1026922976333447226) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616103) (lf 666607518621007880) (lf 61029942616103) (lf 61029942616103)) (node (lf 3219847) (lf 7010510428015306260502) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 131950724382774) (lf 7969786161343779700768) (lf 1122313)) (node (lf 12416589961) (lf 9372062976718496792620) (lf 12416589961) (lf 12416589961)) (node (lf 8634058123378647646346) (lf 119860189937736) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9372026984762097385646) (lf 891787497708224520) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214731785) (lf 126453166162006) (lf 855785095410728998) (lf 2214731785)) (node (lf 16040468655) (lf 136351522422836) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 136353669906516) (lf 5704933395) (lf 5704933395)) (node (lf 17114783935) (lf 6272613637970259607564) (lf 17114783935) (lf 17114783935))) (node (node (lf 2214780949) (lf 8412526031313100505116) (lf 8781560002974881234992) (lf 2214780949)) (node (lf 34088820228122) (lf 136347495612470) (lf 34088820228122) (lf 34088820228122)) (node (lf 122060489244826) (lf 136354877866086) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260715) (lf 7969687075554907602964) (lf 3260715) (lf 3260715))) (node (node (lf 10805805200) (lf 8855491083462813499420) (lf 8781623061066245931070) (lf 10805805200)) (node (lf 98531217821732469624815622) (lf 9371981919621785370682) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108012517094375590) (lf 6051225685288554807304) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1035913685531148316) (lf 999900282413105174) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 286731) (lf 1080958476085461003) (lf 972859989864153110) (lf 286731)) (node (lf 1351717) (lf 837764092986343468) (lf 999907975907491910) (lf 1351717)) (node (lf 57730333745223) (lf 1117009263874179136) (lf 57730333745223) (lf 57730333745223)) (node (lf 60480320978986) (lf 6493992579054663139336) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 80999653353768227677749252) (lf 1144016569262653498) (lf 891800694129475616) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 1035926877187342388) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 9372026963314640552008) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 936823496263729160) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 15704612970) (lf 7969903258232626429990) (lf 5570256915)) (node (lf 11879686289) (lf 102260353220662) (lf 11879686289) (lf 11879686289)) (node (lf 118761551708308) (lf 15301640278) (lf 118761551708308) (lf 118761551708308)) (node (lf 3318163) (lf 7969759128750899150860) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 102265050841116) (lf 122058139484228) (lf 120407060603027)) (node (lf 96114251527134608588390430) (lf 1117021358502264886) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181492323) (lf 9150666050922397696102) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 999900282278887444) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 12080021511) (lf 7453277323980437848090) (lf 1597579)) (node (lf 11611185285) (lf 116559775957036) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013001) (lf 1035953265466703936) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856929839) (lf 8191102041038283653128) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7527046286980976582794) (lf 981894679258415176) (lf 828759099465662500) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 8633995059783214399540) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 125358016593996) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 7305577262904345001996) (lf 8523800663) (lf 8523800663))) (node (node (lf 5704491029) (lf 1144039659006836836) (lf 7305766430581369323562) (lf 5704491029)) (node (lf 12550824083) (lf 136347495432246) (lf 12550824083) (lf 12550824083)) (node (lf 5973401685) (lf 1144046255204073558) (lf 5973401685) (lf 5973401685)) (node (lf 3244303) (lf 855760899578249228) (lf 3244303) (lf 3244303))) (node (node (lf 17594132365324) (lf 9150503880653881835548) (lf 999917876880851032) (lf 17594132365324)) (node (lf 5033730115) (lf 7822338323837052616762) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 7305541231908302716936) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342687) (lf 7010483406417541988374) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074084997) (lf 1144013270459334708) (lf 7453223284083444187168) (lf 11074084997)) (node (lf 15503515811) (lf 131952938975276) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 954873077937373256) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192058031) (lf 891813890416492552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695889) (lf 116557561380948) (lf 855774096133701668) (lf 1695889)) (node (lf 3288719399) (lf 1116991671688151092) (lf 3288719399) (lf 3288719399)) (node (lf 114912724066449) (lf 9150666036628746534988) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130745) (lf 8781325796003048243212) (lf 16712130745) (lf 16712130745))) (node (node (lf 7822230220957683957892) (lf 7822194192156302082076) (lf 909828291610361904) (lf 7822230220957683957892)) (node (lf 279253416822489110) (lf 981901273039798326) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 52232909840411) (lf 9150639022727563657306) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 6124994653782087483412) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 128653330300956) (lf 8191246185913173721150) (lf 6375596059)) (node (lf 55531042054213) (lf 125356808634426) (lf 55531042054213) (lf 55531042054213)) (node (lf 4353927054535982596166) (lf 6272568599774962565128) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 85770967105564) (lf 8191102048734865047574) (lf 85770967105564) (lf 85770967105564)))) (node (node (node (lf 13490069641) (lf 900822189115768890) (lf 909828290536620064) (lf 13490069641)) (node (lf 101166211170440) (lf 954862082686631988) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921869) (lf 128656283091016) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 999873890375729160) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436088337) (lf 14630469643) (lf 936849888703545382) (lf 5436088337)) (node (lf 12819226791) (lf 8855464075059188760628) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 9150611997831264501844) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388959) (lf 7453205258689818394636) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5972877321) (lf 9150395794262824747036) (lf 972874283515314224) (lf 5972877321)) (node (lf 105015911211163) (lf 1117012562409111606) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 139653681234026) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244337) (lf 7010483405318030360596) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 9372026939125384740892) (lf 936857579513495620) (lf 1335331)) (node (lf 127007083520195) (lf 9372062984415078187066) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 828747002958528520) (lf 66527500755045) (lf 66527500755045)) (node (lf 1116978478823964700) (lf 7453340372176197894166) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144008871808172043) (lf 7305631313796454940698) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 900814488306450476) (lf 8781587038866296668234) (lf 55528894341157)) (node (lf 57729796874309) (lf 131948912230464) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411962059) (lf 7453223270889304653832) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95117487743109) (lf 9328836672) (lf 909815092638990368) (lf 95117487743109)) (node (lf 102816082649251) (lf 7822320306140008218676) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 8412670172889455689804) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 8781650052977196253192) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 16643981319) (lf 972868785957175334) (lf 14161191059)) (node (lf 1080961229026328720) (lf 1035930175722176566) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 16643981398) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 7010555458514021908492) (lf 3211529) (lf 3211529))) (node (node (lf 981870491076804746) (lf 954848888547180572) (lf 936857586492899398) (lf 981870491076804746)) (node (lf 17047216314) (lf 1144050653250650166) (lf 17047216314) (lf 17047216314)) (node (lf 15772459235) (lf 9372026982006338224234) (lf 15772459235) (lf 15772459235)) (node (lf 3195211) (lf 7453376399873705295892) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 1026919677798285323) (lf 972878684917268506) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 8855392013067104190508) (lf 15369281669) (lf 15369281669)) (node (lf 118760746303624) (lf 1144039658134208576) (lf 118760746303624) (lf 118760746303624)) (node (lf 69826438324327) (lf 828755799051681800) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647185) (lf 13422911560) (lf 792723701350400036) (lf 647185)) (node (lf 26391299260428) (lf 116560312827956) (lf 26391299260428) (lf 26391299260428)) (node (lf 44535523156041) (lf 136353133035596) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122309) (lf 1144040758250029158) (lf 855777394668585002) (lf 46732801122309)) (node (lf 3557179428) (lf 1026930672914726966) (lf 3557179428) (lf 3557179428)) (node (lf 66526426865737) (lf 128657491050586) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 855760901994168332) (lf 3227927) (lf 3227927))) (node (node (lf 88521223348365) (lf 8634031075386093895708) (lf 1071978769453793374) (lf 88521223348365)) (node (lf 13624729795) (lf 8043735281518988918842) (lf 13624729795) (lf 13624729795)) (node (lf 57181383196708) (lf 8781280757807751200776) (lf 57181383196708) (lf 57181383196708)) (node (lf 3342697) (lf 8191075027137100775446) (lf 3342697) (lf 3342697)))) (node (node (node (lf 73735) (lf 9328656438) (lf 7453232291282698944544) (lf 73735)) (node (lf 12416508069) (lf 8855464070661142249516) (lf 12416508069) (lf 12416508069)) (node (lf 129207314784459) (lf 8634031099575349706824) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485263) (lf 999900281473581064) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 7969903257133114802212) (lf 1695879)) (node (lf 4228243499) (lf 8634058110177997701172) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 1117009263874195540) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 69826975227999) (lf 6493947545257412608012) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3691241495) (lf 8855211860285916020764) (lf 1071957878195994672) (lf 3691241495)) (node (lf 531458844581478422) (lf 1080980466318344246) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 51683154018330) (lf 9372063002007264231514) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211559) (lf 7969669061156398088212) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 8486529180390187106332) (lf 7969903271426765963326) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 136351925076026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 675614715459846152) (lf 127008828350631) (lf 127008828350631)) (node (lf 918820095219302428) (lf 7010555464011580047382) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 221195) (lf 102263910219834) (lf 101165808025632) (lf 221195)) (node (lf 32438747504683) (lf 1026919677798301748) (lf 32438747504683) (lf 32438747504683)) (node (lf 43985633099788) (lf 8486529204579442917448) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129789796400) (lf 7674737322161552801800) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 11879456909) (lf 1080983766665396314) (lf 1071957877524906022) (lf 11879456909)) (node (lf 1450033) (lf 9150620987438333214772) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 9150621005030519259220) (lf 14698569875) (lf 14698569875)) (node (lf 1148553160883421374) (lf 7010501415318493364236) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5972959241) (lf 918820090991263772) (lf 104465953226814) (lf 5972959241)) (node (lf 104466155389082) (lf 15704342582) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913288357382577569822) (lf 8634112179761805312100) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162431) (lf 8191075026037589147668) (lf 3162431) (lf 3162431))) (node (node (lf 6644080675) (lf 98967589650476) (lf 999913472794427460) (lf 6644080675)) (node (lf 8486430125394151096454) (lf 1035937872303685696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 8191047997842755108872) (lf 66527500755017) (lf 66527500755017)) (node (lf 837764098019508268) (lf 855766399552307222) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1335429) (lf 900818886352863239) (lf 6493992588950267789338) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1080958476085624876) (lf 8191327260602071187536) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1080983764853276736) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857656139978) (lf 6272640657369000624136) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112711552868493) (lf 1138752) (lf 828753601907441700) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 8486403092794760036404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 981896874993303628) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 17046683655) (lf 7453277332776530870314) (lf 12013756563)) (node (lf 3557187603) (lf 112155286831158) (lf 3557187603) (lf 3557187603)) (node (lf 47834326425623) (lf 1144039658134208598) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 855785093665898508) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 1144000075715313692) (lf 1071965575314260038) (lf 1286173)) (node (lf 35738356162593) (lf 102260353269818) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 5534653800828964536328) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 972858890352525332) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 1053941278180196404) (lf 8191210137324945391642) (lf 4630585349)) (node (lf 125906229436549) (lf 11543429164) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 1117021358502264896) (lf 50032947060803) (lf 50032947060803)) (node (lf 110621361578709332299202606) (lf 8191120055436793167880) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647179) (lf 981896878281670732) (lf 936849888569327652) (lf 647179)) (node (lf 97318390243469) (lf 8855392017465150701620) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 8855464088253328293964) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139654621749478) (lf 5903633720499123699724) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 99516339626117) (lf 1144042956669141003) (lf 7674755355251759988778) (lf 99516339626117)) (node (lf 101716973740181) (lf 1144024264971190326) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762026697) (lf 8486529214475047567450) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162395) (lf 8191246158425383026700) (lf 3162395) (lf 3162395))) (node (node (lf 86321998758028) (lf 1026906483659030556) (lf 936853181466968126) (lf 86321998758028)) (node (lf 15235375299) (lf 8855392020763685584954) (lf 15235375299) (lf 15235375299)) (node (lf 15369781412) (lf 7305577260705321746440) (lf 15369781412) (lf 15369781412)) (node (lf 3309935) (lf 828752501456273430) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122439) (lf 442379) (lf 7453250305681208459296) (lf 1122439)) (node (lf 12416508041) (lf 9371981911925203976236) (lf 12416508041) (lf 12416508041)) (node (lf 129207314768067) (lf 13422477384) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372026984762366017742) (lf 7453340364479616499720) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1140957193) (lf 704523) (lf 7010528451209908797478) (lf 1140957193)) (node (lf 7449600047) (lf 125356405981236) (lf 7449600047) (lf 7449600047)) (node (lf 1080978823225868432) (lf 125358553464916) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 69826907979838) (lf 7969687071156861091852) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 84023517546408279781031942) (lf 7379508363183486566428) (lf 909823886718697520) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 704566) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 136354743648356) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 6272586620770541846548) (lf 3326247) (lf 3326247))) (node (node (lf 35736342732817) (lf 9371972895929856196636) (lf 8191291221909447508030) (lf 35736342732817)) (node (lf 47834057990211) (lf 9150611983537613340730) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805189808295) (lf 8191029983444245594120) (lf 135805189808295) (lf 135805189808295)) (node (lf 10470088732) (lf 891813891356016662) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1269899) (lf 1026922978950807610) (lf 7969849211738563002400) (lf 1269899)) (node (lf 58827831894059) (lf 102266661453876) (lf 58827831894059) (lf 58827831894059)) (node (lf 114362968260748) (lf 9371972920119112007752) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175194289) (lf 8781541966586139164680) (lf 16175194289) (lf 16175194289))) (node (node (lf 14026940553) (lf 15301927012) (lf 7969849215037097885734) (lf 14026940553)) (node (lf 62126769446957) (lf 9371999930721760002100) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 9371999948313946046548) (lf 46734814781461) (lf 46734814781461)) (node (lf 17047683312) (lf 828753600296828940) (lf 17047683312) (lf 17047683312))) (node (node (lf 50029725442067) (lf 1035913683047727132) (lf 972881985465417790) (lf 50029725442067)) (node (lf 35738356244535) (lf 1035953265466703926) (lf 35738356244535) (lf 35738356244535)) (node (lf 17047478490) (lf 8855491123045232099428) (lf 17047478490) (lf 17047478490)) (node (lf 3309887) (lf 828753600833699860) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 837764092583657516) (lf 7969903275824812474438) (lf 11476967587)) (node (lf 1646665) (lf 13690830912) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 720650711733633032) (lf 66528037642313) (lf 66528037642313)) (node (lf 981879286095626284) (lf 7453376400973216923670) (lf 981879286095626284) (lf 981879286095626284)))))) (node (node (node (node (node (lf 286725) (lf 1035922481624170540) (lf 909809595080851478) (lf 286725)) (node (lf 12013887651) (lf 1080958476085542956) (lf 936857581124190278) (lf 12013887651)) (node (lf 48933703852103) (lf 1026937269984591936) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 720650714149552136) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42333143965709) (lf 1080966174479351866) (lf 972865486348386336) (lf 42333143965709)) (node (lf 90068884532267569981440010) (lf 954862082686713908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8855491107652069310536) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 8781559980984648679432) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 15436177510) (lf 7453376409769309945894) (lf 1812111379)) (node (lf 11879702701) (lf 900822184887795766) (lf 11879702701) (lf 11879702701)) (node (lf 48384216432660) (lf 1035947767908483158) (lf 48384216432660) (lf 48384216432660)) (node (lf 3252619) (lf 7010528436916257636364) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 837755296893321244) (lf 111063023042628) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 1080990361923141686) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 9372063007504822370404) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 855785094202769428) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 954862086377865268) (lf 7453250302382673575962) (lf 1597575)) (node (lf 125905692565667) (lf 112161729380396) (lf 999917871512141912) (lf 125905692565667)) (node (lf 119311039013063) (lf 16107044928) (lf 119311039013063) (lf 119311039013063)) (node (lf 1957999) (lf 7305658325498614562824) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 136348770959424) (lf 7453250307880231714852) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 7822338320538517733428) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1144026463994560588) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 828743704692031500) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 1080989262411497483) (lf 972878685991010346) (lf 29139004465171)) (node (lf 12148170915) (lf 125351036977206) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1117021358502264918) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 999900281742016524) (lf 3326221) (lf 3326221))) (node (node (lf 17594132414484) (lf 8412634117704157593628) (lf 999913478834339920) (lf 17594132414484)) (node (lf 4362469408) (lf 1116994970222854202) (lf 4362469408) (lf 4362469408)) (node (lf 1876069) (lf 6272523563778688778248) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 8191048005539336503318) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 1116991672695062580) (lf 6125057710773940551712) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 125355869110316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385855918090) (lf 112163608428616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090799) (lf 8191147077034557440008) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187979) (lf 1053954472319729740) (lf 7453340379872779288612) (lf 1187979)) (node (lf 96768634421388) (lf 1026919677798563892) (lf 96768634421388) (lf 96768634421388)) (node (lf 132505178595533) (lf 9371981929517390020684) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121139288) (lf 7453160222693544607756) (lf 8121139288) (lf 8121139288))) (node (node (lf 954848892909928580) (lf 1144050654123114616) (lf 972870984980430890) (lf 954848892909928580)) (node (lf 99517749035156) (lf 1117004865827602486) (lf 99517749035156) (lf 99517749035156)) (node (lf 16644776136) (lf 9150621008329054142554) (lf 16644776136) (lf 16644776136)) (node (lf 3326235) (lf 8781559983183671934988) (lf 3326235) (lf 3326235))) (node (node (lf 6375612447) (lf 8855419025868775440412) (lf 7453376422963449479230) (lf 6375612447)) (node (lf 55531042021443) (lf 1080966172667199546) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 5682272789415183171592) (lf 57731273252903) (lf 57731273252903)) (node (lf 136348770959367) (lf 7305658333195195957270) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1140924421) (lf 136348770959414) (lf 855785095008075808) (lf 1140924421)) (node (lf 828759099600830600) (lf 837768490630168628) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058124478159274122) (lf 8412697192288196706376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372022478413690945710) (lf 909801896486141960) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288473609) (lf 136348770959446) (lf 101166210383910) (lf 3288473609)) (node (lf 11745452199) (lf 139650057355316) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 139652204838996) (lf 6107619411) (lf 6107619411)) (node (lf 17114718431) (lf 828750301761896460) (lf 17114718431) (lf 17114718431))) (node (node (lf 1543675913) (lf 8486313007608072929308) (lf 7969930285327948841008) (lf 1543675913)) (node (lf 32438948806682) (lf 139646433148982) (lf 32438948806682) (lf 32438948806682)) (node (lf 122060489179290) (lf 139653412798566) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309867) (lf 6125039689778361270292) (lf 3309867) (lf 3309867))) (node (node (lf 1319068) (lf 9150638988642703196188) (lf 999903577860980798) (lf 1319068)) (node (lf 98531217821735768226848774) (lf 9150639005135377612858) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720617126) (lf 6125012661583527231496) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1053928084040663068) (lf 101165136936982) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 548875) (lf 1080958477897957420) (lf 8781650060673777647638) (lf 548875)) (node (lf 29140078338083) (lf 837764094462738476) (lf 8781650087062056714310) (lf 29140078338083)) (node (lf 48933166964745) (lf 1144030862041055296) (lf 48933166964745) (lf 48933166964745)) (node (lf 60480320782378) (lf 828752500516749320) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 81000833945388945089052676) (lf 109960223064128) (lf 7674755349754201849888) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 1080962874132135988) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 954875276960628812) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 8191327221019652587528) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 16107233392) (lf 909818391173873702) (lf 10134659219)) (node (lf 16174686381) (lf 981886979388424246) (lf 16174686381) (lf 16174686381)) (node (lf 118761551708308) (lf 15435874390) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326211) (lf 8191120057635816423436) (lf 3326211) (lf 3326211))) (node (node (lf 120409073885339) (lf 8855274910680699322396) (lf 12348883012) (lf 120409073885339)) (node (lf 96114251522628260181950494) (lf 1144042956669141046) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181459523) (lf 9372026979807314968678) (lf 7181459523) (lf 7181459523)) (node (lf 3293511) (lf 1071957876316946452) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 12080701492) (lf 101165405077530) (lf 1335443)) (node (lf 15369347237) (lf 8412670155297269645356) (lf 15369347237) (lf 15369347237)) (node (lf 118761216090310) (lf 1053967664244621376) (lf 118761216090310) (lf 118761216090310)) (node (lf 69826572574823) (lf 747672311913824264) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046286980775231620) (lf 13422362631) (lf 7010555471708161441828) (lf 7527046286980775231620)) (node (lf 26391299309604) (lf 8855355988668131672116) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040845519) (lf 126457528238156) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 7453151215494289850380) (lf 8523800631) (lf 8523800631))) (node (node (lf 3556941829) (lf 1053968765970890854) (lf 7453340383171314171946) (lf 3556941829)) (node (lf 837768498751226002) (lf 954873077803057206) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526426882121) (lf 1144050653250650198) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 7305766414088694906892) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 116558702215196) (lf 118759604682840) (lf 88521223397525)) (node (lf 5570601027) (lf 9150503897146556252218) (lf 5570601027) (lf 5570601027)) (node (lf 57181383442500) (lf 7453115184498247565320) (lf 57181383442500) (lf 57181383442500)) (node (lf 3178857) (lf 7305631311597431685142) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10000375941) (lf 1144013269854748683) (lf 7969732118148251156512) (lf 10000375941)) (node (lf 15503581351) (lf 136350985551916) (lf 15503581351) (lf 15503581351)) (node (lf 129206509478091) (lf 116561655005256) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485287) (lf 909828288926007304) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433739) (lf 14227767303) (lf 8781505953182282924068) (lf 1433739)) (node (lf 4228259887) (lf 119858847760436) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579089) (lf 9372026965513663807564) (lf 132505178579089) (lf 132505178579089)) (node (lf 16711884985) (lf 5903651734897633214476) (lf 16711884985) (lf 16711884985))) (node (node (lf 954862087519248516) (lf 94568469331996) (lf 936849889374634032) (lf 954862087519248516)) (node (lf 531458844581576742) (lf 14227767350) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 50033349713947) (lf 9371999951612480929882) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227941) (lf 6272568606372032331796) (lf 3227941) (lf 3227941))) (node (node (lf 4228112407) (lf 131951865233436) (lf 891817186803892286) (lf 4228112407)) (node (lf 55531042086981) (lf 126456320278586) (lf 55531042086981) (lf 55531042086981)) (node (lf 4353927054535982596134) (lf 6493929528659879837704) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 85771235541020) (lf 6494019608349008805910) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 900799099506311300) (lf 918836587893719098) (lf 936849888300892192) (lf 900799099506311300)) (node (lf 101166882275464) (lf 98961818304564) (lf 101166882275464) (lf 101166882275464)) (node (lf 42336231399437) (lf 131954818023496) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 74773770567688) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 14630871130) (lf 972878685722574886) (lf 5436219409)) (node (lf 16040452263) (lf 9150611980239078457396) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 9371972926716181774420) (lf 14295916739) (lf 14295916739)) (node (lf 140204310388927) (lf 7969714092754625363980) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214764553) (lf 9371756723147742019612) (lf 8781623053369664536624) (lf 2214764553)) (node (lf 102816351084699) (lf 1144034160575987766) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 136355548954736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 7305631310497920057364) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 9372062967922403770396) (lf 972886377069330500) (lf 2617548835)) (node (lf 127007486189767) (lf 954873077803057216) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 7010456377123196321800) (lf 57731273498697) (lf 57731273498697)) (node (lf 1144000076588236828) (lf 7674701301061115166742) (lf 1144000076588236828) (lf 1144000076588236828))))) (node (node (node (node (lf 1106053) (lf 1144008872681259052) (lf 7453205266386399789082) (lf 1106053)) (node (lf 55528357404677) (lf 954857684640202796) (lf 972888577166475338) (lf 55528357404677)) (node (lf 44535120437257) (lf 136347495612480) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 7969732104954111623176) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112709673787525) (lf 119856096297024) (lf 8781559994178788212768) (lf 112709673787525)) (node (lf 129205167055019) (lf 900818887292551220) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 8634031101774372962380) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 1071931485487693832) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 16644104312) (lf 999890383721447462) (lf 10403111059)) (node (lf 1466419) (lf 1080966172666970166) (lf 1466419) (lf 1466419)) (node (lf 65427317923927) (lf 17046683734) (lf 65427317923927) (lf 65427317923927)) (node (lf 3227913) (lf 7453277316283856453644) (lf 3227913) (lf 3227913))) (node (node (lf 981886983818403978) (lf 10469507100) (lf 972886383511928902) (lf 981886983818403978)) (node (lf 139650796044462) (lf 900822184887844922) (lf 139650796044462) (lf 139650796044462)) (node (lf 15369789635) (lf 9372063010803357253738) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 7674755343157132083220) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 1026919680415924276) (lf 999900282681540634) (lf 1089541)) (node (lf 99517413499013) (lf 9150539918246993887276) (lf 99517413499013) (lf 99517413499013)) (node (lf 972891882211819656) (lf 1080990361923141696) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69826438324303) (lf 7010528434717234380808) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 90119) (lf 1035937874518523976) (lf 855785095276511268) (lf 90119)) (node (lf 97318390292645) (lf 8412670159695316156468) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 139651667968076) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114800375) (lf 666609717644263436) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516339626131) (lf 1144040758518464614) (lf 8781505956480817807402) (lf 99516339626131)) (node (lf 3557179412) (lf 1035937872303685686) (lf 3557179412) (lf 3557179412)) (node (lf 5973385289) (lf 131956025983066) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 909804095509397516) (lf 3277079) (lf 3277079))) (node (node (lf 720662262378037388) (lf 9150539909450900865052) (lf 130854232637544) (lf 720662262378037388)) (node (lf 14161600707) (lf 116560715481146) (lf 14161600707) (lf 14161600707)) (node (lf 1876194) (lf 5903624711100845686792) (lf 1876194) (lf 1876194)) (node (lf 3162479) (lf 720658410730946582) (lf 3162479) (lf 3162479)))) (node (node (node (lf 188423) (lf 116557292929078) (lf 8191102054232423186464) (lf 188423)) (node (lf 11208532105) (lf 9150611975841031946284) (lf 11208532105) (lf 11208532105)) (node (lf 120410416439491) (lf 8855392028460266979400) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203773485231) (lf 101164197412872) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695919) (lf 1144030862041055243) (lf 909817291662245924) (lf 1695919)) (node (lf 7449468971) (lf 8855419039062914973748) (lf 7449468971) (lf 7449468971)) (node (lf 8855378520966094717072) (lf 1144030862041071700) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69826438225983) (lf 7010456379322219577356) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5838921751) (lf 9150359765465805717532) (lf 7305766433879904206896) (lf 5838921751)) (node (lf 16711622837) (lf 1117009263874179126) (lf 16711622837) (lf 16711622837)) (node (lf 50033282596890) (lf 126459138850916) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227943) (lf 8191029990041315360788) (lf 3227943) (lf 3227943))) (node (node (lf 35736342749213) (lf 8634103132980131954716) (lf 8191264200311683235902) (lf 35736342749213)) (node (lf 97926681115941660810297348) (lf 139650460008506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941383) (lf 7453160220494521352200) (lf 135805726941383) (lf 135805726941383)) (node (lf 954848892238331932) (lf 7453277321781414592534) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 352267) (lf 981886982677020730) (lf 7305766425083811184672) (lf 352267)) (node (lf 32438613270563) (lf 1035926877187260468) (lf 32438613270563) (lf 32438613270563)) (node (lf 42336164282380) (lf 8634103157169387765832) (lf 42336164282380) (lf 42336164282380)) (node (lf 62129789599792) (lf 7969885227341442498568) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14026940557) (lf 1117012563684425818) (lf 855775193229410342) (lf 14026940557)) (node (lf 35737416622125) (lf 9371981916323250487348) (lf 35737416622125) (lf 35737416622125)) (node (lf 981901281160872082) (lf 9371981933915436531796) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2089209) (lf 7453223273088327909388) (lf 2089209) (lf 2089209))) (node (node (lf 48380659286036) (lf 954848888547098652) (lf 891817192172601406) (lf 48380659286036)) (node (lf 102816283967642) (lf 16107044918) (lf 102816283967642) (lf 102816283967642)) (node (lf 105785658223678075989245982) (lf 8855473108646722584676) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211583) (lf 720657311219318804) (lf 3211583) (lf 3211583))) (node (node (lf 2886000675) (lf 8486313016404165951532) (lf 114356189265988) (lf 2886000675)) (node (lf 1035937878814244998) (lf 1053952271081603136) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642341) (lf 6051252706886319079432) (lf 66528037642341) (lf 66528037642341)) (node (lf 94567328645164) (lf 909809593067536406) (lf 94567328645164) (lf 94567328645164))))) (node (node (node (node (lf 1597573) (lf 900818890580885556) (lf 7453223280784909303834) (lf 1597573)) (node (lf 11611185315) (lf 1116987273641459756) (lf 972891875701358672) (lf 11611185315)) (node (lf 57730333810761) (lf 1117012562409111616) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857656139946) (lf 6494001586253917896712) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 95118293049477) (lf 125353654517824) (lf 7010510435711887654948) (lf 95118293049477)) (node (lf 8633913991695816810634) (lf 8633977045384704884788) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 13690912844) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 6051198665889813790732) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161240211) (lf 17046757502) (lf 7969786166841337839658) (lf 14161240211)) (node (lf 3959873587) (lf 116553870213174) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907527) (lf 1053968763756265558) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195149) (lf 101164465553420) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 109961632350236) (lf 936859785516154954) (lf 18143888236565)) (node (lf 35738289045536) (lf 12482773050) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504007331) (lf 5682227753418909384712) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 5903651740395191353366) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 1080962874132037639) (lf 7453376403172240179226) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 1116987273641639980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829040083011) (lf 1117024657037197376) (lf 58829040083011) (lf 58829040083011)) (node (lf 110621361574202983892762670) (lf 7010555456314998652936) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385055) (lf 13691314252) (lf 999900283352629284) (lf 385055)) (node (lf 96768634470564) (lf 9150539922645040398388) (lf 96768634470564) (lf 96768634470564)) (node (lf 101553901283135817486237712) (lf 9150611993433217990732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2039929) (lf 6051207673089068548108) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 1144042957541720170) (lf 7969903260431649685546) (lf 117108525670533)) (node (lf 99517816152213) (lf 954875276826345526) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354006204616) (lf 8855464095949909688410) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195163) (lf 8781541968785162420236) (lf 3195163) (lf 3195163))) (node (node (lf 87971467526284) (lf 1053928081825906716) (lf 972881979022803006) (lf 87971467526284)) (node (lf 1017928978064261315) (lf 9150539925943575281722) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1876132) (lf 7453151213295266594824) (lf 1876132) (lf 1876132)) (node (lf 3342703) (lf 7453223278585886048278) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1237127) (lf 126452897726518) (lf 765699904562872352) (lf 1237127)) (node (lf 12416589989) (lf 9150638997438796218412) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 1026930672914841672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372026984762366017710) (lf 7969849198544423469064) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214731789) (lf 1138774) (lf 7453250308979743342630) (lf 2214731789)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 126458065109076) (lf 1728595) (lf 1728595)) (node (lf 69826371108926) (lf 8191048000041778364428) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 10134634630) (lf 7527082315773431414812) (lf 7453376415266868084784) (lf 10134634630)) (node (lf 32439015923739) (lf 125351037157430) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 139653278580836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 7010456383720266088468) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 8634112140179386712092) (lf 936853183077679166) (lf 4362346513)) (node (lf 56630151012419) (lf 9371972912422530613306) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108016365720846534) (lf 675614717875765256) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 10469212171) (lf 909828289865531414) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1400971) (lf 1035930178205564986) (lf 855771897110446112) (lf 1400971)) (node (lf 58827831861283) (lf 8855274923874838855732) (lf 58827831861283) (lf 58827831861283)) (node (lf 114362968260748) (lf 8634112164368642523208) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507191877809) (lf 7674755336560062316552) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879587985) (lf 15301959780) (lf 8191210143922015158310) (lf 11879587985)) (node (lf 62126769446929) (lf 9150666023434607001652) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972254741) (lf 9150666041026793046100) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 7010510422517748121612) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 1053928081825644572) (lf 999903583229689918) (lf 50031738724379)) (node (lf 69823350956091) (lf 1053967664244621366) (lf 69823350956091) (lf 69823350956091)) (node (lf 139652943790286) (lf 9150639028225121796196) (lf 139652943790286) (lf 139652943790286)) (node (lf 3350935) (lf 7453232284685629177876) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 94562295398444) (lf 909835983359918150) (lf 12013838499)) (node (lf 44535120453701) (lf 1117004865827602496) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 7305631303900850290696) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 11543830572) (lf 891795196571336726) (lf 11543830572) (lf 11543830572)))))))
set_option maxRecDepth 524288 in
private def p37875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172c8a244b585b2072c03a8a03096a1cf45b78b0f021605a482e81e703d6067406681850b021cfc36987c50eee0e3239ece3b06ba0dd458244b585b201640e58075073a2c3c0858b231c763c2c82e80e70072079c0f5819d0202061489e87410e7e1cf43e087c50f861c5c395871d00d2031425a808e96470b6402c81cb00ea0d749934b0f85b2016403a8fd11d8e0d7495e82a925d20a12501cb0f0ace2c8c37c8b6b05fa0b0c501538fa71e40941a58fa4a71f01d40e5938b271b438c86f8fc91e020b3c1ae810b05520624142931da63a1d0a9c5c1cb00ea016416c834b1fae375c7e88ec701ce0d740fb803905520a1c3b187610ece1f043e287ab0e2e1cac3b5872500d203141818301011a02440ed83fd090e19a425c84691f62400408084d6a7131eac3be4b6f85b201640e5933516de4af2993d2bd03124c9c3ad4b6f8eae1f043bc4b0f8ace2c8c5b7837f06ea2c3a9c3d0eb06963f7a3cec77f0f394e16265847aa7071f0c39e527ba57a09ec93d538180e60384156804101194dfe3e087c50e9e1d5c3b5821d048a4df62f58302a62f005498b875aa6f7171c95f537986361a429bbc46b19614bf697e8286a6eb0bac333454f8a9e1a429b9c4ab0bd14dc602c82448e5f1cbc062536f82064db624f80d8a6d7139c926536982064d9e25080d8930f25c41c18986a6cb07bc1215363861603629b0c34b25794d7e3c38712a6bb4b1c3c4535b833a078a99ec3b126794b3e96780c4a6b30b4c95e535782064d4a9aac7890f2b1f143ca535380fe0b7c06c44638102118a9a8c055018a1ca43e1871300d2001c95f4311862203620f2c0ff03c9119e0408466a69f018417080d8a69b072c03a810b06964b429a5c6b50d214d2601c8090a68f039c2488706a687122402a83b126854d1602a934388160f8a9a0c79f097d1cce39980c4a67f031439487c30e2601a299ec60708914cee97a87a28e0f104402a8706a6730a9c18053378e52031295fd2bf04894cc699880c4a4d3014c934533586ba0e22999c39d06094b3e9678246a6631cbc3bdc7bb0ef51d6600a80c50eb21c0a997c7ab0ecd4cb606b84daa653072c03a9328a657043c0af47918efe1e42994c38903061df4993c7ab0e894c9639580c4a4b3031426092590e514c8e97a872085030d74140532185c60e5a98fc07705014c763dd8764a6371e9c3bf8726a6331d9c3d58724857b01ec07a82bd25dd10f6141843d0ece005498bc7ab0e154c5627185390a054c4e39880c4a623059419b527986360cda3afc75f24f20c02987c1f725d74bac95e530d8bda1b12985c31f070e0d8a95bc0f3256d4c2618d8362a60f138c348530589460362981c0f12599057e02f815ea6030c6c19a52ff85064bf606287590ec14bee3e1875ea5f307dc2e58248a5ef1f043ab52f58f821c5a968c057018a4b440ae52f3820207aa978c76125ae0c0a939c04b24e51c7e3e2871ea5734ae418152ef80a2029a976c07700b207dc96f92eb85064ba63aa92e78f8a1d82967d2cf0ead4b9602c92dea59b01ec02480a68e23012402581bc8e1b1e4406287110e651c063a9875b0e021c34389878f25991cb639680c48e0f0314394872d0e021c1c389878b259b4b3403452e38f821e2a0b1c05f02c54b863ad87ab0f1d4b7e0fb8244a5bb09ec5f052db876214841f4416181b200a40b052d98e3e4b5e3e2876aa5ab0204969c49d01b14b4639a92cf8f821cb23b7c70d0edd4b3600483e293ef18d44fb52b780f606d495b52cb8f761d0a93dd27b06014b169628752a5931f0c3a952c78f8a1cfa3c3c7c30f0d1d663e2872a832f01f40cb47378e6e1eec3ac52c58f861c4a935c08124d54b0e386875aa583162430552bf8eb603143868730833701f40cd52bd83ee090a0cdc11703354aee18092b9818a1da43e18728a56f013c05352b58d461b6a959c6ab0db54ac6259847aa55f01f40cd52ad8d461b12955c09b09094aa635285f50d854a9e0bf81a6a54b1a8c36e52a385ea0e82950c0d70b014a7e1008034a53b1abc36e529b89ce154a94cc15706a14a5e08f811d0d3d4a561b9837506560a72949c02f00621692948c20905d60a72947c2e905354a3617f81df074d4a2e173829c89bb115423d44d389a6033426e52898d5e0e0c1a7528789c21402942c1ff03fa0dda941c37306ee01fc0fe82e905394a0619f8113028949561da9254997b020425283b508cd32e665c8cbd0bd617dc6624cbd999a17b46614cb9997e32f42f88cb8a4ff49fc74484091ced49fe93a8e8d081a39d293ec30324f71d4c93cc7c30ed149de066857a8eeb1f0c3ba5275883e101c73d43f380c60fca939c05d01f201ba3c6c78d0f761cda938c325068549be06880d5006908060ff82010d3d49b603184a507e549ae2538466a4d30d040a2526780ba0404216806ea4cb12bc06c52638d721b42930c0f903c9497e0878146a4bb128426d525b81fe0c5292cc7c30f3d495e1728664a4ab0204252845ea4a712842bf5251846616fa927c49f08520fca926c4410aa1492e101829aa493110430752478882155a922c5db2465490e35392418a661b1a91fc11f032948f6671852b1a2548ee35486c6a47313bc2788034a46f1b1c34483348cf30bf433c5235863e0df41b0523384060b9c128523196ba14bc599522f85fa0aba916c4bb1969) (ReplayFast.packedGroup 6 0x942151c07f05450a6e03f829a853b01fc14e429f80fe0a7a3bbc07f24950a8603f82a087eb018c1fa406f80ba01ba054c07b0151029e03d80a6815b01ec056476b80fa48fa0cac07d0329064e03e8192833301f40cc43f780c60fda1fcc06307f11da61da926c8ecf018491943df80ba121c06c82f12222123c24c83de8ebf1d7c14147618d661a423adc075020e067c0c147578b4200d2062c16301891d4e07882bf25991d0e02c876326fe1d8239fc2a91e411ce639c81a1033e3aba39cceed03463dc239ac2631ded1ca616787288e6341b40cf8f888e5303ac1ce83008adb425421485c721150f7614187670f561c949ad808c871b0aa41538ef6850b01dc0e5835d0e7e060a122d2d70ec103161c680c521f6456481d912f1fda0b3403a81f7048a41e407582851e620aa40d082830ece1eac392808d008215b2142d1792076091483c83dd009203c4166805d25da05ac03791d508560a148ec43dd854e098c863424580ea091479883dd0adb431c131917887bb0b3403a81f705520a0c3b087c50ed61d8c3e0874f01c201049768303043a17ac8ec424581f20b3402e804922f2098c12290c700de476407782a723a64bb421482858b8e471a122c04901f207dc166805d04c6431c03791d9054e4bb42e38283238e1d8421487c523a61dac3388302818b031481690e3223a3f5c03a81cb06ba042c16c81f706960a1c3b087670f8a1eac3bb8745266a060c0ed819d24c2418a062c2cf048a0a142b690271fa23c2c03a81cb02160d2c06290a704c6448a062c0e100b201740f782ad0082090c3ad87530f561f0c398870b0e4a1ce43b480c5002a02440ae830307520f7425b913b249e44f22b6c2cf00ee07dc2b68fa51d8e0d7414387630ec21f043e2874f0eae1dac7ef82a901c207dc02c82631f7e010496f8303043a17ac803456d869607dc03b8059059e15b476d82a925d515b61a581f700ee0164167835d0e510a1616790df204a3f24780807703960d7408582a9050a1d9c3d58745030606740d0926120a90f7e8858429220d0916167805d01e201241ef8059048a409c7e8807503960d2c037856d20ba03ac0b59123227e098c216842b2286429c89e913b03de122c9bd456d80ba03c4024806f0216016489187350ada1d6c07787ab227a1ce4933842902ba44fc28d913a8adb042c03a80590e6a1d6c3d587310e721d14062815d090e079c0ce81850a9615b42bd91408e6b01641319365214d091616782451f4a0d2c0fb807700b24af43ab87c10ec60a0c153901f04c640c2122c1f700ee0164167835d050e1d8c3b087670f821f143d587570ed61d1439a80ef26c207dc02c804901e20b3c02e900100de401c21482450e7b171c7fe473586ba072c02c82cf257a4e1c1a5873504c63ec47df839d26711cd639a80f1259a098c15f43df809203c402e90df204a3f2402b83df016a03bc075910b20aa499c886873d0ec61f043c5806f07fa10a488291070a360eac1f0473d9f92042c1ae807701e20b3c14382850e7a07c417d819d21424ca4131938687bf3f2408581cb21be0d7403b82cf07be06740c187430f761d9414381f11407428425ac26321d50f7e07882cf259a1cf415287610f8a1dac180839d07bd0e361c684b51cba3fb40b48167140641e2582c0f708f5280e1e08f908e2f01d450144b5871a12d487190df1c52409438b8fc88efb1b4c2be4779833a079a39ec07700f60a1c14281f1054a4bbc85047178216072c1ae8077059e1c5c0c1819d02d2415407981e28e571cac968815d0ae21ce49c4838e8e5715bc2b69331071d1c5e03b87430f761d94142816902ce0a9482a92b71efd12d61c6805905b212d41a58fa51fae375c7e8807506ba07dc14387630f821c5c395473580ea06740da8183020e3d4a395c0e71fee00f4034841d200d12d616c8059096a37cc8138fa500ee07dc0b492bd202e1d5c0b387c11ec61d8c95b82a5050512d616c805900ea1cd47e88e3b02d241740b38f81078306d40f3438d87820e3425a90e321be38a48128f01059e01dc1ae80e700720aa414287670f561c94046819d03420f7a25ac34b27163e921c6c3c1160a0f0425a8075071a438c86f8e291f923c04167835d01ce00e415482850ece1eac392808d02d206741efc1e720a90e360e5807500b20b641c68e43223a3f5c78b835d03ee042c06e8039050e1d8c3b087c10f8a1c143ab872b002a092406283a907be1704243915f07f7018c1fd438d85b2016403a838d0e6b0d740fb8729850e1d8c3e0875725790e3616c81cb00ea152c7e88e3b1e16039c39a80e702da44fc0b4905d0072450439e9141071a0b6402c81cb00ea079c0ce8729269a121c24b848d227644f437c8101084e136a394c56d018a1ca437c87c316ee1c7417e808c8e7b039c58747358e7a15ea1c6c10b05b201640e5807516460e343bc877d0f821eac39a873102ba15b40624b2385b215c42b7934c961f0b64587934d0ae22dea587c56f16f50f0687d9159207644bc72e8fed1e620164166807503ee039c085803905520a0c3b187670f821eac38287170e4a00540348091078246ea25ad38f096a2c16812902d1db6409c02c82d900e60aa498744b5a71e01d40e5938d039601d416c84b5223a3f5c1ae81f70216280e0c4873fa63a0a1a39ec059090e12ac25792cf2276)) (q (ReplayFast.packedGroup 6 0xb2c97292130916123c9088fbf21a205ac21590d4a42307dc15392e924320e528fdc48d092e40048fd816b0856484290cd2130ce2486c3799218a5e307dc165800502163efc80382a70e860a0a7cdc469097d3e5e15392e89f2b109c2bd83f3076e15a27bcc4871f2e123c7e48f9a86bf07040fb82cb06be03c46df819f020e4b3c3adc35b01960e4a1afc1f705960d7c14182a71ef2098c3ad435f86be3de66df816526690d7e1bd804900de098c1af875b9ef205940b18fbe86bf0b2c3b192f725ca07dc12186b30eca4b2c07582a725d23e540b2875b06be0d42842c1b9014d1cfe74385c51d0902d61ef81f700ee03141bd80b501ce1cfc97c873f016a0f7c06281eb0196040484280e703ee0b2c03b837b26564bc40fb8ec70392042c25a82870eca4b2c3bc8182a10b07dc1658b05210a3abc0b392df82c63b1a842c7130e3a039c15480390f7a02349748069034612ec7cb4b0583ee4bec97743dd81ce0b2c03b82a900720f7239fc0b501ce0f7c062924b26723dc48369085019603dc847932b1f62042c0e481f700b20b2c03b873f054a2c140ce92df25df12d414352df8eca4b9c965932503061234247835b21264bbc84b473f83ee0164165807705064ba4973866f264a1cfc1cc5085a49603141ef80b526723dc49958fb102da42449958fb100f6039c842819d25be0a9c82692e186821b3c1ac52df821607240fb8059059601dc3dd828325d21d9497392cb264a060c970835b01a60e4a842c04f01ce07dc16580a7210a0a94826828300764b7a99cc16702c63ec299bc5c107f54c763798582a59f060c98e8286a42f0d6c0c1508586822c8c1bb8a028ebf423c247873f891a425c3799092871b4bd403440b587be07dc03b80c506f602d41c68eed05520384967438d8e7e03846d78f371e4207dc1658263071a3bdc14180470ec61d3c10e85ad1e891cfe0fb807706f61cfc9788dae8e7f0dec07c90850ebe01340379217233e10a439f9333a42a1eea90bc73f242d4bbe3798396a42f07dc97486712345421607c81f705960dec1319261071a0674141932f0e4a15b401b808d26663bda2b6d2ef00dd02d61ef82cb24963804078804900de0ff42b680b501de423c2149085212a422c1d585c7249e4b922b6d06d01e207dc131904d212a0a9c3dd92e90ada19c484751fda42e171c8fe5215a346171c8c9473d8e7a401a909d2130b8e17148fd92ed24294cd60b18dd6a6670e8c850533187564c5c9725329891648fa993c3ab07c515b6024856d00dd4c6624f83faa61f036c0f552f99dda4bc615492cea5df07dc1c692e905960a0c3dd8f9925223d143a180471e6d4bb617892eb895a03623afc1f7074601dc850875f05523bda974c2cb25e20a0a970c4870c6203641789096a5bf1d0c84a52db8f3e12f296bc6f30b014af60178119068a08fa7e4c2f101b13e6686b86710b8e434c21490d09f2b3e6433885c71f2e10a47ca44b586b60e4a1efc4b520aa0f7c7148f7f82de3dfc99581691f912c160278b05014d280e1ac86f707290f7e25a905501d60b2c06283df1e020aa40d08a03252301040f89105811a4c6414143dfa0aa012407880eb038201bc8828f7f07be43aa885c19d2605428603b82a703e21d7a1efc0f100f60b2c03b8263265642847e482a703e2015c14192e707be4c9225ac0c525223c041bd92d72142442c7bf84b5257a38a2885d0eb06f63c0496b90a101c20aa416580772656098c7e48e2900ae072401c81eb0202442c0f3819d011a1c8438e872525ea1ed43b7806909720c0a96bc0e10552075403b81f1259f0e8c3af52cd839a1ed295fc2f10dd20e62948d2911c524af41e08f7ea57b059c0b18fc8a56f0c6419a529187823dfc882d10521d54a3e10d874f0ec5441616582632142443c15381f1008a0a0c3b1874f043a16b4882528b82021352940c4bb08e549ee27183c90a0149d69958fd0a4db041c142526781e207aa92ec247249f4b841f14b05960a02ba925c0f303d51cae0e9872aa48b016493d475f85961d7a91fc059257d48ce02c92cea3ab01e49a3470180b61c02142c2d505090a0603b8280a3a7123426051c7859e4cca8ddc0792679443616c934c8f8b016c97c47c389264b6a3e0c06326dd1efe24593448f7b01cc9a447bb85a64bb23dbc42124e901a602a8068830701d40c1424380b2090a048c07301210a0e03b8282830b01d40c2418980ea06221f2c05b07c90f8e02d83e2811b01cc046444580f211121f0c05b07c10fa602d83e887cf016c1f3418780ea061a124c0590491091e02c824682bb015c0ae444380f2110a223c079088d023e039808e812701cc049428780ee0a1a224c07908911c163e087048e9f1f043a747b58f864cda37fc7c30dfd1ece3e187b68f271f0c3c9477f8efe1efa3d6c77f0f691eae3bf87ac8f4f1dfc3d347858efe1e123c1c7ab0f791dce3d587b28ea31eac3a843238f760c8a3a4c7bb0e911c0e3e287028e9b1f143c1470f8f8a1d32191c7730645005638780148e171c2c00a47098e120052382c70500291c0e38180148dff1bfc00a50c786ba072c16a8388a07701649ac475b83821d6a7c8c07f25212dbe03f928a96d701fc9474b2380a64a02587c10124b9117e040845e815f01ec05740ab80f602aa3c5c06124891186040846088cb0204232425180c2) (q (ReplayFast.packedGroup 6 0x36fc1ad8107259d44160d083dd04be3852871c5950b6d437e17183928c87190c31050858cfe0c52831c1c103923ec2821c11906ed280e16981f700ee0164501504180ba01dc03d930301b20a9424392fea05b37cc813c265206140969958dd6a03f45e40fb8285020e3e22803c05f01b13f5e0e581c120f13f460028fbf81fe07aa7d2c5870b653e6e1ae81cb030502d605a90ea9f2f0b8c9b44f85828e053c08983429f0319943318e438b36188a3adc3ab07c11d0e32280d8816b0994002c005016a453239ac497247d02d600280b5224500de25780368e4312ac1fd4631859a1714336863a87cb0bc493243df89560fe21e0c5950c450d7e2cd85e4816b001481883c103ee0b341af8005016a0f94021918686bf001481880051e4202d400283df1c9e05bc0b4835f1f110f7e05a81c101d60f04166800501e201240378631018b03141afd32b1fbd03160fb807702d64684215842d242a464c994919e806f1bcc7bc4005818a0d7c00290e3223a00dc83183df1f0a390a1efcf1721c60b4c81690630342037c1ee826321610f761559290806f447478b80371c86037401c915d22c60b4c20e80690e264b2458292e5019e034c0658f9a806f44741698f1704c64984858819d05564a440719161037a49cc21491630f76171c8af400586be03141e082cd07ba00148138edb03ee00dc7b1932b1f4a0f7c0b48df287bf03ac81381f7059a3b6c154828304c6407c0208743208500de07581a5007e0f7a002c005006e15b60b7816924ea3e0201bc2cd03ee00dc01c83e4806f05bc757932b02d23b1a002c0eb000a3c2c71d81a104c600dc02090a6896f11c40474037859a098c8a190a703de0ab404687210e4a1d3c97b876f043a4df49b840058e6a00146d780431ccd0016002803703ee070403a80eb059a01642b682a90342010c14192e7264a03ac15481f7059a0a0c997872501264ba425b84728e6b07dc16683e51b5e4b7c16681f707ca0594757804b021615b639a81f7038203ac166820d2142076c967875b0ad90f9607581a107bf0aa488243dd87820b341af83df204e3b6c80b81f7055203841418763265e4bd439283e51be600e403487bd25d212ec1ee810120810f961319261203e067494843df87820b3402c835f018a02d4785905d01c20f7c71d83e500ea07249798f0b007244f47cb87b50e263efc0344f97890e123c246914525ae45021f2c1631fa10f7e07082cd04c64984853819d03de0ab4020808d0e421c943a792f70ede08749b883030bd6450a1e0d02507be437a1afc3e506be390c1e090631f0b05bc0b48f8526563f5a1e0c16307823f5c0b38f8486bf0f941af8e3b1f2e3e049958fd1078205a482e4ff78ad2160a7dfc42322853e6618d83609f2f058c0b38fd086bf0f947cb913b1f2e03ac842835f1f324cac0ba81692006401c9958ff7054e4b847df4ff783ee0b2c14187bb25d21d8c2f992f500d200f47fb513b9be644e60b78f63265605a47d250d7863e0d8a7ccc16f02d2058c7a94f9787ca02d46f9901707823d8c0b181671f490f967cb83e521c64474169804901e201bc13183fd085245748b190b122be16b402385c707561eec97282a50eaa02ac3a6846907a90f967cb804901e23e6486f82cd07c940fe16685c50cda49f49b843e580de098c1fe842d085244e48a190a7227e44ec02385ad03de171c1d593710eaa1d743a687910f5a0f5c1f2852b0c013e667cb804901e242147cc806f04c610a4821901f207e0a9c86ac5c70f7542161ef90249f2f03147cb90e322c201ec02e80f1210a40b403a911d05a60164024806f07fa458c9339063038203b486a82a5015611a43da92daa1ab3e6c3dd50d38a420572842c487091e036417891649f3717142e3916525da457a7cbc0c51f2e437c89e80ef204e01d41668059009203c402e807b00de098c1fe9143214e19c47cd82a5015611a40f5905d03824214868c7b526814216243848f01b20bc48a24f9b83de0b34181876d0e9e44e402385ad04393e5e7cc9025208207dc07782632086407c3388f969f3301941af4f7985e2199239ec137044200d2318c3df016a0754024806f0e7a10a431893328e7b012405a80eb038207541ef81f700b20b2c03b873d26264cbc31882828e7b0124037805d00f602d40628f7902e2467c8d0848b0856464a318c2a521090d7e05a83df018a0d7c31880cb01e203dc73f804f01d607040fb8059059601dc39e8a03a6264cbc977473da656375c08581c103ee0b2c246848f1d063a1c379839b06b60ddc9678325065a06740a24631818a0f7c05a835f26561cf46eb80eb038207dc02c82cb00ee05ac7408a031f3239fc9958dd7021618c49708e148c63121c0fb8059059601dc15387bb05064ba42e087630cd218c474382f10cca1bcc74184971ce6109c73383f5008e0ea43824f9980f607dc02c82cb00ee1d4c501d313265e0a0c14382a706b638541a08a028ea7121c245848f1ce63a1c0318fc88e7b4cac02780eb038207dc165806f04c61d4c0ce92f1259e0d6c7cc8429085a1cf43dd82a71f7e05ac86a473da3fa05ac39e4f9987fa01ec07581f700b20b2c03b90d725ca434498987b5265e1e7c14182a5054e02ac8698f991f35435e07582cb0eaa1d7497387a705060a9415380ab21ae434c2348671098543468fd805d01d6) (ReplayFast.packedGroup 6 0x15662b78558a0c713b4288436586fe0d9282ec07300ee0ac282ac0a5209b063c0de504386320e0c1a850418d3216da81ec223006940c61498376a05b14ac28150278c56183a812c5950c39407e22a8562a013063c2b25005862e0cda801c6a30d8d400617483969ffb140c34386c69fdb1a142d74fd7827e14427e8c5990b2e00d27d3c4ed0ac50c4618483109f471a9c3634f958a4e1b1a7c4c141068d0ac617e82b09eff04cc0d54f718a561b1a7a9c23306853a1e149861e9d0b16542dc4e818bee1b0a73fc29306e1399e18d83669c2b07f414e4e018d421b1a6f9c6f106e536fe2c48610960b138c2ab4a0380b21e3c97192c30e5a00349b8478d80f212543da477b80f603cc06c41cb839607243bd41cb83963e8c0e8903c8397073c0e581d31f4d1dee0e681cb1fe51d9638f87888eaf0ec4208875387c64d7c034474f895615742bd473582024d9a398c0570a421f0c3c6815c8adb00f4073841d00d10f762cd861c87130b3c1ce931327120e221c5c04901510af6172867f0946198208bc11702bd0a1606680cb1ef208062cd866283bf19ac2e1863a83b304741928192821b1a7c10080350b2e08fa062c0e3008611c404840b58326065c08f856280cf0a9c0f892e8800b001403391231c763efc2b6905c80cf001405a80c501b6043407280e900ce03740f5908f1dda41b480b82d303ee07640ef932b1f61077e0b690910e7e41e417190950d021b3c18a86fd054a1ba43dd85c5212d076680b8e871ee2076483c815f2086437a0ecc10706ba0a14143819d02561d8c15e874f209a086c15280a70036057a086c005205a0e2c06280b5000a04341ee81d91c9e031406d80b5000a0984025806f08521cc40ef915f1f11077e06280db009601bc2148005016a0b8c90a87bb054a02ac265831483b3036c1328e0101be077c0ec8daf204a0994085816b203e3a0472e82e304be3a1470a8753132e1a048b143dd85a607dc6df82650e6a10b41ee473581b601bc024915c821b0314002810d01da3dfa086c005021a0e2e98780c4821b41b41328e00818b03147e8810d2272405a086cfd1018a02d40029001021a0e2c3ab932b20c60b8c08182d30e6a05d40b49003200a2c14501871d090e126c24b90091ffa19fc3e08427062a135c03d82a508d21ef47634735a0c60b8c08182d303ee01dc7d8909302da42445018735090e126c3e08427212e00b433f83f523260c523abd32b09420b8c831875702ea05a48018a030ebe1bcc80484991f2a3ff23abcfb11cce05b484884a10b021bcc84b84991f2a422a1c5c005016a03147e8810d20020e2c9958fd702060b4c0fb80591fda0d749088287090e4cbc392875702ea05a480190050936125c8048ffd05ca19fc3e0842700f6135c763846900720684047475786ba0b4c0fb805900ee3ec482a909287173f4400280b5018a04341c5900086bf19941af86628e2f168c3ab438ba65612847eb82d303ee3fb41ae82870eca4b2c3bd87170ebe1b4c1c581db030e1df62a5857a8ebf12842c0471783ee0b4c1ae82870eca1dec7d8810b06961c5c1c7854b0ef9043608690010ebe4cac17190631cfe05a46f98a029cff0b8c7a98a028ebf4004995810d05a607dc8318e6705c61d7c0b48e7f0de60e623afc48720c60b8c7d8875f02160e5c2c1835b204d043608690008e5717442eb869e821b4cac7eb82d303ee016403b8fed06ba48440868df3021605a41a587170e56424a086c1f705a63fb41ae82870eca4b2c7eb8059242215ac818904103b60a140c3810d0aa141060fb82d306ba0a1c3b2877b090e3ec4085834b0e2e0e3c2a586d30b053fb683c81691fd940c616981f700b20d749088287090e1d94965877b218e0e2c1a586d31f62160c2a58189030e15a4082819d034213b40a3804f1d8d409e2a58716a003058c7434f53a11e12348494e879d0e3ec40b78f529d0f059c0b48f708e7f07dc169835d050e1d8c97b873e9cff400424790089ccf0b8c5014df3a0021234802473f869640ea062c0b505a607dc0028fd1018a37cc7008dbf1be61cfc0e090271cba4cac6eb816b1d020b8c50184871cce3a1c24d84991d063e547394e6785c619fc3748f808ea70b4c0fb805900ee109c7398e670b8e011c998473f9c9e39fc8138e5d05a61cfc07a87528e7f0b4c0e0873f0ea744146d7473f85a607dc02c807700f61d4c992931325ce4b0c14182a5227a1cfc9b85027a04a407e0fb82d306ba0a1c3b2877b02160d2c14281db218d36fe70081c11b7e45140b2911d22993e26776904d212a422c15590d48e6b425484590930b8e073439a473185a607dc90a917925ca0d748fe875487bb3e2483681712341031600282652062001405a80fb07ba0994025806f05a641b40e080c487bb409c0dc826101f60b4c132873105c6407c39c83dca03f0b4c0fb805920da070482047318e62407a85dc2e306294156085834b0e561c5a1eecf2107ba42ea7bfce7f04ca467a05ac0b51c523f447bf9054a4270ee41db869ea42301dc16a835d25f947f69738286a3f74b149b85193854a17043dd5165a70e45e28b1c4d3014a0c528b0c49f07e9457e06f8f20a2bb3c8406f906ca29b39749368dbea28b36fc0cf8e00a287138c2a85141885601ba891c265224544fe24687b4a27b0b9489dc67d062944766eb932b21be)))) (q (q (ReplayFast.packedGroup 6 0x1e543aa45e787fa0354064840f243e489c26d80d51bc616022f1c5e70d26178aa13c0c903d55086a10841d080a466aa10d1850822463a80ac00f07d13baea10901503463baaa10c1a5033e3b62915c4550c3948161fe9204a41f0294242520d89da15ea902c7530a8d3dae0f794169d270ff43a9853e9bc71aeca104da18762110a42fc85f1b42068c6f1485f834a067c6cf47539d26217c259806300ba10cc45840078026001c3a94e9390be03547b58e92a233161c2d751178d5a1b727bac15502a21d62749c06300ba3a4c90684231cf13a4e20584091d25217e7ba885ea2273f0470b8169209d442646d85311161217e42f910900be402c46d8e8f019207ac0b49098a213217c46d91091d1e017c06481eb02ea3ed2884c8db10be05b474750578dee0e62747c06300be01747478ddd0a3639e2100c5e50402179a7e6c6ab0c5e1b627bac0d51ed71bdc2c04dd19ca605ac6e8485f81aa1bdc2c0885e9eaf05946e84f519eae05a40b78f509eaf3dac0b38faa90bf1b3c42f80d50192469c702c6fb09b5238e0b4907290bf1bdc06a80c90a7a160442f8e0503d6238a702c0d50b023f34069805f0046005c1cc885b1c0a3dd40b790571ead381602f805d1bba0d2c73048e380be01747028f751f69217e47186f701aa16047e6806300c20174a13885f2226481433f826e90bf03542c0805f10bd238e37b80d50b02017c88486cf284e217e42f93b911c53dd60648023002e059c0b481eb1eea415e1ab814a9f9b0324030805f00ba38b47e6816903d6415a884c0d501a6018c03085c10cca481488b91090b864462902d205241a171490752058b8e172c915511380c6018491192050b8e444aa13c0d501a6018c03086b90bca179c37d8200a84b0e0c94e5423831e06e2a10c06300c219242f342398472507e8458342a83b164c2f2541b8d624532a0cc6190c36177aa0bc2cd247d1c063809370a82b1a6434e820aa82707bca08c2db26e1503e25e838d871a1e8aa06c04901e201baa05c01f004e00b401992390a1d502625683f4a78f020403f86270c0e4f1c440887f280f166c3125405819a07aaa01c6510b36177aa00c0cd01961bcc33353ff8a9a06220aec1c9021605729fec3bd0d3d4fee1698248a7f3046c0af539ba73618ea9fbc0530b794fd62548615077a11829f9d3f3025604c44d853f392ca04b455b416180be05829f8c08b03594fbe35286c2a63310d498c8438a7db14f428553eb8d1a0ce29f4c5890b5d4f9e3438502a7cb0f2c2fd85aea7c717dc9f0c5b10d0a1b129efc6a30d854f7634584fd0b654f6e22a8482a7b3164c2db53d7889e12029eac32902760d1a9e9c6290b1a182a9e8c0a505854f3e1c183a29c87020403f8e42a79b048c19c53cb80f601fc11c82c4a79308ac1a451fba3f601a29e3c08100fe18d43108880a78b020403f86930c454f0e096938ea7831acc2c68690a77f0c7c1c39358a77b020403e8566a77723bc2b78922a773055c7f253b785ea0ad29dac5f70d894ece34c85b8a7630e1c8af53af846616e29d6c131066d4eae03d807f05854ea62fb93a78d521b12470d24311c14e9611782c0a7470c649ce53a186320cda9cfc07b00fa06f29cec12b066d4e6e3c19312a733085498053979e6a0aac86650af85560a9c78a4ef59dea0aa485753958b1216c27aec27b1dab01fc7ae8ed50342068c7b44ed59eba01ec03f8ea3033e3b92768c07b00fe01f40bf808b1da23b541538ed2a72711043055389810201f49c45391a72204b40958826a7231f2c09887d6a5331ad494c538f89c214b4281538d837a4e2e0918336a03b162413d84410c21406e03d807d03753b4603d807f00fa3b4480d82a920394e2627685689ebb01ec03f807d1da640440d28f5ca70f4e1c434837f10a94e1e1be937f870e22a23abc4910ead4df6040807f0c854dee11582c4a6cb01ec03e90139eda404a9b0c6a906a13db69b08f6d03463ba2809d36520254dbe26d8480a6d300a40af536789c6140a9b2cf5f034a3b5a9b0c19f03423aa29afc1a31ddd4d6e31a92b2a6b309ec1b04207840e082434f535586564d3634f820906ed4d2624883b107d24d542245347820613629a2c05903de1bfa9a0c07909261ed299ec2d903a61cb299dc1ef04354ce623584711e614cd607a82b901554cce1b68192a66303fc06c5329895a0fe2987c2df056e4bf60fe829aa5f7013403752f98bf617dc64052f18be217d42f68c78a5df16242d952e1a4c2036403e8376a5bf11b42358eaaa5b30bf41d052cf9d6605b474c4355820203cc758434d869a1a241aa52918c0e019a93ec54d088549d6029814aa4db176c1284723a5961c8c04752678392042c0c15265a67612fa930c07f05d2036290cc11d255d48563818714a42337843038dd6860307c4155931e848b0b2c1808245263d0a0e16581f1054e0a0a8fec4990b860f8a8d0d2d90605425e2529096a3270db41748392a2f30db45b551638c1a0dec1398370a2bf09ec31591368c6f15c431b86d8a2bb02940df514d8b0e1a428a2c5870b6144e61ab8344a24708ac1a1414f8222064a0a4c14f0036052288ec62b0db54416820850aa1bf0ba41cc50d589da142a863c4af0cc9425e1da83f4a12b029416350938d1a16ca848c2bb0b7d423e07b80aaa1171a6c2de507989da1432836c32506ed) (q (ReplayFast.packedGroup 6 0x215ca25923a905336fc66e482591aa20ec67647cd8dee1134228808108762094a628f8d006a245ca2588290f99211e09993a0904b242401a92e101463e34a6047dd889a1f7441292e0905304cc28148258bce018c02e898d1161207e2b2828f09ea1a64139881f08a22094414483b9f1a00d2414c081087620ec41448258dee020421d8825105300d47c694ac904b211c41288290d4e503a40fc565051e13d434c827315c2114421d8dbf103e2b747c6c23b0b79207e040803500ba018c40f898d899610ca47ecf871f1e1b5c7c647dd813a53422b0c62f25650d9e0bd8273087615843ee836711fa2634733861129862eda1b3c43b04e629f457086110d1a0d9a47ece6717a11f762268451010223f4a5b882f0fba234409994c6a9a7132c24254c7a742216aa5bd4b7090923f62268273010210eca6394cb11fa52a4a6894cd299f33844e68133299d53462678484a99f4ccc106833aa99b36fc6ad90271abd532e13994c9887652b2a63c273010210ec37c86f711fa52a4a5694c1298b36fc3088cdd1392530e34694bea98335646b58d6927c6083499948fd921236fc47e54bf82660cdaa58c587296152f62db85850c2152ee81393d315ed184e31a858d0c2552e61bf83a2903f179c40f54b7851e0644a548035020608ec16354b5845e16faa59c22f0b7122ae2f388aaa9631384a2354af84060b9c15154ab884e178aa2dc01b03254cce18682c68ac315840bd844d04e6020421d80830576027499994a7295252bc2de869b0d26516c17586f5295629f4573930b14e552bea5694aba9563dfc4c654ad95ba36fc57054ab9cce2eda4c6ce67131952a614580d8a94f20bc3ee8f7f11a14cce174933300460362a52cab71b7e2aeaa24c5030fd71a3c19b47cd8dee1fac91d87cc94f7400c4f4484d85d6198a420c6a30d5229ea41dc83b1082409c426540f908e51243634b0396062bfc8138afaa57b03a4a07473d84621cf2087c10f257942be2f6944c9deb42bc77a533d80b24cf2398c1d10e61077e24c81dea8db1a6c1b9543d896651b2a19c041287939c602c8e709d2f104474b440f881e50ca9ffc1cd27fd4cee01d933aa5f317b497c44b781c612daa51c2e326611566273855885030b5414051d381da474a8e3c0eb238d46ee24891ba8f8b0b5c3e247c380b61f0aa30c48928c1390601f8e40a94317ac8a2526d85de49b23dec0dd0f79527e19283709f23185c7c8477785ce1ddaa43d487292e02aaa4ec051047d526e231846100660eec80482a0a93309943415497803a007ca4ac29d01ae1182a49c5cb000d52463458556a91f063c2b3548d831e522e2b2869d06ed522603a80771ccd521e06580cd053a00cc23054858c4e183aa41c4af05d60362a40c58d0c2151fe0c79464a8fb04c49c7547b8bee1b22a3cc6ad0db151de34d85e4a8eb0c941b940ad81ee02b2a39c2a70e511c0625482eb0c321982003c0070e014fee0fb93faa6bf0c1c11f5019879e4bba76ecedd26be4062a38d1450b621624660536b8ade4daaa37c5f90be617f46bc546d88163a3a642d27f190a18a4644527f8c5e18ac63f520da41a49faa17c377056e4a0a3dbd20d1d1a1edc748520da41a50ba662ccf5079e3312641c5eb0bf217dc64152f198f64bc463a546b83de0b64121438b81e20e2aa34c04b24bd519e52383cf145951962768564a8c7167c01a5461875a11ac221545f86ee0e6a5b7c20316dd517608f8561255d516e103869f0c360a8a1eac047082a16b41ea5459894e157c2bf54578b42114c30e5455980a14ac614465f83f6094232ec65d01ae197aa29c293057d514603a810b03921d62a27c52d0a663392a26c6a50d89512e46894498a56236aa23c3190d2150462e59410a88b06c4054544389c61402a20c75526e150fe2af81949dbb06940cf8edca84f1be42c054218e3a023a884c2fd074d3a3e7478417083a481a720c1a51c8139c603b81f70e05390606f808e9c5f1a642884de3a082144233fcde31205179e1fe80d50192179c884942109b619fc02e80631cf60184713867b1cfa17140318061287d19fe1fe80d50192136c031806100be017424b8e2f1c4a3754737942703a214842e38dfd1ce2390433f943f8bc6240a738c5c7059a03ac50183e9001e004ca0b4e2f87fa035406484db00c201742018e2f0cf6018c030805d0bc639c42e58902a8434424031805d287e5084732543f9d2e39bc1ff8e8ca84339d420a8e7a9d2f102474b510987fa442403194210d9e151aa1ec2ad01213a3e74791eca87707bc121543984f648d2a1bc62f07064aca884d109081e018ca19510987fa4424031805d1ced50d620684191cc950cea1991ef084a47c2a19c41b2865103e2028411081e47e2a16c1f7247d4b9610a833aa41b103c208840b243d481616992e49d2739ec2008e6e9cef39dc73584031d213a3e21191f08bcf48147498e8f0816104490685e712053a3e3a9891700ba3a3c48185f5285a3a42747c753122e0ff406a80c900c6017446d8e8f0a5e16047488de309b649fa906c3db11b53a4e3a9891700c6017490688d10a6a3a4c73b91ef28671074905520da40a0354031942d2412483428554318d120cdaa16c753285a245aa17d42f0842108c905542fa4061094903542d8a5e236a74bc4031cd139c674b84031ce150ae2c985b8a853) (ReplayFast.packedGroup 6 0x13b4228844d0aca184c82a945b014a06347eb82891f1d2a6e54d8a9ea9c3149c285549182220512144c1fd05120b1c06c8103241d516e27685650c26516ca07c7cd0222144266dc52f1a21184e22684510102063c0c8861309da005c3e6488f8bce223a45cc5e711711f360a285108c27064414784ed295200d404e84850a22040c3e6436786ce184c0528cdb27524abc0de927502960b1c00e82df05454ea6017803105464e3606b846697a32f44612940f1f3135365e88d591ac235b418d85870d561a42692c17b1ccd2beea768afa99b7184c1b394f51a4a3534a4880a504e610ec6a1938d19b534966928d4d04e610ec6a18dbf0c221a14a824d259a863534a4880a504e610ec9d48d25271b18443468af902f64e329d4ccbd04e610ec37b94e327524f4c30885850d0a1a342c48b831af21aec55e86f504820dec1a753a99b7e360a6a6cd431a9a35646b493a916e940b626680d89aa7009c6a94d4da922353469a8ce109c610eca708d6c9a9b029421d86f71a9a33ec5c68319205a0cdaa7ac3670c2609cc21d8d430df253d4a7d94ff2a0e3374a84c2731b7d541e351843b1b7e541636395038a563432a80c131262953fe21d94fd9b7e357aa7dc43b1b7e53e637d8d5c99b736fc66d54f58df253d467054f782f62c12a7ad4f3159335b43518ac90d8d53ce37d8d6aa9e30c3c16354ef8d5e0e0c36d54ed9b7e2bbaa71c0a509521c0423386bb0062007c1dd83bd29760dbc34f54bb829606f2a56c031003e052aa48cd432995521629a86c6a05b2c14091817b0379354e06a84669a87483c46ac49d11a934fe1de84669a7b07ac0dd4d2982fe2752692cdbf1a7e409c6a14d1f9b7e34fc30786110c52161455e8d3c99e712a417587dc95f352443084abd8d7617a24f2c8290546035c46ac46710770ef42db4829841223523eec2a30066119a309d4ad06ce538c57c883b04e610ec3ee8613105227949ec8d2893cb33f469293d919e120a667d90271a05184e139843b19f2340430993d919e51f7641494ad06ce538c57c883b04e610ec55e89e5297a1f749ec86a30d8e14ac68f8d258be24ab2690c53518d92b262958d1093cb10ec4f28ac927b21a8c363852b0c263482564cd5313da138c099902d1a592af6139843b157a2b24813861113de1614346813329092b264f3813327422e3255ec43b1b26366430993d91b1920a61b394ad29c62be441d8273087620a421d8273295a538c1b38af910762c0c55e8ac927b252ea564cb010d461b1c2958aca957b10ec139883b16062bf45649002907720ec65e827308762af4671860f0c22189c31485851a4a337a55ec83b197a09cc21d8abd139e183c30886270c52161469289ca957b10ec139883b157a532609986110b0a1a34a42c3391ee308342dd4d4b8202136a55ec83b197a09cc21d8d4b1ee22af430786110c4e18a42c28d2515713dc6a4286a11ee22b12a42c43b04e632f4a6494850dea0dec5398ae30d520e84307866d0d895326547860f0c22189c31485851a4a2a326a5c6110c1e16142c6862715ea349635d85de907733844e6883b15c12be6a7194ad2991279657c8cf91a9627946c984e3205a34924dfc52b137d53ae27185510ade349a564c52b15915326139843b2992531467089cd026635ac6ac8d690bee53a6a1886c4a90b09cc21d9484a9c752b41b394b529c5539e0bd8372a9cb164ca6c54e38dee09cc21d94cd19c235b469a84e329c31544a6fc56f1a2153762c385eb0b5d535ea6b8cf8a9b709bc15b826ca9b31ae42ef54d78c5e33c24f2c9e5026633e2640c62b0c6a3202a6ac62b0c6a358aa68c62b0c6a33caa56d4c32959533e5ba94c78ade5092a61c4a9098e483618786828f6f48343db4a9b9b7e2a6aa60c56f1a1d1f766a784e30fb952b61b38467077a16dc1b386fb04e610eca5694c31b7e530466e54c399c2273441dcd351ad620ec68854c19a6227246ae8d0d1077138c41d54b781de43424f4cdbf15b90d9e4f483669f1b36fc3078bdb0c522f624f4c08108a202944f48f8d037a159427a94b7058e07f40298f8ea96f0b7c151801d02953e364f4844d08a206340528f8d296e0b1a7c6c0811f1952de82a830d26a5415601280d305453e360fe822d1f1d27a6052844d08a202040c7828f20aa06ec2b281150d3a0dcc4f48017029527a601a94a30f9b014c163436786ce27a43e64d29a04e183c55dc62919ed20a655d8ac1204e2af23e6c5650d3213d43e6845104e6020421d8ce11f1a20a24f4c3671a5227a25e3c37f178d512ea2590270c2635daa25cdbf1b0a35ec314860e9a531f342b284f50d3211441398081087634a47c694c49a5310ec22885650d321f3427a827301023e34a5649e986ce15943e68ae11a5227a46124f8d9f1a23547c749e984e6512a3eec9e902661f7293fd27f190d512e49a940f97a20dfc6b64f8f85463a0606980349a532b8426f86f71a22273441d8d6a926b3e645e848d583fa16e240fcaf91d022baa3e6c56509ea1a7434c869509be0dcc3e6881e90af14ac7d1483b826640b23eecd29205a365a3e6c28f0516113413987dd0f9a21343ee87cd089a1144040843b107653347c6803500c2018c2f4890f204e18442c689349077242401a80a3299e0362412c4cd09091f3637b8451010210ec3e68ce11b7e20944148f8d006a))) (q (ReplayFast.packedGroup 6 0x522a657c43b196e2bec6575495a856521e2f182530d05520621d8a5115f604cc19d8a4928cf0834a15528f93d2183c54d928f291605ec7bf808b02660cec10a8caca51f289c099833728ce54ca4f4ca9b251e27a29dbc6fb15c94a3e4fa8ce988762aa40458475096616dc2df93f5041a4edc3414afb8b1a18d430549e9887627a41ad8add15520f3c96082d708ee4064045808903e24a3c180460f95365254a4b8afb0c1e3384139843b1b7e521c04089b1180e526c0c781bb01ae07541d1837b2529183e57d8a9b292a525c139948119d22dbc13994f50876183aa40c43b153609cca4a949715f65292674ca33192e0acc675460f9b7e52043078ce90c4e178a57dca9b292a525ca438b6f04e653d421d86fb15f6529ca7d89e7199235fc0c781bd079e159409184df0a0953ee6df86110c1e276c2c2858d0c4e063ca7d8d78a94f2bec54d9495292e521c5b782732a4254e40c781bd294e048c7fe5539aa722772a90d4f5087654844b4818f037a1594a53812309be140aa90c60f0c2236fc313858512ca54840c794fb8bd2532e34a856495f72a6ca6586fb292a525c13994f508762beca7d8a5f19920acc6bf54fb84e653ea57dcafb2a4e36fc30786112a42189c2c294d88567085404582b2a9972a6ca4a9497299604cc7fe953984e6529e21d94a6a92b00bc0189494aa4f27e45758aad079e022c23b5497a92e20ec230882924dd515602880a895371bec54d544baa720e6254dc6f9153534f618c952c9537549c670944b1a7a549c4d7944b2a4e2a6c55a8ce52a8a303c35186c728aa300aaa2cd3d0cd210ec7c79545062e0cd410682bf05ea0e84673954787062d3aaa2c2a506e20dec1d083a319ce233c46994c519ba4a940eb81dd05964b0424d92b8aa870c3c15f55278df2549aaa0c20d2a7f0bd415f553da7422de2a9dca7514ee4fbe2f693eeaa4f2a6c7c79526aa73032c06b830908c20b0c00f80a8aa6f08342df4f8f861e3e3aa9ac6351519549e54d944b1a7a10eca938d59139a32c457083cf02661faaa99c68f0a09549ea998d5d2a4e32d2a99d53312c62f465e889dcaa6754cc099833b066e083418b82c506ee020c0bd8f7eaa672b745549527879e11dca9392eeaa6303dc05449dd8d8e1a1c35186c9246e14042d689dcaa4f083404182c495930c3c10682be95371be454d86fb159209cc9ec8ce10876520466f4ac9aa4e2b246b5552f86f60e82564d527159154b61068334aa5709c4a94c38b058d549e54d8273087618442c294b2aa4b13d40c88564937b14ac4de552381060b1a54dc6f915355486575948115d11fae3f58504953709cc21d8a9b19ba36fc670551d8df633ea54dc6fb153609cca258d3d087654746df8a7b294e279c6648d2702660f3c270850494f736fc53d81331ffa3324a8fc3cf0a0d29ee53d89e6aa3b2a6ca258d3d087609cca8e94a71ab954764e48d5d2a0b04cc7fe4a9b8df62a6aa7fc5fb27bd53f627094a9879e140254dc43b289609cca528afb29ea0204a7e849d08c2009ca5480fd09a214fc54d853529fe17ec2078aab079239aaa7fcafb294e53fc9ef8afca9ff36fc9ef8af0a9fb10ec139920d0c4e183c57054f5876a129423054cd8d3a0dcaa61c49d29e9529e2958d111b7e343269ec18f0aca522c27a83bb051e1184066926f013e34f2a25c367291a24f27c7c22f057d3e3627386909a530dd40bd85549a3f1a8c3578b7897a314ac4dd4a71a47629c249ec367127a0dd44f28af9a57e1be41cc83090d0524f649e81950062530c2334a9f8bce22c249ec367291605ec49e8a9f0106529a54fc30f0585279623c8681058524f60408367089a522c0c8845106220afc16180a3043e00d240fd4fd12791f7624e850b09de13b4233428986ce0a24a8c89e506ce0a24a8c87dd27524abc40f80a51a7924d635e869e903f0d9c5e88d4d126a0a24a8c950527523e3c67994af197a09cc21d881f157a2a7c68f8f8d1b7e184457c858d1a513536a7f85471269207e40f85e31b7e512a40fc527103e1f3426f86950bd235325e8c3672a3209cc21d86f70df653345e8551b893a136a5e8c2730dee2f423eec0cb019a1f727c7c08104120ef47c754ff8512546467984cb29fd24d6a8d951904e610ec49a94cd17a32f445704935aa360a24a8c8cf3295e32f4139843b0a161a5434c86f50bd20dec49a89e91f323e3249ac93515c1546e144951919e6142c2778467098e53faa8cc2892122354ca82828f014a543c907849d08ce0ef404092390516545ca8c902d0a8d54669f686cb09b61a7c080836f0375545e37d95158996151aa87c0812a154d8609c8034a1230a249b0828f0102354ca8292390f9a00c4233849d21221212a86c56f0aa14d869b0828f051209cc21d950f2a1a149ca8986110d0a1b1aa89c6110b123572a86c0812a195446356945b8ade1b729b0d45b051e02041448d532a0a48e4a8787cd15c20cb41b9837b1ad634445ba831902ae4d82a87d45b051e02041448d532a0a48e414586f70f9a0cb41cc8372aa1b354ca82950ba472142aa83d23b16e9541600f80a31607119c24e8484903f2c0c57e86a3103d53fe24282b90d0553d6254920ca9db007c0518467098e1212a71c4a90d05516e14782891aa6020430992390512184ca074a9f9ab235ac8578d608c27006c0ca42898102) (q (ReplayFast.packedGroup 6 0x1bec5708d6b026606747fe8527152a348256ac17d14f62b840998d59155b4b945254a7b833a11d449e8465077a16dc0be94f3087611d40be819d127a118c24e8afd155a119401880d713d209cc65e86bf1ab229ec4ee8d20955b2b545568aeb09c60f3c2828b05034611da57ecd4f1b022bf466584e302660f3c28249b982f60dd2425c29d06e105f64258475197a10ec4dc817d1076119c26384a90df6525456dcd7315f635920bec9b9033a212c49e817d08ea10ec09986fb1aba36fc1398a4f042a0ce418b837702f62c1469c4ab7842a4e524dcc17d026611d44ef8ab70952119c41d89b8956f11d465e817d0266212c0ce893d13be10ec4dc883b08ce035c263949515b62adc293853515f62a546354adb833a532413989e9065a0ddc0bd8b051a752a6e0ca8376909711d4232803108c6035c0be819d13d209cc42549618dae0e82425c43b29920674a62417d82fa4eda1e3d4f706ed09e618b837682fb067423a8cbd06b610ec54d8c9b127a36fc960862702fa09e4191c6970d36177a13cc27306ee05ec5828ace82fb4b044b08aab1b7e09e403b858915b6212c57b84e3160a1a942f6860f0d2205f49ca93e90646085c1e387089937067421d846308ca035c0188c979b7e09cc4f4c19513d12a6e23a8cbd08762a6c56e883b08ce131c254949515ce2aae57d8ade9537119441d8ad115e22aac271924d0ade2b1a4f4c39906e926363b9878e88eb1be423a476186321d824b4d23b2a7511d654d8969131a11d4a92844d010226bc0c7948d0aca1a741b982e9053a007401289e901b132563138682931b26344b48ce7192a33824d9c3a713660ad264ac43b15f631562db859319bd314619a868d062e184430582730c4e2a1e1b8868313cf0dec951498d8df626324d9c1a50675263621d8a9b08ea25a4673898d13ce285c606843b19c2337410a93950bf62fbc2658c07042a4b0431389b30d05279e21d8a9b08ea25a46738a87131b2ad4670898d145a149c0ce89e719da08549ca92ef08322a5462c49e78d461b144f389fb99ba17ec62749e78996076c1d382f50d06189c9608cdc931b400c67249698df62a6c23a896917a20204a92898d13f6274c4f390030a6a267a4f3c43b13ce2bec9ec89e297a3063c2b286990d3a4a0c2de498d931a2b062db85bf031e2ae634d928293f72ae409989fb0df654f255cc9fb276d2ade281868f2a6e0ce24fdc9fb0266020454d84752a4a25a40ce898d1ffa2a9e295853518b927ee0408a9b08ea54944b4819d131a1144573882f153214d49ef85f515be50ac11a903c931b132c24285b726061a6c4c6806313f52a562658485260610e2519c69b0b6d27ee24285b70b7e1a643498051021925a64fd896929e526ce24282f501060ad24b4c9fb13662a6c21d94f9154e25a24b6cb7912de293a4b4c96d12d2085437d92b7130525b637d896c93f726cc23a844d153627eca928a33139927ee4fd89b308ea2a6c226843b152a2f44553d50929192a56a9289c91467063ca4685650d3a0dcc174829d003a00944f4926093f72b844d9843b15ba16243088273291a258a4fbc0f50d0527a604d94ba93bf0cec19b868f0d1214142d686c493672a6c4d9813313724e849728a04937304cc9d08b7093671bec4d949b586264d8a4d9cae5132b29cc4a9923a92cb54d4549496193ee27ea4a9c52b158911d637c84748c1f1acc98644758c1e52344a98475137225844da94f508762bec4d98965136220ec230849d095252524b2c43b136a2bec4d994f52582189c2f18241132a275c4bb447592a653d454d843b12ca28cc67e8c97011611d441d8461093a12a4a4a86fb19e233ec35284770d8e2774956841918a911d654d895312ca28cc64b808b19fa53d421d8ceb08ee11d41e584b318aa54744eec6a30d8e149c217496592a653d421d89651076118424e84a9292a339c4dfcafb19bd25964a98a9b12c926a602880ae92cb10eca7a8965137e10ec4ee89df042a4b0431389e9011611d44d482b493d31bec64c49df8df633b24eec6fb146d26fe37d8abe92cb25944df86a313ba277c045847708ea12cc4f4821525820ad44fcc627134d27a636386c50a4e10642178c5093bf325410a833506322cfa4eecafb145e28c496086270bc6285c1208a0113af0c6494449bf993628e4677808b042a4b0423a82b50c4e26a625989a785ea1a0a4b2c9f3154e2b0455b808b0b124b043138635157211d49f284b3152a257e34185e304b610ca4a9c60f291a53d454d89e912be25944d48953134e275c41d8461093a12a4a4a86fb13be279c35286fb13ce26fc36349a7842a0f3c4d386fb13cd269e2d9868b137e14024b2c60f291a27a4a7a89651076118424e84a9292a10ec4e98afb1395259654d860f291a27a44af843b12ca25a421d89a713f21bec4ed49bd8c4e53ba4d3c6fb135925a637d895692cb52344b4896492df085495b496992d227e44de89dc92d3269c10a92e513ba259e27f92ee92cb52344a7495fa9ea10ec4b7894912d2257c41d8461093a12a4a4a8afb12cd257e21d896912be25944fcc3cf1b7e11dc155901893d3183c54d89e913f2292ca458cb102f6022c7bf4caf87764ff24fcc43b13f233a4a9349e98c1e53d454d89e9251e20ec6578460a903299457d8a5a995f12742549495290232bc0458f7f02f6) (ReplayFast.packedGroup 6 0x27dc3ee84cb0a4e2b9c9ef85fb1a5348ec5344a9b90821b1a144c1ab0512269a545c4650776525a4d3c4650776525c0be42898df20a240be81ab134e10ec65e8a8a934f10ec9608dbf0c4e09cca4b869d09de0dc4233837b098e269a545c58918561a8c57d8c23151625945f84a8b899610cc30586270bc6096c34143338d3a13c454d42898df205f4144833318412a1e694837486674f6419989e58d464e32199cc3b0d4a4e32144c1ab13ca05f414483332a3229ea199c1ab02fa5254543843b1a620ccca4b4a878d462354848883b08ce2a2c254869d150d52566af944ba7b21d149c6d04115150a264e48ac905123e3a848c83b271a3dfa4f2c1ab08760674848858913ca118c23280d700621be490653b7aa120dda906c9e91a5309cc30849e582fa42440d586f90b1210ec30892c104e6189c69489e5241934a60ce8cbd292a34a49db49f7890a144402789f7014d4ede50c8ab70bf6512c5f84d298d4610ec96086270b121844139819d197a400c29387dd276e269c1bd86d71a51526e34e84f1032a0de2a4bc50b0a22149c0918d4ca92b10ec6158a5127ca085429387dd18a14ede36285fb28963192848c1ab197a424423184650df2067406b803113d21274a4a8273087652f2848c19d197a05f49db86f9212227947c794959abe1a8c95686c70a4e47b42178c68a3db107c20c840d23d90cce26f8332a9171a6c1b853b78df24edaa25c4cb286312149818432a76f067465e8ac91abe4edc26589dca76f1a8c634853b0d8d2b2646a883b090a119c06b80cd1efe029c00d89e886732b2419c49658bf61b124acd3b7187106ae4ac896503554ede57d8c4292cb10ec9ec86f915b5088e2cc82230b7125660d5895902fa13b428881230a16149c4b28d4da8621b1a4b2c17d27b213b4285852728fe15949db8adf25522a624acc17d035653d4276883b08c21be424e84a9292a538449ed0031279089e2cc82270b7106ae0be896503562b944ac8d4ca79b1da42f14959949e085427689589a9b06ac6ae495995920cea0d5c96502fa35349e681ab02fa51fc4ac41ab89da51fc2b293b709da10ec0d586f929c2400c91b86c9042a17ec51241ab89da15940bd81ab0246143429386f927f906ae0d5833b066e291c34682ab0c214ff68018d5ea79b05f4a3f89651a9a4f344acc9c912b2149c86a4959a00648dc10a86f912b14f364b28d4d02fa4f3486a85270df24f968019237042a29429e6c4ed0aca05ec6568ad5148d35366a6817ca76f503c2658511009e12126a6c6f909da4a8c5734ac7a4862b1a56ac08b03562b26091851092cb2b544b2844d02fa35344f280810876245c5648d5c95ab25940be8d4d089a13b44f286f915aa4a8ea70900295ab020421d891f1abe2b261888c95258125960be86f909da10ec4b28ad5254630cc2c4861104e62b24596851106324f32951c43b1ae635745bc8dbf256e0e0c139820d2a7e0e8256ac96502fa1be4a3f843b15aa4a8c6df900304e6149ca25907906e24d8e0919004a5472dc4801928f8632149c19b812320f12b56a7a817d0df213b4a3f843b15aa4b046df90af0c4e09cca2583710d2e1a6c2ef8d6695ab2e144dfd3a1137e48ea545d4e10d8d26fe09185270a192596572817d28fe1be457389bf151653d421d92c11b7e189c4b2827328960c8c1b849bf8d4653d437c843b15ba29cc1c1860f258236fc56f862704e626fca258ad4a07b13b423ac0530a2105f60be847519c13ff61c183a088eb1bec23a4f7f90520a726a1c6970bc926fe1a782410bc511d637c8474934f269c1d0447588ea4f646a1817d087626fa6a1c17d19cd27ee1cc837088eb05f423a8ffd1efe33946a184cb19ce27ec9564d43887632f481e8d42a127020406b844b006a0e641968370a07b4b043138ce720064ab429389fb0d06178c12d84369ffb05f466e4f7f997a10ec231846501ae12a41de8cdd19ca350c1cc85df0d2e353ea8483709a8742bc66f417d8df205f2684c4e309c23422674c7830f1d326e2c4944714092bae1cc8371078f1a5c2ef417d8df605f21b3c3cf079a31220bec17d08ea0d9c65e83c71076119423384c7087635b469a94eb0d461b1c293842f1a412ab62d48690878f35646b68ae11ad6292c3518aad042a1b1c27f9093066905f637d847502fa0f1c65e883b08ce12a423284c7292a2bac21d8c9b09c62beca608550999705ec139837699372bec6994aeb9076119c65e84a908ca131ca4a80d7010210ec64d8d55160a05ec5754c9b997a24f42938535085e31ca49ec6c70e8b1a943548b8a8dab1a9436344fb8c6a1aac36c43c782fa11d41e3883b08c90f1e49e84751a850cce2a882798ade34320bec36702fa11d421d8745078e13ec27183331aba16249608dbf04e6154458286d502f609e4348433389c61a8c64d858913be0ccc8014c9baa06400a27dc4fb148a357410a92b716d913ee3518d310b12277c80184fb06671a4427f833325dd0f1e5678ae509c61a8c56e85890c221a441398317078d1d1621d8ae71a761d146c38a65042a4adc5ca474589c619a41ad8d5f258236fc4ef82d702521544582849b039a060c3a28783215e18f257ec215246d2bae1cc929495ab0c5c1b8436788ea0d9ca61846286cf24f41b38a7a952b14ac68b4a7b861e4f420bec47502fa29ec56a883b08ca))))) (q (q (q (ReplayFast.packedGroup 6 0x41064dc86950d3a4a5482086f4a52b1a641bd89b90df24a54665c31919954a565bb8a0525b22c92545c9b915164016276938928fe063c28885790ad2048c09c813f1d02118401990052719424e35386a916b93a060c784510dc61bac9aa8e81252934464dc869d0dd60dc47bf8cb381ae15ea545c9b90df22a2c8498513024634449d08cb29a2334442999506a12726e437c8a8b0a4e541c91d8cb2a0830dc4175904099672da45bb8b41140a32cc59250418d3a3dfc1b84a8ba08214445459093090526e64dc936389da51fc0c793118ad24a062538580a4930cac2cc869ea41b35bc65a8c7108824a028b1c58d0c6a458c9594d558a4e144a66dc4df0d1e336a4f2c44115f526e64f28d6d1a7626e4a258d731a2e139c37d8d711aaa32dc220855727a605ec6b385930b7716ec1069283062e0cd2849c1b31a9d32ce17e94970742137c34e837b29ce491a4f2cadb1966279469b862b1d7b306ca778b689a8f16dc34c85990b2e4d842884cb395b627944dc8d55196618ac4d98c9f18a315bca3c49b38c56110492489b30c1609cc1bd868b06ea05ec92345598c563af42208c510ab21abc6a38c109d7b2ff4a778b40996732cc2208c971a2535562418d4f0366378a6a7c5b715732ae42df4adb9a6a3094a678d1093cb2b6c37d89e51a712b6e4dc8d4f1d7a1bec56d844113ca32d256dc6fb1aaa4f6456d50918bca178425683f2a093107c2394d4f866211ec24184cb00f62a7c6a74ebd8df635546b54d4f9466353a6aad041292d353e24180a10b6e16fc34c86932506062c08649b993723156253857e93730cc44dc4289851226e4309843b19c64f4c62a49b98c2626e41444d478ade1b6266dd38b0a21332ea9685bc98a32ddc6658b68937351fc21d8c511372306c6158ccb8c56409c4d9860b04e60dec3458375196305ec2ab49b9887651fc62893d3197a1bf42ac8d670b261ae4a7285e509520bbc3314559a04e26cc139837b1372156264bc4e72a1931466b88c2716ee2dd618c86af07060d4498883a28ab30e0c5b4855916b926ce315860b0d0a1b6a4afc2fd13650a2614489dc92b3189c33a48d585fa19da144c8d5051233844e6813327422dd246ac2890c262f4421d8ce11a6a35a45258c2505fa2c140bd8c25074e0e840ea837b03724d8c1b942898512257c46a947f09da15940bd8a4b1ad635644ac821509da4fb4226947f139a15943098511281e40f40278d69090a136c0818101184a2db617e81db20910a2646a947f09da0a242b24aeb855a0cea144c4ed0511257e4af88d591aa10ec69a8d6b1a221bdc273950d1ad92b560ca938c951716dc288869b0b320ef49c68467022212749ef819491ab184c6b488d5149635644fbc21527c523563098a8b11aa12144fb85bd0d32525a4fbc0831ad2292c61282fd13d3083415a46138c2606ac57046138356184ca7949dd949635644d3c96f16e9184e30989e9134d184e37c81ab02fa27a46b686fb1ad6277437d86a329c2184a4eec6fb09de119c2638d6b197a400c66d89dd18d927a637d81ab15c206ac0be8d6b12bf13b4a4b49599962273456a8a4a9077151c28546138d8e35aa0d5c6fb03550ce610a83388667055c75e42898b7e40f4a0741ab8df20a2457281ab05120ccc23283bd0776007c0198463095212746a98cbd02fa10ec309883b2a1e14442db895f04e625646df86110b1a35e24afc30f01ae0e6416181b306e920ee0d5833308c6119401880d7051210ec4f482732a2606ac199846308ca00c406b83bd077605f421d85bd041a144409193eb2419184e0d5833305121194019883b08c6035c14e83bd0952127465e843b0c2635724acc95f0a8d184e575895929020854628433385122b9437c83330c26483c0be95150fb9184e199817d051206ac21d86130d3a13bc23380d713ee0e646a74ac996da307c1c18d549557332c6df49f78d3a137c14489f727b235724fbc1ab051210ec555909106ee05ec2ab8ac88c27184c4b68d5c8c2723544fb832b0c252b266a38afb1aa92aae6c38afb1af1184e8488511090a06cc1bb433382fa0a240d58333087636fc1398aab09de13c430984669557144454dc1232a790f1e02780f5014d0cce0d5828902fa0f1ca8c83330a22048c7c793a1170529ee2b78d14878f0a240d58ac91ab90a2637c828903560f1c232801f0066354c0be950f0a4e2a6a309c0d713d10f1e37c81ab078e00bc019846701ae184c1478a7b13d1184e0d583c70066119c263817d0512184c849843b06562b9c01984670952035c65e8485276e1a5434c8c9715554ede195843b0a2206cc9db509384462b7264bc5e912d32dbc4fd461383560f1c019846701ae00bc144843b1592325c56e43c782fa06ac6a983c729da184c052950f2a2e1212309c17d010206ac6a983c729da48e4a8c909308ce00c43e643c782fa0a240d58d530102184c4fb949b15ba525491c950f0a4e16244fb83c712d1526e24e84cb099e1a04233801f047e0d640378270878f3f5c6a98cbd010210ec2428511027206cc01a83bd078e189c30543c7878e4e32a4ac0a109094f7e24281b30a214e361bb837305d20a724fbcd5311aa20ec848848508ce0284849461382fa0a240d58d53010210ec5648add258236fc313827313ee1a74277949b2472119c30980d728bd27de0be8ac915ba) (ReplayFast.packedGroup 6 0x1afc37e4129851204a45678ab11a7104a614481292a06353c2db807d0b32165c11494c4825304a4538803e825326e41448ab1156a138c0944ab9899611ec6a989e895630c944584a6d894e118a458c3571ea522ae24e846281ab035401f89b91156035401f88b114da31ca458ca710d4627a4a4288b094e3245c4f448ab915627a2536c5e713d30c9411e94e72a1926ce0bd951c81ab26cc37d80d484533dfc1928377031616fc1148a22936726cc14489b91552324c65b8ca9064a138c4148c9f02f615bc2a949b3851226e44d989e919a63384673936b19b127a65368c651a6a0f2429b89e894db138c53683c90a6e1402536cc6d18e6530c62e4a23864a539c01a948101a60e64a4f423d827a08f41a349e9864a539c28084df09c2141c0918347047a179c9aa869f0d72341c8b18d0a93672b9c5708acf13661bec571428986620a224b0c01d005e052a459c62b29dd1c261bb90df06e516ee314859185fa19d2144c17d0dee0a2455c85ba89d318a46b34289831e05ec4dc828909d2164433b870928fa3412384c4e3248e154c2b78c9e8cef32dca8e8d3a8b233364649924709ce334a274cce11a6a35b427184e88513063c0be86fb051219dc38488b30c563af4315818f2a0605ec03e84e3160a154c21d856f182253bc42d8a0526aa0bf42c848b3831e540c0bd807d1856247c5288d3b05fa4d54582843b0b22181c457cf71245d1c260c7817b1a6e35c427185530ade344a33bc6fb031e540c0bd807d1a6a292c4848d6d184a35a4271935505fa155c2a9843b12c2164633b84b3090216e404189e8851305f437d89b9145a33846028ce319ce0a2417e862b256219da28bc0cd0b01141631586d88787129c2304213824606e20becac1007f00fc572803f1372265455a4129a89605ec6a7403f82fa00fc0948d38841f09342f241298b2204a46b584e3033a0d6c65a8919122a293c9268b79256e0c64109820f066e345428b85048253164427194430a0604a409a870909c626e40ce835b196a246448a8a4f2a660f0c926817b039a20a40c18317066a22bc3a047098b22138c5c68319256e3dc42c285930d221acc6c545919372339201fc03f0b211a2e36386892a6e0cd22c8c9b919b211de42b8d04807f05f401f950108ed163e91d900316f513ae2958c9e89d3537c2a9447793720ff40ce85a706b6234c4678a2d19c2324c2208b4f06321aa419b83350426083c282868b09d213ac30886ff05561e041eb84768a0b49343489247039a163c083c1070e1100fe0be803f13722a642828ab115462afc93d8ad88a0b00fc0be89b915321414538859124f634a22c8d23b14d5141601f89b9153248ec536403f82fa0d6c0ce89b9007e164428248af841e1c122c8c591196a31c46b583c90df248322c8d5390a6a34847408c4718ca288c45788b308820c6435484e3160a0cdc19a924d0d22041c09a820f039a163c38445059372324c6728b4f189e336467086a908821b1c82486c4807f26e4a9a819d06b6519c5bc8cb518e235cc48c891529ee34e46b5953306320f24357924d0d22110423b8505039a16442c7803f02521c260c192cb0e11519ea8995390a6a34847408c4718ca110418c8afb066a519c6355539a4762d04599927b16d154d66498ce5169e339c6278cd919c2110435486c7255a412620c9048aa6732d4a7b8d392a4f491c6b55521837206f407980aaaa3b138c92355198d8e1a1c2804473888211caa8bd2ad19cd544e6398d3b2a2614d4a215515846a16faa89ccb7079231caa86c5b726ab16642cb9354aa131aa43528b52aa0f1abc36d5503803e028458154fb86321aa41a74289a8b20a22a7cc6a515ed53de69c94f389c63392282c50519c92a665728a990a6a2ad2740cb4f0a6a2cca0bec17d031e2f44a7986eb06e60dd434e869b065a01fc2b48e8101424fdc0de54f382fa2f44a76c581094253ae226847aa6df01ec04080c701a24dbaa64c07d00424f8a553d04106e10a56012820b052a0362297c52f154e5322a40d48126a914be6698ce50a5e313aa73c07d00564e32924c101255505f64dc817d0df24f64a6794e72491532663885291a294926581924900f6028434b86e51efe0dc20bec9b90afa53240be86fca9cf245c48789030be25132924cb0329ce01ec050924926a905f60be93848e8b1a8c3a254c98afa532406a4f7f9efe034c14a9354a9cf1a6434e84f70b7a062c94140d581aa533e2cb85b681ab2c0c03d80a10136539c23d84db01aa533aa73cb03014201ec6a994cf84464d52a64c9b902fa120c03d80a10b6e16642cb8a9f26a95316419882f26a920a69c6882906ed530e2b7924ca97b1634314860ca977401457254a78d521a9c53754a58bca177c1278662a93714f4882549787da178aa40c0d3053951e62998ac4a8972b3c554924715c1503e26c8432a7d7490c56545fd8bfa2a724dcc9b90b6e16fc34c869b0b32165c2889283027204fc0a0807d105e00d29f1c37306ea01fc82053df80fa01fc1ba53b7818e07ac80d5355a08200d494ac18b2719492e299853b18b948369068d38a0830cac1968034a00b424c3634d478d8e1aa43538b209a2306e492581bc96072c0c2414a8b81ee136a4dcc9b9200a2a2c288813f1a8d2a2e6888a8b1372410428881230dee54f26a3ca8b13721bdc48d89171a8d)) (q (ReplayFast.packedGroup 6 0xdfc58c524d86fe0d825dacbb30ade2ed2906c113022a1a7a89cc37f0ac1437e27a8564a1271b1495694f8a00b08bc1624ff98b2a52ca601c5390a66300a6a7ccff0a5a34aa64dc539145931b634e850a94831a747eb818f1481312e2f685f715e5311683a9153073a4602538c27314e12b6e0c7856895831a542854aab853a0bac16f868294e310ec3084a4b81960e62520c69d271229c42b449dd84de4bec13449a78bde36324b6c2e307311a1634286c286430f3c190490f94c2085457f46f19a4e53f4664467f819a160a2acc38325b10c861e68c4a83570f3c1e68c4481ab17ac3148aaa804f06ac013832101aa357419cc5331a190c860d5802701aa3af46ae42fb824614320d5c1ab064a0bec57089a714950bee0d5869d05f6538433f832105f606ac18b869d0672156233fc1ab064a31b4190c0d503560c94572869d05f6293c18b833885f71bc433f82fb0642243c5168a0514821aa42718c9a921f2b6c48746f185f616240d58325062e29cc55a86a906424c1c567467f85f6353c2c74321864206aa33bd0930d8906ae33b81ab004e27720d5c96d035615669218a3c835725b433b81ab0cfe2b0480145058d3213bc84841ab92da19fc3788677066215642be85051a2e1a9c36293b50bf635c40d58c728ab319dc4b6833121261b142fb86f90ab1288e2ce946292db03544b68676921f25bc5a7467f8cfe2a5417d420f8b3e083a33fcd4f05f64f9433bc677200a51e44874677a00a19fc7fc81410d460d1c36986770d8e149c28684ef144541260c783729ff340144878a958a7214cc669490f8cfe400c802467f8cfe401448794790a4e26560a08512921f19fc8028d4f12132a54673467fa9ce19fc57089091ada437c4ca467fa092401433f80d5297519fe2c494e702820d1c10685b10bda17dc33f8347123e3fe233fc141068e539c7fc867f121d437e0a08ff9068d41268028d4f205b3e8c68b500581aa2b9406a82fb02820d1c48b94e71ff12b0629382150676048c28941ab899606ac23d46f1831e0dcc276947f15721bc45604a23844208c45114b5b8d4e1aa45ad4ff984620884531d2390a211e361108231006918de4b78a628ae70e6417882ed0bc50bee01380d51aba035452782fb15ca085495b8b788643353c34e8ab885f703546b58589149e353c6b98325200a30a43c68d3929ee458c5bc89190d5e0e0ca1286910c6e0e841d1857306420beca0b834d02ca05ac281478d81aa0c940c79283068e4cac8028b791a2a1e342a181571ff23f042d6900ca00b03546724d4f932a009c6a78f7f99ba215c6864f538d4e1aa45af4ebda476354e7d18b5e9a9f265401380d51ab9259e9728967246d34d698d84bc988f1e4c38e46858d0a16c223ec1b308f92aae9ca8675054e26ca4dcc2730c4e18324cac9b901aa2aac623899510ae28f44b78b5c932b26e406a8aab132a311a636d23b14e5311e06a8d6b1a2a2b945bc84e10b123482555cce519a61a9c9da8aaa95b7085497784ff0675084e0bd821295630c4c268868293731be44dc8ab10a724012558c9b901aa293c6148d6f2212035468a83250a8631b43c6938f02de05940918ddb1fc6098c1a349b993722aae37c8ce29373035467285f719a603542a18c6d169e513c0ab900c8f1b14e42968d148ab3353c52642b1879e0f3462340d5804e03545b880d5004e308437d8d5b1ab21bdc4598d5e81ab0ac452580d5134e2b8206ac2b101aa1bdc56d8d6c8a0b34ec68b8cb709ce11042ac42b185621bdc55885048cef00bc94a45599556155a282c6fb0a0a1e346a785590cee18aca778c5116b919de5bd896f15cd1566567896f16d10ac619289b905622ac42ac8a41144e354c516455995620ac469a86f70df63af496c862d0ab219dc6734d359a6a3012158c6fb0dee2ac428282b10f1b294450288b314990ac655886f70df614147bf949f04e60ac2316cb69070634ea158c4690b1206747a9861113663af4884862b0c5a48bc15881c5123a085c06f878d28413dfe37d837b1ea74b6475ecd7116ee34dca638d128a0b30ac60d8c11184e1ab42b785049aa728f4296817c9a6b30442968d349a9f2ddc4b78ae29a6b306c0be8bfc9a5302840df44e9a9aa13a46b84d2186324d2a683c215294132a62208dbe98db045c0af802f065a4e325e8c3570da12b069a6938c957f10ec6df4ab18dee2ae434e8ab09573063c98890089563063c3844a7188a241024f4c44d0b0126e60a091389367162430640d5864a063c06a48eb8af211342b348bf898a40b2458c06325d520a62f791448fff04c49d04537831e344223bc21520310a2618c84e7269508a690983fa82fb0f3ca214129879e4fa206ad28306ae49c201fc5370a5a3172013c03f02fa009c37b818f17a21c2434e9310807f009c0c783251051009e06a86f7007e009c3ff89e8804f035409486f7007e0c94a7386f92a060a240128027121e2264a4082fd04510a2606a86f713d200fa094c0d50df204a2114c3a106f6527a094c0d502521bdc0be4129864a08f4a7389b9025223449aa93ae825304a423b8129064a08cc1a38123262904a619289b9116235bc5278c2905fa0a24a9940d581aa04a435f803f045204a435f803f064a26e44f4882911a222fc47589b3121119de5288d6d05fa19dc144c17b2a5e51d2114cab90252) (q (ReplayFast.packedGroup 6 0x312c57485f115d956c62af857a8d1b1a3419a55afa82611eaad6c6130ac556ae4e8813319c956a62cd861eab4f166c327861eab4b0afc4f3949eab470df491a83a12a7f09cca9f55a18c4e26caacfc37d07414cfe17a933eab3b0bf4856559b84f648baaccd20d0069565e327859b0d761782acac14f0ad1564e10a93e0ab230a3c1bb558f8c9e177aa63c4af298d56361fe924aa91f1154a4749d586b209a2012c0330056009400e8aa68bcf17dc4ea40498092179aac5c387063e0d828bac59b22e9162e156801300121d5438f870f286608742c583c50b5d562623c804f211d561e08881150ac9561632083dcab0745dc2e390e4aad7348c2968cf4a9270b6412350298b8e55aa61dc07700ea40a25d1cc3b17460e1c594521b8932524a900c2ab08de289a8ffc0dd00d144460e280ed0e65443e17582a2a20f127c1fc4fd9879616ba60ac3510d1e14925e3cc15178e34b27b7cf65221e47fc2e5921a9ecb3d9488385c322213d962e385c52401385e70b8eac9c8b3acc7b281a11ee5385e7b781a11ec137464948813042a2122392c7510e49373e6e8817502d23f8a6e4cdc902ea05a47ec4dc99c2e373a54fcdc902ea2a7a70bc16b1c89372670b816b1b9156060178144aaff48340a2557d82160612abdc207053502d61b680b49cab153472a4e799cf215347394f5982d23d62abcc10309ad55de03b80751da509160f882a7048942867528e9f21423a8aabacca502ae2d1aab9c1651d4d55c63c28726a1ef43dc2e390c50b5a46e287bd09f0b5a43daab7c04b029555b607c81eaa82712941da83fa8f5b1714a09875d0f5a17faab5ca0307c655a60079567802648faa20cc2b03b6274a738ce712881559622a8568aac7122425f556186ae08cca0f555f864a1a7a342c5f70d0955762cd85e0aab709cc7cc555988ba158aaaac9d1248626eaaa8c76704d14aee077848d25754cfe2c495550b61429e13982ab214d4b4e2e585c52335493e14b828b004d485603e810125a544ee1d8849100b601e40e48733264a1e74973871f08864c7c0bf8092a1a7015499f4fdd88d60f527e5c07f05ce03627e3c49107620f827e0c29f0536082430e4fb583a2434a7a6c619109937ce2ca861e953f05a47e0491fa1de0d2c8be49178dee0d62481c59b1d0d238e0b3816f1f69236e34b8695031e37cc80448d18a86370244ccfe511c6395242dc49903de493a417c61908c11d4e20291f6802f005c46d40d382ce05947034017802e245c3538533002e1b1c48b405fa42a01a200bc06300c2017c01180170ea6034c54f88db10b63f1c28a8fcb0a7a234444c8357105e052c0988f4c9133216c030805f01a63f0a42dc89910b5034e42d80d31133055c46d40d380c2017444c882f06ae09b4115806100ba09bc06980c900c6017c7f38fdd0b8e240c89d955091331bdc44c885b2086247aaabc31f06fa0d3aaaac9b3041a09cc15f55538526527aaa8c06300c2178aaa7ce2f0b7951ae743829329154c5e0f7931728d55536052848299e71864679543381c250ca7bac0571ee90e260e28388a48b09f4922524f8b96493ca084aeb95d60e9aaa5c30f045609c2aa4c22f28555516025806eaa77040498243a585fa0e929cec31b273954e627194c9825a140aa63c2e526614d6e2c993ae9d03032c06686628bd3187c3bb85e8821b043411985b90d3608f49db8a9f26d539de03d808109052a6603e80810ad122ee2078e7691730c2c3268682916f1a5434b8120911f0c2c323868290db033c1cc94c8821b52d408645e781e202aa086d3d9044654bc54c93b721c6179ca8a92390b7e16dc288869b0d2604e408645e78bce223c45c88bb10da4d6c45b4a998b7e08349ec952f15323a043a294c6aa6b176434f5533a80a06fa740c6c7298d2a6654c92b71d0154be87180269d033a045bc551d89da13c49575315a62a00d2a89c11503795436320864d0545540e06581eaa90b52146215151806a062c9f14f57837e06ec09b91509ea30c5c1a24dbb9ea237e47ab8dbaaa030a9c1d054e389de14428bac6410c3d454603e8034a24f1ddc9e650b1a89607aa853cef721620aa4853511fa24e45441548f24a16745d48c686d72321429677a911b1e0e0ab485250a9a55e06ea78cc4c729c53be677c911f1e320aac8594ef99df20a9c1568f0c9df33be415490a893fb0e0c1bf89fc86c70dfc1b154f98ebe159a86fc18d21bd539e2c08566a9c30b7c172861ea9bf0b7c14d44b7808612da7aac1fd0541380e19283449b83376c7b98dc102d23d526edce031bb605bc7d94e0382ca059c70154d585d20a8aa63cae5298b4c045ea54c38776117a53dca7b1a7152ee1788666a887510c53250438d5e410aa42cbed06fa2e528b5c45108f5426684c91e1073a45aaa40d16128121a0aa33d17d235a1b5c8d853158272062c6884b1996324c52583c37f160d2e3e1be827b171d518e08d869ea897032c1cb535b86fe4d6aa21cd9704f62fb2a10c409084639329f2c6230c8e0a6a9b5c5b90d36165c2cc834726ab04dc01a534d864e0ca401a534b819603343335315974e0e1c596530797ce18d45f152eb82820d22972d239006a04e428652b1814a1202586c37f07062c32954cc4318764aa45fc4bb586fe2ed294ad17d22a20e748384cd999a615bc66c527b97360e1c58f4b198706) (ReplayFast.packedGroup 6 0x96c1408db48a471be44a085230502033c03f807d1b69148e03d807f04ba095c160881306be37a46e8959d114d0d7e0678392857b01fc433807b0df2229c4a38383057a096c12b83018582429440942bd937a178a140c69728ed080603f807d06f251b46a140878df61bdc04341cb9d3e16b47554087810e1ae4100408784020064067828101a2020415e81cb00fe3e0431080c700f6021ca52825b04ae1a6c161834300de006403e80cf0732008401693e301a202042c08567005214f49db956f272223f444688fb1196205c76887ee85030af406880cf018e01ec014801900fe01f4132826306ae0974160806f010e0d7c29e842d2ada55bc0db9391050221849d088388503020403d847f00fe3dbc14092df1ef63e0c75892011f250af6368825d010e08061008906850323142f588c88403244c2f588fe8397020403d8481085a4dba008c635226d00160088e73019e072c0d185c7000a0804497828107324f7a140c0cf07360212100c08100fe1882002c93710c2033c015825101a2020403d807100fe01f43338605030e001434d849128be0de4450887f070652e46d58def1c6e070406f82d32859068e067802b04a2034403f807d1c3a379c0d18667030e1a6ca2f8e2306f20d744358853070622320d1c0cf005609440408e2900fe068c71885c30c4224ba0e5c0cf00560944040807f0da6072c1008e1d1c52068c71884910762170c16b863f124a24bc3dc864325c624c42fc83e284031b4c040802900fe171c49288610402057c14081571b9a375c6f082d309220ec4303863f19d247f2140c08100fe17e4498937d125e055c9088dcc8403171c47241cb8396171c37b8932839700a4067802b04a2072c0af8dca8397033c0158251010238a41d8849100f6369403e8de700fe3874369805b01a201c408581c9039638b43798e2305aa0d742bd854b03121d1c965879d0e5e112407080e30c0a387c15e8e2a839701f46f381c9010238a41d884910a4215342bb87a925c60f842018e24830f020403f8622810b4da4067802b04a2034403f86050cce02140c381a30b8e218449b838710fd068e70e86071c61061e71b86071cc50216067802b04a2020472e8dd71c523d941a588608023033c03f807d1b3e0044042869728bd02160088d9f019e01fc03e80850bbe1a6ca2f40859b3e021406880cf010201fc7c0408781a2033c1004085810a00441bd8d9f1ce61bec4a388e70a46148436e40859b3e03442c093690b8239cc040807d1b8e37746eb854d092e0ec404284430f2e4b8c1f184031ba902166ee80811bae01f46e3854d00f636742368dd9010a4ef447b408581a2031c23486fb09b100466cf8e7300b6020403d807100fe01f47059369010e1f0c0e581a31b8e36746e68ddd1bae153424b83b1002246ec2248de10c0a573a008c2d50a9a0d743cd87990f3a4cbc965873327fe061c04280110501068e44a9369010e170403d802900fe01f446f8db31bea38f41ae82d5171e1e2497392c70602499c70c819d034649a46e14b8f81023a0c1d8849107c6100c73648df8a42237a043c5c1010201ec038807f00fa36ac72e8def1c6e1f0c6e980871cc11f0e0688580810f072408583b1092214842a687310f864d243c492c70f2a4ffc0c2844304fa09fc04380891ee92256068802d019e0084040807b003201fc03e86fb1c863e042c093e30bc6159c70882530586225471b8e631c7e19b440748959c36225444688a9171e205a44ac08100fa22549dd8e831bea3a541ae93c6912b2c3444a4e1b80fe38d2708c0cf018e01ec03f8271058a0c52705ce0b1b3e251c2e08e7310ce229c1c18359010239741d8849100fe38dc03d8dab10ce0cc49b48dd302ae0fa43c4878f0e1e4b0c9028e2304aa09647088ef5008207c410d4e0b9b3e37b64a38867114e0e0c7254d9f9ce6367c37c86f7125225042fc8e7d127624a42e088a727be222402d808100f601c403f807d10ce4da41be8dab1cba37bc6e98e3709220ec4085827f07c61e24381804300824bba6f5c2d303ee01047384d9f9cfa367c37b893b010201fc71a8e4f1bd6181c72c4deb9b3e0204727807d1bda1bdc37993bd1caa23da6f4c07f00fa41b26cfc6f71b3d37963e1935d27fd203e407893904f6221a6dac3770725367e73e8e73125224ec2c48db50c4e19244a085f90c1639f449d8db50de64ef447b85c100f612441d883e30f121e3c38f92c31bd248142208d9f0a9a36cc716825504b23864a198e469b3f01ec03e8de71b3e095412c8de5286637aa6f4c08100fe01f46f48e3d0a9a39e26dac07b00fe178c12a82590582204c71d8db50c0e369e6d38e0b055a38ca6dacdb51c920ab470d4e3b810201ec03f8daf214e38ea73ec6bb0b36563a72dc35d1cb539e62b388f69ce7246c03e8df100fe38e40408e7301a2033c37b86fb1f0216042b38e7d0c4239e430388f29c4f39f42e28e26ab9f034406786f72b9b1bec33155cb878201fc71c80811ce639f4303893b29ca24baae4c53d0a25571e0198031065d571613595c3a81a0b1a82ac2c5058e41549a955c1806213ccadfc1930ad156f617180d8ab774fb42778b02ab7356dc1478aa6ab6f00d40c893e2ab6b114424143c180fe02041e055b38526514c625c2c501ea02a218ec22b057d049e18e8127066d2bb607c92fa95d3)))) (q (q (ReplayFast.packedGroup 6 0x2224435887f06ae1bdc44683012b0500160438275000a01940a88277114d054613a80cf005609440438de926d20014032807d0726199c13b8867063e0df415e872f0eb205442e382011fd51d6604380c700f601f41a081eb036e3db43f6472f90ce1acc06780871bd20e4c13a802b04a24da40028065010201f41369165046624a42c3854f11ee1a4426f856884ef033c0158251018e09da333c0cf010e09d40158251000a0194063893304ef0d5c136826f04561bec18a4275810e37a4002806501a2033c040807d0b8209d41ab86f707321bec72185811c22198c2b3822b04ee220449f88a310121e5c49c427790f2033c1cc835f04ee09ec40b87fd2a221fea1afc35f26fe21521afc30106fa21a213bc07b00fe199a13ac5c1010e37a4002807b00fe222443382750bc60c8c13b881306be229c1be872f127609ec333c6671e0d1cbe040807f280d199e01c80dd010201fc8978757225909de03d807f0456448c12c82c084eb00140438de900f601fc9bd936910ce222402a80cf018e020403d807f00fa204c1af88a706fa199c4a0831505fa40ac88d91571e2a45647ea827704ea12441d880dd00725142333c07f22ea192449d93bf128d0de62c6862904f61832043c005010e2124433837927461fb21bcc005010e0de21cfd06702d23f6a1bcc84910ce0c649c5939e8403055c4734087810e4edc06780c703c6415c00c8029028a057c03e820102ce05bc7cf4201810201ec038807d04023a6c7b18f5f1ec23d6c06e803905aa0714208849121a50c061bf838310a50af681c85c72045021e9db808684fb031c0f5416188223a3a043c0c703c6034406780c7057a4e440b09389060214f4043808102ce05bc4718fb11f5e153413e430180ca05cc6ed42bd803200a40a2808100f601f415e872f0e722274067807b0056076c74e80dd00721d5c2e085c704a23d9a15ec7cb27421f3a13ec4111159080603f8f6902d23d3a0d1c1db073d054602a808100f601c403f807d21ba408c77f90fb1f8a43e484f81f101ba00e408584110762017a043c0d1271215ea042c88d04f624fa008c87704f623ca002c0050022021404382612855021e2c994b3010e50ac129827c810f033c063831528561be412f82011bd9021600880050782033c03d807f005609440d1837902a20d7c042875904be021c15e86670f320aac3f987f506021fda3ccce130b8e3822333ce390b8e3872043c35f00fe21fc43088a1125e201c13d837d1c6d02160a8835f000a00440d183c101a2033c3338087010a572a0a8c005018e033c1bc8011062a068c3cc86fb02a11e6600280c7019e0de400883c1004e37a40d1802b04a201ec014801900fa0e643ac825f028a078c3cc88a10fca217c0ed8db68f3301ec03f807d057a1e6c2e38e391c261e646de479b80f601fc03e8e1d1c1236e43ccc2ab10be1f223acc0050022068c067802b04a21bdc4998e210b8e39321bcc00500f601fc80241a380f601fc802826104ca0bd406780c7062a16e434d81a30df6033c1c9802b04a2219c453888912660df4ac141a3819e01fc03e837906f60e6437b83a1114d004600881a306be37a406783990dee033c015825110ce212469e89d48e5f3bac70b42bd9b5a171c6d2427d819e01fc03e941d05021aeca2f41a3800a004406783990b261aec95f85de8113369c0448da3054e36a2044c2a905563832008c0050782020403d807100fe01f400882bd0f8e219c49d88a727be4da444481a306fa37bc71b8dab1cba38fc6e9827d04f609fc070849107620724085913b0e5e1d6422092cb011206120a8c8a710ce033c03f802b00fa24cc12881510603068c1be85c71c450af60028011057a0c0445086f7010d0c0637b8200857b1bdc00280110782080404386fb0579021e067800507820344333802b04a2021c71342bd819e03443338931126e2184497862b0706398a100c3c101a2033cae694e4810b00141e08085010e24ba0d1c07f00fa38e472d8df0810f171c0d1401184024f7c043830107820344067807b00fe1bdc37d82c30cc653940088869128a205c49f837d05fa0af2008c37f00221e5c401401180fe203c498801112711e5e1bf807f22be2432180d3df10f1021e9ef886b10aa021c180452384ba1792180c7f70782228c06880cf010201fc37b86fb115222947c093b08403033c015820104a2095ca1542bd84f6446a100c0871026229c1e0893b10ce0c0449985930402179444486bb063e09ec926894682a30dd4444408780f601fc9d24005819e00ac002808710ce05444998251057a148c180c8a706020df49ef8888860301ec03f958304c60c02291c0cf072601ec00c807f005637a429182c3047d148e6f489d4857b021c4948151126617ac4a080cf00560944014815f10ce09841878265114e0af4ac183931bd2374485c85c721390af61be88891bd237447de834b21390546014815f010e219c040807b00fe01f42e08523057a098412d8265050245941bc88a711120df491a91771fb63c7487290b7076205446f542bd810e148c15e894100f601fc3cb93df05822224106822b260221223cbc86700f601fc40993df1112229c1be82fd223645241318ef48a47033c03d807f00fa148ca2f839b050237a412e825b04ae0b044098dd1214642b41548ef28a47033c03f807d0a46) (q (ReplayFast.packedGroup 6 0x123c2468ead1d723ad43fa8e9d02d21dc474c47f7800600348fd47f58956018c75b80050fea1fdc06c47fb80f212249a847f79d6e03e46cd85db1d4217043fb8ea90ee23a641a58eab29264b142b647f789564b5a3fac65b0f651fbe24487691d5d1ece25585808ee3057c9fc81190e55077e36985808013170c204866f01de122c00483e325c6077a004c66f01de1024245800903bf1e8c26040098026002433782d101de1dc418182a50b86102424592f525ee01a49b88d9b1d42095c74f82a71d462dbc30281df0f661e7c2604771881219bc077848b0fde1dc23f8cea505a203bc205921b1d421fc43f9c2551d4d1fc6752840b0cde122c0778e9f007601a438d87ef8f4e1302142c48b09323ac475c83e50de64fd426782848fd3045c74d47e7800a19ac3368eb11d4a0b8c3e047e5813206fa3f1c31f26b10c76187831c8fc32e8c5f2837d17151f6e5c28c3506fa2f7a3ecc7d9164e0e1c5d047d987060dfc58947d797460e0c1bf8b148fab1f544ff8a0d070e28823eac9fd14160df4509465f8cbe09c23e9d0711bf205b47d547d1963252123e7c739164a0e1c5cf47cb8f960aac1538ec28f973afc1548fba8f931f244a6813112911f26095812d13e50e36074838d0f511f1e1d591fc8f8733146bc414d809e05323d4c46b2ac51e6e16d935082a3054416247978c8255723acca73140a08545b8473986fe0e0c588472f8afe021406c4643823a064a1e0c0fd2a890c061c18b06857b2d645e0837d181d09f65e58b6706fa306213ac40b07fe39ba100c415240500862c69392802305049cf4005800a01ec03e827d057a004418083c10042080413a882b108a20f413b85f1036e20e43e585931daa52cc13d87f084eb0084180801104fa001413a82770f3623d42f8942b11e109d618093cb04020d6c1e0801104fa09d40024201804209f43218de910ee08043e887c310d5190e01082bd04fa0014415881b04ee508c3cb40218c8600841808011000a37a444385f126b621fa010c0210c87004415e8758804309f4010835b06020f040088005279609d639c85f126b601ec03e81b70fca24bc7ae88068043004415e827d004201ec01680190056190c13a88451eae1fa213ac64306020af413e8005004201ec0168029003200ac2f8872f04e91e6e11983008e5f1cbc0a0935b0fc9190e091835b060200a400c819d02fe051473b854b07820d7c32193cb0fed0d7e0ed81a6860300443cd8de9060200143d485f70f8e1fa41af81db07460df443247c78f3609f410047a991c200123cdc011057a001442285f7106d1ce603d807d036e1fa44078ed4802309f480d827d057a001400887390f2f1f2c9c4879b104d1ce613e801104ee00146f487390f521e5a3cdc27727121afc03d807d0f351f0e002827d1bd21ea613b93890d7e01ec03e87a90f3621c23d4c277019e0e4c9b293890d7e01ec03e837d10b21e6e29c87a88f2f00449c487d7000a215c3ec47398fa63b546f4886b0e720f049e588a304f61fda39ccde910d601fc3cc87c70fee45d413d88a28c87228c44b88910f8621aa008c79b0f2e1ce432180110f3237a43fb88a3112e224444f901d10d5004613e879b0f2e1ce43218de9010201f43cc87c90022289c40487fd0fc21fd2008c01100fe01f445e886f0f9e05fc0ed9010802301ec03e808b00221f5444081db02fe3b3a008c07b00fe00440ed8ee48fab022c040807b0882076c77647c98fb61f443f187d50fce40743e447e182fe076c22090168f8709ec3e147c7800a227c2f688a08f3301ec03f937a8c8737a4002808100fe190c8ba86210f32189c35186db000a1f1c2f6887d06fe227a3e3c87f06fe228239cc7970f360af413e80050052006403f8145106e1ce42f6917510711e5e3cd82bd04fa00a400c83c10f2e051439c479787821e6c9e588ef0fc2200c6f487c710f209ec3cb47cf90de09ec46347c79bd2230c3e1c08100f601fc03e808b1e163b4c220817f11011ce641587cb104620f422087388f370af4419808100f61e6c24047a98a861ea23cdc4cb0f351ea676e8e448f37001445a85f50bf6241c9ad88fe8f2f001403f890d078245d447f85ed120d1ce6040807b00fa1ce43cb9017034a3b6a3ccc005126e17b44964797810201ec03e87391ec50af600282bd276e353409587e0857b001415e8331005200649db81451aa91d6600288450bee17c441b872fa7b220e2333c1232a41054600c802b02a10d7e002889f0bee2292180c00510fa17dc44342bd8a6614e44664277a712008403d802d005200640158275828e3d5c0a54201804201ec016801900563d5a002c00512350546187823e810b0344040807d29cd001600280d1005a0fec00280d1005a0fcc0a8820104ee020403d80d10052057c06381eb0a7a149c35c80cf004200b400c807f005601f47ab814706ae1bdc2c086fb0ace390c7c0834506920af434d85e104a60c7440180850fb24ee43e74085819e0e5c03d807d1daa404c13a8084857b4eec46c87d92a72233213bc6b917a108060148019040214f49db81450a2509d61af830110d508060a8820104ea0c6c4194275903621d4a3e88708403031c0f5807b00fa0064014814b036e4e4419b883282a3033c010802d003201f482b93e2810f00b400c886c800b09d40438de9019e00ac1288393000a) (ReplayFast.packedGroup 6 0x23864708ea51d4219c42ed90d30d06218a470c7f72465228eab6842b11463a72465c1631d32015c059803111c20b8417182df1d423aa475181cf00ee232c39680e91d620fcc2138429259e366a39bc73727f523860b18e99004600a446fc0d910d203fc43048cd82d23a723a7c1631d3200c40e881c91d6a3a6c3a7811d119923664018ea0919b046c1fd48cba5ee4cdc9fd489f8956129475a854d1d5d1d063a092f703ee21b61a582428f371e6c75b485383da3ada318c6311d6d1e2675785c1282502fe2438105005e12b425784a91d5a3ad4757854d27fe0ec405f473b804600a406d80e901b2128c75843e7aace0fa208dc5d50bba1a7a05fc44906b621b2059c02f059202cc3c48eb904a202fc74c811902360c4205fc0290592008c05f87891d7200bc05982510ca2036475b864f0b82214c75680c3020a1cec44f88cb1b3610440ab816907ce3a9c74e879104aa1c6c41c8e9e919755b412e95731d39227e7da88ca8e7700a41648023017e1e2475c802f0166094432880d91d6e193c2e088531d5a030c39d8791112a102444f88cb8b023ad244aceb106aa03f4430ce9d02d2366a429c0b310a61e2475c4853806222523c4c78901652126011802901fa4db205fc0b3017e3ae43c4c2d110a51d1e75a81cba7fe3aba05fc0b3059200bc12880bf095a3ab42548eaf076212bc75a84a31d6202cc06181050062006c01180290b823adc20483e30f124b1c0e5835b20824ffc188811f1d35072e05f8659059200bc1518ea305aa0e6c75440bf81660b240118029005e036405f82a31d460b2c7528747039621ba3a3c3130cc102fe01482c9004602cc018801b005e410405f86ef84a20c462e99534817f00c40148023003641041ad80b305920414017811b09ea047c74c84671d363abc12885c10bb63ab41b98de5263a3ad2059c2c90062006c0118029005e3a8416d82d9059a0b4c75c8ea91d4a3a8c4308eb1017e528c4348e9d1b362124820836d0e8e0a74a1783111d3e198c330803b0dde02cc08d88c982d23a62059c5c1018602cc34f872b1d5a3adc2058757257a3abc23493f48e8f3a841698ea305b23aa4424836d017e0b6c75c87471d6a21c6379887109ea160a3a3cea105a63a8c16d8eb90c323abc30282d91d5221241b68e9b06b6008c4308eb1018604142a693ff0e8e1e7496f844690933a8416482d90aeb0e4c75440bf9d420b6475482c9017e0e5c16d8eb909523abc2568ead076212bc75a802310c23ac41698ea305b23aa4061810506b60db474d93ff0e824b8c40d8848817f0b6c75c84a91d5e12bc75a82d31d460b6475480c3017e0b24082802f0da61954151835b06da3a6c2a693ff0e8e1eac2ba486185b63ae4251886090eb071c43a489d8b8a0b6c9b8875d0f4e22720aec2db0a42172c0ae47bf8b82176c3df8eac918f058c74c48c5859a55b474e80eb095a070c02c842b0e9a17041fa909707be0ea47578eb51d564d0496f878107aa3ada3a6c2cd03de4dc43aa874d095a1da41f98eaf1d560ea47ee8eb691870b9498248bd80ee0a9c95c48b588561da2456c01f00dd228e0b58eb281d303a407688a28eb70ffc3ad479b85b61e6a454c207054522962cd86190bc1039e07580e711473a74ab68d9a860b0b4418248a18ada3aaa24ac499091e12547568eb11d5e109c3b4489f8a420f9a429cea51007096475343058cda0c12318c063000a036493082c905da0b8c7518ea11d4a07dc429937101ce1d743bf86310c0e200c757489d890e127c758842301d2130244bc0e921a522562ed8891895a0fea446c0ff200d17fe75583ab0bfd208e12d88231d49221e12e8ea6910310747554853800a171c2e28ead25da3ae23f4c07703ee505a0aec2490e6e057216bc66f296d072e03b85db1d5a016c75b80db019a032c06381cb1b3603f407c88691d623a74752848b0ce20b2c15388532571072e0f8820d0bb63ab475b80db0076104403487130e2a0b5c3878ea5054e072c10e42d782063ac416b848b091e3ab42ed8eb885af03fc74e80db00ee1fa416a82d71d524afc75c487f82be0464a3147e980aa05a43f487b490fb05a441b48778f0e1e2c3b38ead0b820f9c2088eb690eb123492c48718de618647fb486f9d4e095474f486d8c0a0a8a435c7fd1d3d21a602e80fb01b1219e0e282cf0f6921962458489091a123c7568eaf1d6a3ae40409413298e1fd47524861859a0b4c75293571d45217e1aa80ff09161224246848f1d4a3ab47578eb51d721fd4a094859807a3aaa42ac6fb0a8d214e0e187e983821fa2424c3e3108b171c75b483d83a207343f4c7e91d3120e607c83551b36206c01d8832906f057c74c483381d201a2415cea504ca3a9a413c0ef0ce21302411c0091d6d206e1ff8eaa86070a9c18145ff8b863aac0e5840323fa26342ff48178ed23ab231cc3690da6033417482b7285e0c5430286550cd218e475c480f80ee50b2404cea323263a6a403c0ef05b6102c90d429f800a3ada0f6c66d0b8a0b340f6807700ea00347518e9b207e4dc41b682e9054a1d7414f877f0c0a18ea0f6c2cd00b248fc98992b903da07dc3c182a51d4618ec8bc8b6b0c0a0da49c6479b8b8a1fdc3cd4803894a018c2e292611d4607dc902903f25920a9c3898e9f1d5615b46cd87fd84c63a9a3b8ceb10b820b343fb93510916))) (q (ReplayFast.packedGroup 6 0x58c0bd88b703be3ab400984911d5e0a142f2401380263ae405f8ea90de600a425a8ea502ba008c073844901b2058c74c81c900ea015c0598105264a4b1c1cd835b0312152c33f40bf896a3a941828ea102c63a641a580be896b004c75c81631d32008c01482e50e76237c224c0131d72058c74c81c900ea077c75680570166121c25484af09461ccc7578eb51d621e4422441cb80263ae40b18e99039201d40ef8ead00ae02cc75280e70ba21ccc3c881cb095212bc2518eaf1d6a3ac4224c3b10a42206c1f041cb9d4a058c74c83051d4211241a58ea902ba05ec018801b004600a40e584b500261ba475c41cb83be3ab40b18e9902f6004c75c8ea502ba11241828ea106963aa431e8eb50a4200a401180d901ce0724059807500ae174439987ab264a4b1c082803103961b4c2bb854b0a9a3abc30c846683974d2c1cd861906b6072a31ec02900460364018801b0de650041cd904110e20dda2e8c1631d320c14750844906963aa4752815d00263ae40bd81df1d5a00c400d80230052121c24b849101b23ad475786f32802186425ac39b2082517a224cea502ba077c75681631d32008c014863d1d4a02fc75480e700263ae40b18e99039201d40ef8ead01660414968835d8a423ad40c1c4af25ad02fe0ae80e700263ae41828ea102c63a640e4807503be3ab402b80b3005e0d74992910d0ba2060c96387950a423a8c1ad8eb5017e0a8c30286191d5e0ec43be844886bb077c75681631d32008c014863c82bb039c0098eb9060a3a840b18e990392077c75680b3020a00c406b82f105d63aa4751834b06ba1d042e88189092e12442a58eb51d5e119c32b858280270c1475081631d3207240ef8ead0166172c24c801302ba3a94073873106961fa4754415d8026035c0ef8ead060a3a840b18e990392041416f82e31d463aa40fb835d069605743e28eb50eaa4b1c3be81888027077c75683051d42172c0b18e99020a008c014801301b603a438380d91d620d2c250849d1d523ad475784b51bc9004e0ef8ead09320c1475085cb02c63a640e4807500ae02cc989873325861e4439894110026055c1f4473183be3ab424c81631d3207240598075060a3a842e592328e0f077c75681631d320414011802901b603a406c8eb10942127475a87311d5d0c1601783050e0e039c752874785c20942383c3050e9a058c74c81c900ea077c75680b30e8e3ae4753825d1d6e366c2e187068e8f0c1401787468e9b077c756802f09323ae43a3c2ef04a10e26379867e860b0c1475b418382c63a6403a81c9020a02cc02b9325258e0e240c187791d3917460b18e9900ea072408280b300ae4c949638f9b06ba06741c481e71d390c160bd81df1d5a058c74c802300520c1417785d10c7b121c2458639912a03622e8c16303be05ec18282ef0e7617040b18e99039201d40ef8ead01663a9c12e87071b350c1645b83230bbe1a6409041df82c63a6402b80b303be1e6c2e0874d0ba23a842ed8eb91d6e18e474d807503922124989876f0f061d1c75488031d4a19b418283830c791d1e0b18e9900ae1d343cd85d11d4218e474d81c9016601d442493130f064c949638eb70bb63ae412785c1020a00c400d802300521f9c1c9835b2082046c27a81890c7a18ec44f8605197a1b4c2c1874690931e6c2e88ea1049e008c01480db01d2036424f8eb08c73047408f811a8ba3077c0b18e9902aa00c401481631d32077c1a58ea901661e6c2e0874d0ba2366c3f488491d4a0e4c3e08eb101d20e6402b880f1d46464c74d8075247e4d4498981ef07fa1e0c74f863907e521262e88d9b0e9a1e6c2e080b30062039c42484ad07e60ff43fb93509093039c3a681631d32077c1a58ea910a63ae23f4c2e305d23a9475180e7101d17460ef81631d32221c42f879b0e9a058c74c956d1d3a070c3f488491d6203a42e08ea704ca098c7528e9f1d6e3dac0f680751d723a6c2eb85d1252d1fa62e082e3049e0ba47528ea11d46039c3f448879d520d2c42fc8871d411d3642f8d9b2ada3a743cd85c102c63a6400d88a302d655cc0378eb304ca097413180fd092a3a947508e9f1d621d3475c485f890e077c0b18e99004600a401792cf02d2125474e8eb924da3a841a58ea905e2217c06c48e39d52498475148e182c63a64011802911c11e6e018879b07f523867cb81031d524d3c1a58ea0919702cc3b38ea300ee434a3cdc1631d3200c401780d7090e12ac24f84ad04a23ad47588eb91d42074407483f71d320ff4451879b1b35077e0b18e9900ae02cc01881df090e12ac252849f095a3ad47578eb11d72074403c80e90e661e9c46583f707fa3aac75b866b0f51232e0ef84ab1d6a058c74c848703a2127c75880e901661294757807900ae1ccc3d384ad1d72033400d83ef00de366c75b84230cd613020efc03103be0fca3a7d56d02d63a720efc1631d3200c44718ea911c203040e881c303923ad474e8e9b2ada047408f8d9b0e9e3a841fd81df0e560d54318c6311d71077e4658ea5016600c41fd85c10e56091c75c875d0cde1dfc0ef863c91c3238c75483fd02c63a640598031004600a445183fb1b3617049678169084e3a747558eb11d6e528c01e80e910ca2382471c3fd02c63a6405980310046073c1fd85c11146366c9678169084e3a747558eb11d6e219401e80e91196) (q (ReplayFast.packedGroup 6 0x504a003c013017e03040af800682ab004c0aa8836817f07b46cd80e901ce002475082cd108a0b2475b400781d2002475082cd03da366c0738e99000e170475b82c923aa125c7578eb510c20b8c0de81e2800f3a6407480091d420b3407380071d72172c24c80bf120a055c9194007800e3ac407480091d420b340f68d9b1d6e171c8ea8eaf048e3a8c90292c90e262282123c67b0e01001e07480091d420b340f68d9b01ce102c2458845000d002600482e71d460bbc75c80e901ce07b46cd8eb70cda1fcc74f83030eda07ee97a88a0801301840048eb125aa3abc12381fb1d59091e0048eb100c2127c12341fb80123ac403081fb1d6a1284123c29f01b107ee0048eb100c23adc07481ed1b36001406c84a31d72170c168883d23a9002603080e905ea3adc00280d9048e0b5c756800903f60942123c1ed1b363adc0748013071a3ab42ed84ab094a3ae475a8eaf02be0c14123438d8b8207b46cd842301d219c40048eb9095e12a475a8eaf26864b8c3d191d303d63a72181c2cb06050c160e88e98848b00f420b838c81d33a940748eb6839721f474e40e991b203a400285c50b8e3ae475682e5116103a600b88d901d23ae40f6824526a63a8c0e5920525921c4c0f68d9b110207b46cd885900d1091616d800503da366c06b8487048a0b2475687c1095612947588eb51d5e19ac21187fb113a07340e981f71d363aa4751836d261e07bc74f42c98822001a122c1ed039503a600281ed1b36008c1728eb101b203a424384ad095212bc7568eaf1d6a4d0c03c878f25c64b0c3ab803b1d3e094c750933d240a09147548ea30caa4c3c1b68369285d091699e83991d5107b641587fd1d6e091475c800500ba07b475880fd060a127c06c8e9f10be3adc33682c901ce55b474e85c503de4dc481f92f7054e1db475191c705d23aa2122ceb7000a01740f68eb101fa0c1424f80d901ce0bd4ab68e9d00260bbc17582f11d423a8c754839d0ffa3a7c850824503124912182c1ed1d6203f475b80052ada3a7402e8ead060a0e6c75c84a301b20bbc17582f11d423a8c754920525ee1db4a39886a87373ab475b866d0ffa17fa182c0fd1d6e001402e85c70b863a8475c82ef260907b642f8013106e0b340738eb72ada3a740e181ed1d5a122c204902883db55b474e81c3059a016475b867101ce0c143a78eb308561fbc989876f238e3aa475381ed04c63ae44628e9e860b0b3475b8079017a003475783b5094a0c14759841f104e1e8c97b933726e10c1603c88b51d5d0b7e1db85108507122c1ff932683f73ae42548eaf095e3ad440d83b100f2016c0748487048207ec1018e9f1d460b2c41e88bd26261cb4338932f25c60a0c1f083e30c12147c2e742d79d4a19c407384ad094a3ae4757825103f6080c74f92911d45091e211805500f20b4424392df05ad079625980e70ee1072e0e58d9a83bf004c0af41cb81ca3a7407492f31d6106369578e9a83130d2c41b4183839e231a0aecd9b084e004c059c15f259d008e08188c2802700c40ef8ead00263a6c08e811f0046121c24c849709223ae475a8eaf0abe119c30a869f0dda5162011c1e51d42062475a81df1d5a008c07480e703963ac475280d711c20b9416f857b1d723a8c2e593fb28520c12011c1df1d5a058c74c81e51d42062475a80131d36008c01480b30386073c74e8ea92ada060c6cd8eb902ba1cd475888071d4a5014998415d8196035c2bd818d03d102ce0f28ea102ba3aa40ef8ead108a079475080131d3602cc40791931d4505760ef8ead02c63a640f28ea10696091c1cd8eb902ba211405981e524663a821cdc24703ca3a840ef8ead0166172c91981df1d5a079475085cb0c4e062475a80131d3600c4011802900ee01e44828ea31d5e129c2af846701b219fc30d8abc848f079475081891d6a004c74d81df1d5a00c406b824700ee01e47518eaf05d6157c2338eb90b06186c2e58abd1209091e0f28ea102c63a6402b80b30e5a4bdc1238eb905d640ec751424783be3ab405985cb048d07960c48eb503ca0b9c75182ef1d7201dc05982e11d4a039c0b18e9900ae0bb475481cf0e661e74659830580263a6c0ef8ead0a96157c8dd8eae83cb004c74d811f023a00bc1cd81e5060a366c0ef8ead10061fc21cdc6ef1d710c160ef88231d590b8e25395b083cb062475a81631d32008c0148eb1094218e20e5c0230052036c07480d909423ac20c4c1891d42058c74c81d103be3ab429080b310063a9475380e704ba09540e58d9b1d3e00ec034871b1196434c3c885c12029072e12e8eb70822366a0c4c189060a3a720c4c1cb1d4a077c756839b1d72172c17181631d3207940c48707069615d2171c1df1d5a058c74c810505be0b8c7518ea906961cdc7da41e580263a6c0c581cb03ca3a921cdc1cb1d4a058c74c81d103be3ab429080131d3602cc08282e50e760574968830506963a7475480ff0726062c0f1415d80263a6c018802f00ee01e4751815d1d5d0c160e58ea502c63a640b4957304ca366a142c619221d02fe2e580be8397039c0c4c1631d3207440ef8ead0a4202cc42280be82bb12a430c82a30322119a05fca032ad20fa2009c1df1d5a058c74c8057016601d40e483051d4212d475281cb01ce17040098eb50a42125c399879107cd004e05f8ea9005212d401181cb060a) (ReplayFast.packedGroup 6 0xb6416a90da824f07bc09387fa8fb730940ed89cc833f067ca5c47d98fb21f6a407c37f2611202634b869d1151046608c815e900f1a6c34b869d040e52bc88785e090071aa43518b668ffb347c35a8b9487270e4c37a47fb85b221b213ac40904e91fde22895c08feb12446d0475b89161d6a059c10301651fce01c91fe8fe312a47a6406180c23f2a3f7c42d07811fa60d7851e8fcf01ccabb429586560a523e9c6b90bc1043e00d810e8f97025c412465f8cbe09ba3e3c0f328891dbe029929e81c300c40af408d81c2468404642db85b61dba3e2c13f0272288a3dfc5ed18fd0be617c86330ce91eee1be878e8f57533c2db86990b3214447eb93608f3b04b47b9479b8c5e19ca3c8c53d21a91e3e18f92988f174fe4995850c8f131384a6447838bde161c7ec4779aaae1eec91a477385de09ba29ac53529fd1dc609693f08eab1ccc3b383708e1f44a479582a922a91c0e3818d8d0c6a364a381c62b0c5e362a2c5cd911b3218a46cb439f873e392a093c1ef00b20ab402080730eaa162c38f870f0e064e04093821a8edf12642e5925c8ebb115431186210d321b9c2b147578c9e0f723a7c6230c3a1d3617586648e8714ec2998539189900fe01f8c4f0a62334a3a0c07725fd19fe33f87cb1d811cee14c820a8e6f414c7e181691c411cce17682508e63076c953472d891612fa391c04307a655c4047468d8d1a16c238cc1550d3255921f3c05b07cd1c3638b86228e0f427485b834b1f791bce0b4816b1b611bbe14385a5252600740a2467f81061f2c7dc82ad1f9d18f690983f28c73007401781468c63032c0f44615827a04dc51143e9892e14841f44609a08e3b8c15590508c070df41c38bf88bff127422f45d185b2225a2c1c49324f915de0dd804f037115d602980510379157e9ba94bb06e1155602795308a3f04440ca44d7809e02a225ad44103ce41c224acb0d1641121e53d8d728027004ca3784870bf617d46bb4487a8de360c2d3946f134d1126019829b05420baca2b44478b4605521f3c7c709321c321f1c04301be0684391818487c30a4c16242d3827a0b4a1cdc22d29e10e3609e800e86bb56148ba925528310d562db95151fa10c1632089028607191c3a142e7a69a0d1a171c1db07450b5e186826a85a708dc00742878062007c0a241cfa89e073c14342c98a72337a153c081094e036205fc0bf1e363bec1538f10853f27ac0958afe850f513c68a42479fc23e2c0b38e5083f707ec911866d22d107ee335866f22e107de3178c5083db11042aa41e585a6203a0efcdcf0fa5060e34a81df2546060a0f1c3192a5a3a120efc6a1152a1b1a0e7c53919a5072e1a88519253906362999002831314aca7e41838d76345c299902c83030a4c311415d828640f4007415588aa188a074c23702860d1a073c47b0906032607b80a68187012c8a040bf817e448415590b4817f0ab415490aa81670b94842406381da44fa009d2f125f2320c64540098cba19942548622800f113c1ee400383be3a640f68d9b119a000c00380ff1d4a0b3c75482cb1d460b4475c82cd1d42030c0ef8e9903da366c0048ead00261c4c1ae88768027001c07f8ea500123ab400182cd1d4220e4437400980060b2c75182d11d720b343c58ea08007001c0648003001221941aa400983be3a640f68860800700247508003000e032c753825514960e4c48b800f864a0d1a004c1df1d32001c0f68d9b02d23a741aa800f0e260022007c00303da366c0ef8e99000e036c02a92c9001e1ed40aa81c903a240ec74d8eb51d460db4375944a801f01dc03a88088007077c74c800703da366c0018ea501fe2332001c00701b607b46cd805503be3a6475481cf00061ed4389800f1d55000e75481df1d3200340018e9f1d56003c38992c910da1fcc750400f800e07b46cd801301820d540e5400385ea07b4106826b000e018c74e8355020207b46cd80771d46003c00182f503be3a6406d87670b8205b475b8671084601a438987190f0e1dcc3df86030d0648ec431406383da366c0ef88c8801303047554007800e3ab40048063095620f475a4063800e3ab40f68d9b0012077c74c81cf1d5202fc0e48e9b00fa018c0e88eb507ca18c2004c0b31d6202fc0038ead01d2002475082cd03da366c0738eab007a105c86987f700f21e22060c03d082e20ca059c0bf000e3ab403180e900123a8416681ed1b36039c02a849f01663adc00280d905d63a8c03b80c103f61cb2060c0b3000e3ab4031849f1d6e001406c82f103063aa2059c0c1000e3ab40f180b31d5e3ae40038ead093e018c060818902ba4984751860700123a840fb80bf01d20b3400992050eaa1d7497387950efe0a1c31d835b0cd2135c23484470a9606040c6418981663abc03c80071d5a127c05f806301d2002475082cd01ce0794407818911c507960038ead0182078e2e09106831302fc07480091d420b340738013031248ca0aecea9093e074c0e28eb51d3a509c58740c1800e3ab40f6815c8167001c7569413001207b46cd8013018252ac05940c1800e205a05fc1ed1b36077c9678487000e3ab403184951d7202fc75a848d09263ac4757842725aa425c32684da817f125475c81df1d32001c75680e903da3aac05f8eb1084e21843fa9328817f07b46cd80c1000e3ab407480091d42122420b8eaf03ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x386e26484d101b1386618886829c2f0a3c15f4e1388ca38460518b029bdb050c6f6498b813603624c4c9890ade262a706cfe102d2394227ac4810ac6025c27a4e0b8ede1442704c67d04d5254e4a98533156537de2998d169beb0fbc06c4df1822206624a2c4e112891f163e285109bdf14cc6894ded827600d232dc65b0cb203626f5c13914c50b5e03682d69bcf4b645234de5a48634326f0c2311bbb4a0c7018ddb8222051a6ecc45301cd375e0ed93ce9bab063c19287089ba331946384dcf92de2892632cb330e0648ea62ecc650ade3172443c011110d373605281ba9b930e1c94e856b1b92435a6e5c56f253937260bd94649b8f221c2864ba18c562c525cbc1231741180e328865301b10c061808b1b0602180c5cb486d8ca2500c25283dc860321b41be83011679370e7f88e5f02d241f2103c20705410bee26f82fa9b571be46d54d5582463552598d243166136f65e5850c9b731aec511869e933b14444ce84f109de08dc11280349b6f0c1c18680d89b6b1aec32786f4953f2a7c6da904f02da3ea26daca9f1bed36ce6d98db508da11ac78f4db5a30e11c47904db39e46467c237918898f70b2c86d4aa3a55e06f254bcaa30a662a5a62fcc7b0a66317a6d8c1411c0536b66e490649b571bdc5c7cdab18d22e3c3a94dab8e061b246384da9849a50526d3c26d04d2369607d806e98cf045c688477385ca1dca0d5c1ab18cd24be31c8346802f005c49748c5802e231247dc01711f5236600b88d889eb005c27a476f802e1dba443c017110d20e600b883890a7005c42948a1802e22823e2c0170f891eae00b87aa936b005c4da470d802e1c32173c01705cd0a9e00b82a69447005c5114615802e1852181c0170605368e00b92d48047005c0114da1802e3f22531c01714c5367e00b95bc9b3b005cadc4d9b802e56da6c6c0171fa11cbe00b872e9a9f005ca854aa7802e2a9a6a6c0172a75350e00b921486ab005c1aa4ce9802e4542659c01726d532c600b93149917005c9724c83802e4d32520c017148122fe00b88be8f1b005c3c64c7f802e4102626c0172a1d30d600b93309833005c9304be5802e4b825efc01729451dee00b877a8e6b005c39a473d802e1cf206cc01701b100d600b80349797005c91c4ba98e2e3a1a5d1c2930eb92e86052954d037a10ec65845e98b3617a25c7c5f718dd2d9e05282c4962b4cfc33a4b139fda1b12587ce7d24aa1d5a583c4e128352b3e1e794dc87cb005cab28191203e11541b6870d0c420f942678ac5812e120255ec2932916060201bc03706da559201bc45502aa18842cd8036816b407ca47869901692ab6257858094cf005c0c78a67201204f449740b588aa055405a8566953331641908c7a94f7005c27a95590069299e0078325031e523c2ba90312a412886196832502891c5e00b871693fb193c48142d385a627f2509c64f1cfa1da41ee4a03851e029450183bb0905280e00b9151006a0db4a8949fd802e5234804828f09e9053600b807b2a1605320cbc36d032d031629080c493e7005c09e9354939b005c4638293004618821e9c3ab07a527162708502933b26741a349bb82821442044c0891df205b433f49a78a96117a4cec69d0a2126361158f88930f055c7d9498584663a124b8d1eb2206171c8e8494986fa540491a451b8a363fca4a3c587288d25165568500923f247c7f14941864a412249fc1411277144449cc69d068924de293923a926748ac34c901e9263146c7f8492f8d3a13d4496c29906ed24a6149903106ea1a6c95f8e868ed713b43b5475398e217e46b7427584ea3a343a9920685d7187431182eb2af52026174880884eb50f413a8e7a924b0c7c18d8a72922f076c7bb4607a3d647643039134922711b43de490d938a26ec2b789d2920f19ac338916e91ff52bc15f48fd97d217e45d448fb80fa0362461c8c3159d0806201820091eb47e490583ff243d23ce66c8c0e91e3482490e8409244d23be03980791db5239e2ad84a7298523968398f27034240da471cde9072d200e353880291c3122423684bd2636024228dc51b0a4214648e5451ba39a146c8f048df87da0c8a46cc69f09eb13d427980348983123c33784c0919b06042548e86919748f46a748c98b460a4430f48c785260b0a417c4e91ad11d96254882e8243064427a8120818b1d6c3b280c4918b01fca41484580ea4b32321c36b0c8520ae422882b1325230e573856f158909e613c8d5e917b184c7d3405d80ba012cacc48b7a36e4b4c87948b59c060e52458ca990d32061a454d2210cda459a451cd911b3217ac6c348a1872a410438444918922467a44fc543085d227608184da8e07492c638458b8e06162a44ac07700e63c22443c69d09de13c43c68f888a2b145428c8fea91031a5c34d85e090fb0294581487789e20512438d3b30a1521be0bf883290db0c045d5486b8946136a432c6ff0e960872431c17f2615218633683a090bf0bc41cb42c187160b02429c8530b6d2166139917490a73f4411d85be9093299c4b88133161521164158986907b004c8d74839843e08b401a482b905626741c38972906f0ff4034468986fe1b74344836290670df486b482b86fe0df44c2482586364eb2411cf7701a63eda40dd17b229219bc8c144fb9aca35ac27d8d72902f3e1c83381651fb51fee30d869e83df) (ReplayFast.packedGroup 6 0x4340548b3b08ee1be435f80a9061e2a5400284c915ee23fc4bac803043e1d0e7ca8d4e899302a423b810d09a22a5435f8005099208b4a2a821f179613441878a750e8652bca55850a89930c3c47f40a988ee0434268830f152a1324115832501d20b1c4c680a8899311dc08684c909a225d4002810d08ee134418787430516386a5c2c3592a552d462f687d69687527c92780d896770c3c115831d14ee52bc214867b0bc52286018801b19d2292c018801b14de062c4504b3793aa2cc63b382be92eb0c3c35f800501b21934127828b12ea22044ea83ed06ee062c41c4af7813e0e6a578cc5116992a5637c8a94952f0c3c54b831c91ff23fc4ea4a978ece08ac72a4a958d7e073c2c74a7791fe09aa53ac30f058e0b0c10f950c94df00c400d8aa7051603623f0c6130acd1f5e3eb87e09493109c1df44778df211da343c6870d8d28be5178bb88d0f1a1c35486a52a1229245a14a2f96a233ac5179439180d2926a548b7c8beb1a942fa49b1800a292223bca6f08ee378c4d84a5d847a29261198cb2941f14e45a7490da98234ca23bc477141e29d45378a77121a149c4ca8a490bda360459d8af094932a5452e4a0f94de29dc23b8745004e24342938a97141e26545248af7024641e47164af795ba49e45e64a498bda29244b78ade94ef11dc57b8a7712192bde23b89df20052a76265847b22d632f42194a978fb217b43eb4a959af625bc57b4a7794ee17b429c8cee94ef14e467b4a6f88ee1d145378df70d8d29d65c285ed171529be4d890030a4e08d423b8a0f14de17b46ac863529de3082537cc23070629ae72283a2941f2dcc2f68b7093f3132c71b938493bf0b242f6833882430cb409049b18d7e073c486c47712791b060a7834488ef1be423b890d000a163c29386c10282371a360c90d0b1e11dc9ec8df7004e149c3609479136249e4980812320f2143426f93790b561f6471649b1978a2c444b783190faa4a6450749a198020df45d8496792fe08c4110897a921b1be454a93d9121a259a4bfc343069204f46414967a0061b1c91d868712ce2e124bdc9f319060d124bac0050bc61a0c1278e1a92cf2d24a548b58921b11dc08686bf0df2073c265923b004e2c945bd86a30f9e0e844fc86da88ef1be423b89d312ce1afc23b90030a4e073c4bc942521aa24324b3c99708ef11dc086897b12ce25d44bf8df71bae14cc5ae497f83ce0c94801944107460dec1b8837316de05ec08b81a70246003c1108e1504c62aac32694ab1b8125ee4ba897f1bae51044bd83a292ff25d4171873916f525ee1be8bd692eb2c9435486c70a6630424b3c005064a49c4701894d25060444326824f292e1e324a7c27b20b525361cc8325129a49c24a2c9451739253670a8370925f014c01a47cd8a662f0a295c327125d11de9ec86f908ee14ac53989f515c22b9c54493bf284a29f42b586131f4e230a295c7cd0a5627244b7894e8f9b4e8c29547c9866a16ac53b86908a572dc45028477042a48dc6aa833a88ef11dc55a84770a5625dc4d8896f129914ae23b852b16a20c649f983368a5711dc295812b067514ae10a87c9140111de29c87cd08ee48ec5358a75031229ba23bc52b0f9a11dc95b87cd0a561f2423bc97512f625fc23b894a8a57211c295495b9c361a0a295c1332a0a14ac4ef8b5e8f9b043437c895b09964e14242930308660fbc65e906309da013c3e685812b0d256e4ad8ab512b62d3c95b895b169e1f2618c87c9066d256e4ad810d0996534c98189370871256e3ac89a112b625ec4bf89671295268608684cb29a64c0c21c85272a0a3e8c53747bf89964e1486a8e4e815b02b471c410d821a1b5635f8c648d1732cc2dc869b047917f618e822b061e1d9cae245f58d4e1aa45b042fb8116398a086cd5324a21a2c2fa810d1ce61b542fe82fb0daa48ec2998c6085f717c459d8c86821b04342fa8e73153a1a9435f8a970d8d04362fa868b1ce61afc4d0810d0f7e2cc418c8c6b0b1a0bea598cb350bda2cda3dfce730f7e31da4d0c9a10d162cc44df869919952cc62fa8b30934326842f685f50d1631dc59a8b3b86324f0453bc4df137d26862fa8e73166e4e8c4d047439c7a0afa345c7430bea1a2a36acb370be22cea2fac53b0be9043637c810c8d1748ec73986d5166d17d62fa8e731cea1a2c91d8a769ceb17d42fd923b16f939ce73d86a91ce639d43634e7b9ce62cc273ac6bf0e05399691d8b7682c3058474b8e65082a39d273cd4211ca210448ca4e73a7b2354a738c6f90b1d354e29d923b0bf6354a731c12d0005397e065824f13b92f6e9df8bda9cbb288c2f04e5baada01240df4e59819a0c5272ad52904d52bce90681469543014402981be8bfb2a842f885fc95432a842fa8af2846b00142df82350a15382e6f786c69bc7378c2df81391c1508d627784f1044608d401a4e4f997a10ba726c0cb01ae1362435ce8110d5382ea6780050b6e1a643498e0a9c9304e42884e479b1a16da722c1db139538fe1e186129c7b51541614e3b899e131c06c4bc58a662f1271cc04908710bee35286d50d220cdc29382fa9c6f504ca184e35936a09aa719c30f28a538c6187829327a138b636e8e2b84f234c2714d465094e3892377c6ef2afd389e7e086209c4b13b4aca4e2397961a7a3e4d3f3042a1f2270fc4ed0d3d387621c804b0a25)) (q (ReplayFast.packedGroup 6 0x1592627c69507da17741df842f00da313a2eec26f0bba10d22ffc5ff24aa10ba734c3cf19fd366698187ef0909364e72b907502d23f9a6accceb0bd638aa675c90d1acd32ee1f683b91269313e22984d897b7112c1df4bb990061b0a52accff29fa360a004c29b00111cfe88a9147201a411439f91e292ff504c22c84d9085d22aea0988aa92f70fb475748bb94c2364c5f48b91277e366211bd2fb00de012c1a4422592fe089411b897a85630ac4627442188422952411cb71179a356452393b11abd10862108b80884b33ac1e48cba884336145ed8d7c88373e745dc8e908833208c0b78f58882f106c20b84250832107c734440f9176103ca1a8e8e8837105c210841b08263a32210ce6f084247da576caed1d3d1bce76486f31ddd136e2698769093e120c04d84da882f39ac7448415082e3a42744ce89083a487a758c68104e1034e0698dde8bd319042f44e9b82ae19fa644c69d09de37b41a34625870e372a08dc59b077e046c2ee8e9b064a55ec31249398d7a557a381c9390e0509d613a8c889ce7320c7394939a49619ba287c9390a1d3abe12d82809d5b1a541df4eaba1de05b47e14ea9912e434c06e8f229d4f3a9c2e285c723393a9e87485c321e90f76301824f07ba3a9622c80d89d4748b46b740098012187a750c61f0c42020438b4e9fa4e60d2274ed09b1d2205a48064e6ba3f247cc2118e6a9d37176c9944e99a2fe3f941a590f09d2f00c400f81469d2b3e141a44e939bd20c9446c4c85893e2272640c3f30f6d317662e8c7284eb3214640416182c209d25ecc5f30bf22df45298d7b277e2f62747c40f1d253a0e12a90909cf74bec0378143069119be2988d14846b08d4914916d0cde487a647cde9064a380c73a8c8e9cf31a6c1df4e758d3616742cf8e739bda0d1271ed2dd14b132360ab8b8298c733540ab8b5698b338f48c549a398c6268c9e18c58990332046464e6382ae2de213dc27b146d39566898d710ade34da729c10109b1393e1a1834500a6497a725ccf10ac233f271ece53080a465a648ce7919ed323e284869e991349fc644480f991e15bc6484227aa9e39dca718b0300a2298c11380a7019a03dc233847a833f203c0cf92789c7308349f04e3781524ab211dd54f044e08ec5314e2da1160d1a360c1d90d81054603f807b02a20b0a1c0c4e70ec1056e1c0815b06a138a6a0984309c47147c1bb4e1780660c3c41c8e169c3709ccac54e1983b625e2708c20d0246553a705c1db139d37de93586129b1b04fc09c8d8c96172d545a98b0b22722d625ddcd7d1aea50dc6c04a17942e302c6048379173528c6518943917750b4e19282d30dd64122345d3cb0d15378e6d58c5a937708f46594887910e26ea6f0cbcb051e50526e3c9c903b630826dec3f7076e142a63ec7912b752e2e34e8b8a94cf4ef453342d3a77a0b4a260c0ef09811ff635387fc83c303b40f048ef9b5631f2404c07511dd17461b4880883971ab40e5403b807617426d4c059262d017e02a805e9b3f01ec6cf4c158d6a305214ac02b0529219e075886680c7071c0314d9ba7be366a0f0c1c703c1367673b87aa9ad34f7c6ce4aa7a7be2a9a6a9d32b18cd29c65b38a712a9933de8c7919b07fe46a2677c18b0f19332e29c8bb6990f02749994c77803e3842635c3bf0d2a1792632c22b2792448c1938c611f0a028c151c2c705460b12630cb67212a0a8e18382a298a31a7419e851098633894230814f1c512f1635d8bc4981f2cdc3644bad879a0f2c5d64739857a1ce493d4a35946a2d52603ca4d1ad22ddc6b893bf17a52f165118e229783088411883411b792ee60b3900c91c7033c4714bb19bda1e341a44b8b864e37b42884b8587222f925afcde124e12cee05493a6966f4e9c507499d889652924bac0a90ced254605486c8920f200c36248ab915610ba454c0a90d8908d648388a88417093410540a9815217c411a8b7327b202a42fb823516be1a9c4ce86c6846b1aa436380a9046a25d249bd10912a108d69ec8b37126e08d259bc0a90be20b2491d4ab999fa2f046079439147128d667c8d01146a4efc5de45e79b0a17b46c740a98152179a54ac1bd280a23ea53bca231c3d29d661885ed186d179e5bb86a90152382a1ebc3d70be2179a105c28f04151d0e3a18bca93b3356c2f68d6287af27842f689d8802b00543c283d694df2e042f68b86933b14cc5af49758bee0ce247fc6a70d522d8a315c62b1af5228618c8b168e870a3c6d444c99fb605b472544778946198a054c00508ee2a5426480a9021b05044ce40a98df2043423b80a909920c3c18e8a9709964e143418f1926e9132623b830f0d7e02a459b821f000a2a5437c822d0e8a1d0a1c5c6bd241902a608680a9152a1be44018f950f7d02a623b830f152a02a434184c914ea2284115831d14ee201c4c6838a914311dc18784c9152a1be435f800511fe08b44ba44c988ee0c3c05486830c96043437c8a9509922bdc5378005043e22846588bcb14460fb41df8ab908c529be54a847709921be44018af7061e001415f828f0e851326086847701520c3c54a8005099208ac18e832501d24f54163828f006a0e2c1f68432899311dc18780a90d06192c313810d0df22a5435f8005170a08b410f8bcb06b2200c264832d1c3209bc0368a6f06f61b1c36d8df68993051453140a988ee) (q (ReplayFast.packedGroup 6 0x51c360823304ae00c408a82350df614bc94a891f165908d606689751d0208d493183f51cd6145c47242358a5e08d445d44b58a5e0e548be8b190969143e0f383dc883f054c2a04207872a079c6e384210fb23b4483f4153815e079c0a9841f1c06253499580cb1cf6077c192894d24e2032c73d830b0442081c3aa826e883f2154287814302a6215420f89ff0442353a4ffc3c11d61107e0a1813b02a6215437d8395015e25d40f389ff04420cfc5e58dd102be1f440ef917b046e098434191812696107c204872b239527fe42a8c6d0685267e07e823690ab21540a9481b975e32ac3988bfe82a702bc0a9832524e2380c4a68221027637b406b821721aa206c65786cb0df9206e2c08fa6840f267c647415382a608841188bcb0a16081c11b86c102a608841188e73015e03f412b8bcb0466298c74080cd041a0cfc40d899f0a2e0fe473588e5872a220464f8300903700c41ca8caf1cba38942c0881b1103460475b917e90372394180420782a6081c11082311a9d081e0a98221046239cca7181530466088411882071036267c3658880933f1ae42a3481b82a60cfc11982210462081c39f8bcb041a0e540f3881b073e23963ec87d718b24512440c1e70026364a40dce750d3d081e0708e7282a70d0c0578153046e16fc34e8697040e3a04a0681d9072a03ec07e869d0a2e39ac440881b1caa45fa440c1e710563b3c72a88e482a70d0c19393d5176216fc1a4932b02a61cfe1ca81e706020e7a0a9c349068609c434e932b0d360fc4648815307f217a606b8e5887e3134c6428bdb1139054e0f38c91076a0fc4712858102370e5444c839f1b2639542fc87d8815f079c057822b2792066408d815287bb4cac0ef4199846e503407d82c6823702bc89183272792050c739822b1b4e046cae1827082370c9c183830d07ba0942057c5e90df606642f4811b046202bc49c8345028e044472782330e1214bc2a081470062079c4ff8dd08bd3046c11880af12720d140cc81470222393c2a085e90e12498c1188147022200c40f3899f11020f040ef45e98332046c11880af12720d147278147022218140f3873f0bd124e61928c83089235ea057c9390df624e40cc811b046608c411084d319ee498c087803f015e320c01a83f7068a04443848881807e0e5444088f1860245f2440d26304661edc11b851711e223d436894cb1d6d02be057888099ef06642a04c598fae17bc3ec499f87ea502484b80d71c4d24e608d8231015e08cc110819903ce15242978939021e22046418035068a044462c8f2520e240d40d0899e98b314bc2a481e70e1227fe1ca8b8f07ee27fc1e08c58971f45d4ac28641224d22060f38031028e22024ffc41704c2095ca409295123e23d459385ef165124e608d8233171e079c08d8233033208c405784d3021e22d40a38111067e152430284170e7f08cc110823704c2095c0658a4b0e7e1c2414d48b58a5e1524440c8b5068a1a5c34e8e031b7608dc130825701964a5448f957b223e27fa087c10f02bd066608d8231046608845e58e730b42066437d8881046e098407e8a4b0d06190449c8cf69ab3247c94a8b1a99ef1a0c32085a10e1e37441da8c9f230245dc204917a993f1f5c3ec85ef19ed2db686a82169103066437d811b044208c4739803103ce057c2f4470fa7ca18720ccc11b044208c47398bcb03320c9401885a10e1e117453d8581095e1872387c031042d0666018815f0b4208cc110860503ce0e5443481990e1e08dc130825701960a6c39f88810d7217943b482ea91031684004473f8e06151c94a891f0e7e2cb459585f7164d1c3e38794e290d300c4759470f8062057c2d081e7067e3afc34f85e90c131ae42be88991d6e364a2f4c54703bd085e0ca87088237046c1a48f850096079c0a9d32b0a82077a08dce8506860d2493883271bda3afc0a1869b0d2e1a7408d82eb08b2114c92a85e9136a054c06586471cf6187c3bb826682a709446d3411b86860d240899271064e37b475f819902861a7444080cb019a0a6c0af8d7b24e20a6c0a180af0fce134c1ca81e71bda3afc2bf83a90236094433283f91ab221a462e881b10561f540a98b6d0e0e2c920a9c1e70fae1f6418087d50cfe054ca20862f0e1d054e10b8609069636a43c18153193d317672a8e9916ed046e05784d324e20e540f38da702361da46ac825b1d9242fc62e8e551d9e4324866840921893b26269839503ce3b2476791811da2371c2fc85ad18ba4702768d0610ce241ea767c7d906021f542fc80be9d930e5472a917f11ca20aa6acc89919223172440ce7b06860d2493883271bda3afc0f3932b0afa226472a83dd1ab2364a1eec60307ba2202761d3952942362a684cd090a053afe22e8e248ee31dc45304eb99aca52846ae4d7b8d363a346414cf1a72a16d4a389145079e33c22f3c5e70be217dc6bd4eb79ab2395275ac6030bc52e4e5c98e551d313ace22e95be8ee3333467f877113d53abe68f86dc9d3f3344681877113dd36566cb8cd11a0640646c3498b917e10bca0983eb131611fa667cd951b0a340480c8cce9d1f1684750926f0cc93a3622986229cdf39bc6b7482f96ee20bc6898157201d3a2666e8d311c56450a486c90d19ce32dc5678d66921b15846998cdf121a450a315c6290c5539be6728cb51aba2b3c6b24e6ba622) (ReplayFast.packedGroup 6 0x80610091ed080247dc20391f090f331d463c88ef166a50dc5f94201840223d20d5c5a10a06141c9b384df077e11740d548698c8219344a64201840247cc20491ee8803104c200920690ab314c62b8de317de50dc597481182060c523a5c3b507d61d3a378c3b50645179e62582be8b570fb43a744e58a7e14bc2be848723c1138e27185e719d90fc697786f0843725d4a2180730fa20e54198834321860c5c2d58041055607c41f888111412086c357874b0d22139437f482f9c9633e2390c9750b161f4439092b31b2e340c08d812919a1206e4f08be11a8a218c5c348178b3a32f44ce480f820210e23a3c2710e8e09b211cc23906011e262be85ad1d6e4702390c9750b16364461c94ef17111bc63788cfa8dbf121c2be91331d5e510a1facbdd170635fc18f83f48d831ddc2f145e787920f3465f44e387960f3464c44c9a77e35fa1facbdd26b2295a1f8c3f5146d0e7e9168c7085c34fbc3eb4235a71221a45d8420782d60e8a0ecc9750cba08d208dc5e711450456264917c815f0764118822b02360e7c05783251bb902be1cf80af05c20764119822b041a079c08d8395022a0d1419486fb02be081c40b41158df608cc1188147252604540148ddb1d2e0cfc1158221041a138c46c86a10aca15ac3908395040e460432e86dd03ce51046b390770b864202103c20707e22f1c2968a3489c7197499583950afa220442a83f11d6e20ba1cfc1d90462046c360839e874b46bc75b91ac857b16c475b82bc873f02bc17081d9046208cc115820d02360e541d283450d3a1a5c34d8bd10df6061c2938c83040e0bac22e839e874b02bc17081d902361bec1188147022a376c9958395046608ac110820d03ce0e945e881df0d26095c00480d71cd6160462e888107e31f64a5087d6874b0e541068527040e39ac1cfc57d11010af636e86ad0d5e1aac5b0420790561f643eb85870b6217ac1f840af85c202bc0ec82310456079c08d86b924c61bec3c482bd067e376c9418206857b0d14194815f1b76095c2158280840f08ac1ca82330a4e08c410681e70246051c74b932b1bb62bcc08a85851cd60af41cf930304c2095c216842b1b32081c8bd85e308ca189c2d99339144e138ca208ccf074a3002271c6db0dbe4f9c40742bd90560af4271838707062e7a3c4c59b1c862bcc1a283291906057c1f68dbb04ae0a02170c1d90462046c36082e08cfb277c36242e183b208ac1ca823303ce046c170810f03be073c1308257252a247c58f89730f122c821cdc1db1851076608d80af06920d0c9388e95062e1a5c34d93af009e01ac0ec839b0dfa2f449958527058a09cc1ca81e71b260e7c3ec882b0cfa206c15ec27d0f120af240dd58b07061abc4a28b9a8cfb20ac5bd84e3892a1e245a743f1978e1e245de8c0b0f762d52170c11b0a850766035804f1d2e079c99581df00d609c413682e124e21a740f385270a861bec18a81d9019a040c28b87cb1cd6117c1ca839f113236cc41583f10f1253242718c9c823719f41188221023626b433e88790236088411886fb1a9e00141ca881a91c71f645a887d090ab0e548c087d9228a1f5a08dc0af10f219f4118822b044214f408d8de9064a380c5e5813b10aa10b4130868311c6253455582f106e1238e38b86411269215608d8e030cfa08c41108de9179637b4192932b015e14f42938879045632ec219868104de1d546478e75049e1a841df894d08ba31540f388990d8e121a08dc93b0cfa0e54057853d10f208cc110833f0a12046c036842d0856098412b86830c4e215409d8ded11ca56fc75f843b12ea238a472c3950afa23944ba87d1090e45fa08dc0af2656142433e833f027614f443c8221023637b40578231045632ec219868104de1ddc4ff867b1d4127fe1ca81e712ea1f441cf48798cfa08c41108879135a19f443c823104420e544ff869517962f4442a49ff90f2142a4d6cde91a9d23966f685a11d6a24d233ec3430cfa31b242ac0051037460433b87d082370e5408d467d86860c9c34d9271069202bc29e93af0cfa1bf4187831d275609a4a958ded295e114c9c2467d815e19f42168eb104e2040c40d467da4e20d24057853d072a0d0c193869b0d3a050c9ea8855260610ac43c84850cfa1ddc12d86830c4e0bbc12891750c9625d43e89181000a37b41df843b08c6238e6ae92c11b2e2f9c6e48b8c8cfb0d0c1939271050209a4a6f867d1d420e544ba87d123023a9c6b24879815e14f437e4855869202bc1a1832710aa031c0658ded086609b41f6825090ab02bc938839506860c9c9ea881b086609b4138830b04a20fb408d8bb0903709b413882e106291cfe1ff91c28d87102420191bc8d830c94701850f9bb61c2225acb9102ae34aa20fc5270d850fd667d9359177d0fc615e8bb524f508e63ec87d718b2161c2d78783079a2eb459f837d17f508d62c5918282a7206c4d640af815e031c6f488e3046e046e9b481e7073e4e1c43c40af815e25d40a991230d2e0c9408d82350da212d211ac5410237054c9e49123064e37b411581992a9608d49e4823922460c94194815f02361cfa11ad12304561a740cc954b0d360fc4138411b83ce32441da8e250afa046a0a9c0af02a608d41928b5e846b054c057841f046a0d1434b86d112ea12d211ac39512ea079c2878237009651a41e080fb1f0a)))) (q (q (ReplayFast.packedGroup 6 0x5584a6c828107ea01b405f802d04564f24091863305b60a8c0d98e6a8b5747142d690ce89ab47ac8e790cd10b6440216dca6d11010aae2f58b14817f22ac217845709b100b605983bd0236536414083f52ac2002401982a10062057c03680af127e00b41ca8527085a16ac22b80bf04ae098417980d8817f0e5408d95610066002415080af127e10ec05983bd29b20a04293803107ea057c21685ab0d9632bc18b84d508ae01241fe834902460b6c05f91c523723cb48de91c32256430c33585c30556296216dc421145e355c9e989c51a3102fe0248033054200c40af839505b6160405f85ad216d0b6e1d4825b230216b4867909f218a1c1c16d44d58fb21ce43eb8b0704f90fd6219849d268e393432f428181660ef408d94d92ac202bc49f8009050106660cc87468503134c21d83950502198c3ec87390fae31641e691f107b609f2140c301072a09d442a8879258247141e78c48823702bc49f83bd087600244ba80b3072a1f4414093af0932162c1fa91c523d608ac3e1811b219e2bec2d68d7e893324fc1de85e311be177c1a1854304ae094c2ee43f592ea06ae3e8872107e9002605985a10c3a168405984d529b206ac004806d12fe02bc05985a109aa53640d5800908ba15f41fe8985127e007c0188395033a149c0af842d0b5608ac9e481231d421d9c13482b90c66126475b91dd23d2432c87f866b0f121eb2319c739271e09f22d5c57d072a06740248aa30246125424c8eb7239a47748e091e91e66170c3358471198512662be91eb239e477c8e18f3523ce3fd402d849900e6038c25b8ceb1caa074438e86330f69002601984330e8e08ac00441ab815e24fc01f84d30166168426a94d9015e24fc22e85ab035608ac0cc41ab89a626140188395009208e433181ab02462a8a331c6630d8646e420a91c88cc7473c39f91de8b57261449f801f006200cc0b08747045606ac9578666835706ac42a44d588b202bc14084d50d5a10ba21bc0fd09b100262d080331c9a0022140c93f01c314fc14040b3815e02cc06280e1276e259c478899f0cba0fb4435847a81c302bc4a680af0166031401983b924da03842d586fb0066443c18e8975076e0e543e884370dbd16ae387822b061e09a2070c0b3015e12b407085ab0cba198c1f682e51cbd16ae1dc80c5095a16ac25683f90e9724fc272c54124c5038605780b3127e0edc062839501c225d432e87d107da10dc27240e1930a02cc019926d0772007c05780c5095a038411585ab1b4d038605983b901c210061f6874a81c302bc059893f006649b41db801f095a37442a4852f1b4e100402480e115da20f445a833f0e55031604083b512cd02ce05980c5133a267e33d847a89932f746c38b830992295a280c50727ba14024cec0af0166031437e88f10cba1ae432e8e7708f6259c251859d294923c673b954d113f259c2d0881788923a32062c0b3018a1bec05780b30102259c2298975127e1f4406288170996227a40bc3950a9214bc6e891bf23960ffc201867b23bd0316057808112ce114c228865d0dfa1ae440b40b381661bec0624437955a158a062c0b3018a02bc21b88f08cc32f5c615837d16f510de4ce8343068a08841188137086e033c34a91230cc2179432e874f01ae0022330c77705de095c3118477086510de21b93b71445033e1a1823104420efc34f896724de1ae406793c50cc1267634e869b077e25369db896691e302cc06280af276e259c0198031003e23c493186d1086e3ab24a2c0cb019a1992478c93f0a8110de32e87170c2e033c747428189a623c2059c0b3224608ac19386fd061e0c74a869550816710dc02480af09aa25140628281132a10bc059894d0442095c0e79251132a26744b38005235d26761ca897312f625d43e891cb237e478c87e85c70f8525ee2d0870e92e71674635494d932a0d0c134869d0d2e1a6c3bb82eb077e073c4ba89671df2204a21bc0af09aa2514140867b086d0a064ca852f0502103c4cf8200928b13544a2893b927610ba4a2c0af09aa265429784d304020a0249dc4a30d591dce847928b037d19fe3b986651cb2197a26ac0af127e150a062c0c5045602bc040896700660a1425482c5057e026418380d8818b02bc0408967127e12a49fa8395018a0d0c1198caf02c624ec33f86fb24c6199492b80cb1c9a0bbc0f5842f007e13546ac467f8d42083431386bd11e219fc0598641189e134a49dc6cb0a8523d655c8b58892b1ce44e2827d892a09f2478c42f0402374233fc9751b2a1f4436d40c58952031433f842f0cf61ab626c806d086919fe05780c5127e12a401f828109ab080426a80fd081d0a061ca88f0818b03142548580818b02bc0408967127e007c25480c5211e02cc2a08543085a1bec13884d9067e04040df40c58a4e02bc0408967127e00c425493f50c4e15042a186fb0fe210cc0368049018a197422e817d83d642a2062c0af0102259c21980491466058c34b893f050252944bd825708ba0d2409180bf018a19fc0be8157138a2d620becca71a16335c0be8d1c8cff19fc35689c50e721b6a33fc4952a0e2d7224ac495070e2c345ce40c5872a19fc3ea8a4d1faa19c47f740bf872a02fc3ea8ff523be473c8e191e7018a3cd2477cd01157633f2462d2bf118a0dc2472c2971d19228e61494ef16f1100620b957904dd) (q (ReplayFast.packedGroup 6 0x498c37e40cf801202bc1929123004e37a44b3802d0b4249c41198db10a86033c08d80bf0b02299ca2b80bf0b02292c26c90bb06f6076421d81ab043646cc6b881fb22e619c4912421b9caa243474441d98b4218720d5c1ab195e1a8436e41ab9caa1584675411b801249c419280af1bd2259c89180270b4200b46d88543019e1504701932b046625041b981af023610ac3049212823725042be83251b62150489180271bd2259ca2b811b00da10b45a184590961046e89183f4819f046ca6c40bf81ae0e62016c0bf0df600b405f80af001237a44b383252246009c2d08e03265604dc0919271046608841068db103561d544a280b312820dcc1b88b4303661fc41f584a327ae15f405986271276033c29384df04362e4c0ec8e9916f5086e2be821b1d32140c5788b4a843739540eccceb294238aa0d5c02d017e189c05780091bd2259c1929123004e1684701932b024649c411882211b62194435c83ed24c63a4c34f8caf0bca149c26f8257086612cc0ec8483036a06aa0ecc4b309b204040d5c5030afa226472a88f319b2235451c40bf805a002405783252246009c6f486fd10d2191c05f8302822b303468194ef16ad02fe03683130cbd00b60578009064a448c6d8802d0df613944a282370cfd02ce1788398805b002405783252246009c6f486fd0c8a21a40168a4b1b4100b6004927104420c943aa80af1b6214bc2a48e03265608cc6f48373123e2d0c0d78313252a35649548b1f165a14d45934009815e253405980af001202fc016811504560c3c18e94af04d1045600492510df602bc0598009017e00b44ba893f09920e540ec80330542045455883fd0752007c10d84cb153a1a0c23d826104b60ed426a85ab21ee09ec0d5421b872a132405582b1035608e413d8587057a0f3c2d7912b0b663cb4106821a857b2ffc5a38a2928723322158d1c5226e33149599442822b24fc01883ed11be178c1a1825702be150c08a41d9815e02cc00480bf005a25d437d87d0805b2ac400f80310066515c2d0861d1d421174016912304560c3c14688df04a209a205fc009016602bc05f81d922460c7440385fc83b302bc00480b3017e00cc1508975072a24fc92886fb1ba21f44264852f0a7e46fc0ec9130817f168405f861d22461bc42fe427b94b6362c6c893bf171108e667d8cf50c6a340a0ecc3cd03b106ae9838bec82fb4fa46c540bf803e00c4019945712f63a8422e829b019600b6055817c801302cc0049457015e00cc07094cf005a08e416d827b017e06ac21040bf81660024a2b80af00660384a678395089208e401682db04f625d42c58031017e03141db83eb0562083415e83bb17a21a5c241847b068a06d4214815f03bd0af630391451ac102fea6780bf0afa0c8c8e691e72382170c2d685a9057a359a191ce5519d618a42b08d6c84f7533c1ca91eb04f6114427980bf0ac60fac2c0427b9d6e15f48f440bf88a213cc2b480bf04f6158a16dc395299e00cca2b80e105b610840d5918285b724fc019945701c211241ca82db04ea06641e691c3225617bc2fc8e3d1b110b6e1ca9182847302bc49f94cf005a1f5c3ec87390b0e09f4358852d09c2271411c86908503161c2e6427b8ebe11f41a241d999f609ec5df41ab8c5630bc5dd8b7e833323bca6894d681c308ac630402d816602bc2ce802d07da0b6ca6c8498805b02cc004935b015e515c4ba8395005a37443e880e1018a553449f852f0a7e22ec26485f923c503862f183230686094c337854722b647948f1866d1add00b62ce94d9018a136c23d4009806602cc1ca80af001203141dc93af01c2066430e8281005a08ac15881d8805b00cc00483b9275e02bc05980c50c3a0e541508663072a00241dc93af006603840cc80af016603141f5861d050224fc4ba83b706ce06ac158820d07762f44350802d077e0f3c60385eb1982447466343bf905e285c51a88f511662c2a1ddc42b084e16042b18eb723ae47748f48e61238219ac12242b185620d0a1b3c975127e03141ca91c323b247ac2c5836717a21a5c1a1820d19e10d9e21584270e8e477c106846b28e10a06057893f0e7209f4296828085631a5c3a3842b17a10a063eb827d0d6224fc39c84e10fb212548a6823982463d420ccc0e100120ee49d780af127e031401980b3050208e4158822b03310ac61ca82a106ce09d48e282b110f10d9e1b383bb084217cc5ec8d74877717e42f78d6286cf470c8f58607084a0d9ca6b88ee850300241dc80af018a02cc30e40e180120ee4057893f018a02cc1ca83ed09a618744ba811b1ba214bc29f80e082370fb43a540e18fa23a8c8ed402d8b664bbc2c38d60801302bc49f802d001202cc05f834304660b6c08d80e105022f42070c0af005a02fc1a180e1224602cc16d83f504ae002449f8233068a048c106803305420e54293849507760efc2c285dd0cc7208c21045dd8b620e542d991830bba18ce2e285c321f117762ee83cf138a32822eecb53105e28c460443f5886639341dec8110cbd0eee26f850319be28bca508a3485b7167475685de81c300b400480b3015e24fc05f83430466038408d85410da20a0634a8693077d03862ce94d901c1046e4ba858b0fa200cc1ca80bf238a448c3e182a1117644dc2b09442817f1a7473c402d815e002401980b3072a0ef41dd893f0236) (ReplayFast.packedGroup 6 0x8246f4830b001e1914118803108b202ac7508b43232606f2185c2091bd204dc09e86071d42116414b80d884bf0a5400483570412085c08f825f0c4e045418583210a0e048c007820d0a010c2e6bc8d87076e4aca10bc30b042d033e01886bd0a86033c21a430b864a0b6c32389fb0c32267a12fc20905b6002410b830b068208c412f86450d0616843b9849d0c390c2e08f8009064a37a41ab800f071a04dc30387170646187210bcde928ae181c0078cef1a21082608f82090616261410b430b864a157c06b83a5095212bc26d802f099214aa10bc209064a0b6c32389fb0c2e0c2c10b43118a76317a185c32513f60a6408f8de900120d5c185800f0462161214ac11f1279085e00483570412189c14a811f06210826928811f064a00241ab820912ea35cc33785a922c62e343ed93ce8413082408f80091bd20b6c1ab8217041a0d04110823104be1a0c2658a6306220fac2828cb5079e14047d2956a86231d1433e86c6842f0824192800f0616085c035850e8617047c1dd85dc842f003c091800905b608241ab811f064a14ac3aa826b078e085c29394d3127a0fac2828cb5079e10646b942178412047c0078e9726310826004835705b60ea4192859f1bd208241a082210462298c0f38366841300241ab831105b60ea408f83251bd20ee429583c104d60c2c4fd8209005e085c35e8e1e87831d9c2f043b98eaa0e9471a431180120b6c18883a984c652641e0800e862300241928de906ae0c441a082210462298c0f3859f06cf14bc2a48dc0862300241ab811f064a37a4007831127aa050c7508717053218746f683238d7a32ba188c00f00120d5c08f8e970a5e15241fb840f127a268a14ec7171c3d04861cd899a823f0024192859f05b60d5c1918975023e0484115830f1baa263400782c703660dcc2a181cf0afa121c1bd900b1d5e0d9a090c11f0646009a08fc2db064625d400483570622047c115830f001e0b1c0908627052b228c6b9412195621a0c26584d6823f0c4416d935b06460c9400483570932047c326864b13f63854139829d001e1354019812108c225d46ae82951f4e145c462429592ea121c6b98d1f075104863df8d991c11047e18882db064a0c8c24c85e307da25d4004859f1bd20d5c14a834104be4a0c3c686830242047c265851107ea347c2c7429586460c4416d83250932178c1f783ed156237a400784d527aa37b40a18a2305290ea64ba8d730dba0ea41dc8ca91591135600783251bd214ac9c68ddb136a1352188c2db064a37a42aa850d04560c3c163800f281a013c13585d90622174c3a18af28a1b0c94191849905b6155432689fb053a00cc7c880091c2a4244350942b04e6189c4ba859f06ae1c0c2a3850d0d5a25d44d983a90db51ab64ba8d5c8aab0b6c6f486ad04560c3c18e800f058e1a0c1458e3b0aa91ab66f4800906ae1ab42a38bc100120d5c2a3832527aa2db2356c00903ce0d5c19283230932178c2cf852f0a921ab41a082631b811ab6192800f0a563a5c1d283f28b1f121c61486dd07062de2191c00905b619048ba829706462ac46f4895b04b215ce6fa85e28647163c004835705b61904ac293cd04b245d414c82550d5a15242978683093a003c182958904ba0c942cf83231baa181c62a9457076a121c9458c290ae64262191c5490a5e079c1918a4e8b1f00241ab82db0c8256149e6917505320954356852f0b1d1ab66f48c89107519de14786768cff1634306467784560c944fd8307057d19be61e91631871199e61e80d5143d198e61c8b892b462f8a303c3251bd200241a0813d026e27cc38b86068c8b003c1928de90f1a062c3844609864a08ac1499453060e27ea1ddd06309da05741928de900120d5c09d83ba8c0f1cec14c85e1849627ea212c4250d8d1776192813b042d16ae61c85a993c6375c5c4459f822e1c222c2cbcb12690b0613282c08417167c105453599da346c9e189da8a1b079ca2083671f6514166e38b831b0e4f3c61944e599f628dc5df8b572872303226dce1513f513660ed895689ab01ac13544c99f4e085a258c4b102ea05ac6e944b19bf605b47d64499849e25a224ac99105c62e9a224c7d10892163a23ec59b0c3e1ddc2f0446b820608e2224c7d10a6609f2212cdef067210862fb867687d70fac68144198a0e0faa1fac9ef14ca310c0ed8e9e87d726dc5ab8dd718190efe1e78c6287771c5c49a425181ae09421dccb4717fe0e0c66843b798662e0c1c18d86875330f41c18b8c874b035c05f884a86cf34bc0ab8b9486471bcc88982ad1b590c4e28686950a09034e20c80d31b890bc66e383a318650b6e00483570df90af675184e323e50ac69cb913484f730846f38d5a8473538418a4237846e0e1c1c18b98846f2c241bf8b1c84372d1c3dd8ca483f71d7c23d41d9aa36120a08dc2bd175d033e909926f045102be8d7907502d63f9a01fcb2d143e3a6c60b402d865224e49579520801302bc0048de9064a36c49388e0312ce448c013932b0b4200b4a2b803f0c3a116465780cf0df61af2067c3b529b2521c2f1854309324a2c12b81de807f02bc0048de912ce0c948918027005a515c93882330442380c6d880cf02361d5401f8a4b217627744bf81d8807f06ac2be94570b424cac1b981af03be0e9401f806d12fe18720d5c18f09e611742b4411b819e))) (q (ReplayFast.packedGroup 6 0x35ac0948ce489b330fc6198667187113566668a551a55045608a8c3287d70fac5f444c989320a540d644999322568c4c1449593362e9c60f8121254d11665ea95a316f110865ea837d16f10ee65ea8b790f76345204ac3b9143d00fe0bd81cf0a8637040d881eb01960a6c77c8095007d10665148a5b146e2b3c52b43f5a5b213641d1423d985208f452743ed97d230fc1f5cb910f7634aa1eec29b16d6035c32b83dc805b4e7c01643c1852a0f021eec57b0de908964f58be9044a30fa1e3cc3318722ffc5678c0c87830e8c8848a1106fa28221ddc7ed1112229c39888f68773266c5ff812127e10b9e50f8a1112ae1cc4522423d852a4422112c7311aa105de00f801d0cae195414d845f0c4503160f381cf11a1025650888331411018635f81770456019c4ba8799047a193c35d859b119201841a193c9012a515c5c5822500ba079c2a183dc812b05dc115806112ea019c11e87570d761e64acb8e7d10da0314a95830d269d01860bb897500ce08f432788c90b361aec3cc822b00c2515cacb8259058e028c173920d006901860bb897500ce08f43ab86bb0f3208acacb8e7d10da2c3c1da806104b20b1a030c64f1192166c35d8061067a013c46c40618c9e56a4173809500c10ede1838291076e27cc229954c876f2a540df43a988b2195430e423d80ce1be411e438bab66013c1f0423d871608f21d2c6e11d4a1872053cb03009e0324053847b019a34fa0bbc177071708cc742897486c3186434143238e2e205c01a4321806a1174386431f9d7e37b214ed38905390c762c385ce862318bc2c8430b9c5211ea170d3b7113d0b6e5c085f116f902b641980ad24690b2653a85f70be230b20bbc18d02ed0ac62fa86c482ef25d403382b112ea1afc0bb42b1847a09ee35d864f08f905de03386f902ed063637c806682ef05dc13d818c8543168435d864f2426177a0c6cdb1039e380c938820d1cca073c342818c84f705dc44380670542003c06782630462083419281771bd209ec91e86871a22319c0c5878d0e2e3a34a2b8543232619546e09249168509ee13d90af05921a1213dc33904f60dec1b98371022e0a5c2a18dc10836501447d880f0025005e46d818f002e1a7a150c1770542050491e8e64854305dc210818d82823dfa0bbc06702ee06349388231064a0dec1b98e0302220dc414c8de90542376a111cde9028637646f64177864a06341bd8373022e079c1b8829900ce088c1588177001e098c06789d901a505de192837b06e605ec0918e0b1bde069c0bb898102ae2702158c325031a0dec1b98371053209cc2108223022e079c0338dc70562003c1068263019e48bc52985f101a50ac6091817b034e24da111cc27022e30840f380670bee088c007826301a5088e6108223064a37a4088814305432f1411ec5f50849088e601947a831b0634111823d1c160e8a11ec5f707464e9c70c42239b8e0e8a0c6cb250d5209ec9da8c26819f0954acb4067819e52d403340cf80120d5c067806704663a144ba87d10b721a6c11183950542063411989bb047a26c403d82b110250636004835700ce088c06782331d0a0a844ba87d1072a06341d1829583b627420c6c1e7143e30f45d38121129d019e0c6800906ae033c03389750fa235ac5ea8b790fc6293c11595a2831b00241ab80cf00ce25d416d8c3d165a310c5d3818d143e386c18e418d8fa22cb43f18ba680cf0b6c033831d04e600241ab80cf052a0b6c033831d04e6033c0c682e117ae48d45bd42e185b6019c18e8273031a400c1708533246a2d72170c0cf0f990636615818d1821019e0048357019e1124033425f8f9e1982033c00906ae019c06782db05c235cc5ea8b79185235746b28a4f0b0e1abc36d95571292097a170d17504e60a565ea8b79246a30a210bca110f7628fa08acb8317ba1eec68d406780ce00241ab81150a4e26540e74115822a24f208fc62d1835045606782db22ea56143bb8e01114902b6139817b0e31019e302800906ae033c1ca82db0cd2045405687d10a0a12545bc831f06c209cc8ba82170b0e1acc1a7811f07460e84a2080eb00ce1b6c12fc5c50b61047e0f38c4302421b6c2e2907e815b047c12f8745015a238c36240ad8e8a0e5449e8527015a0a5436285ed14d6308a14ac1e71b8e3ba452389c9011632b212fd5850c8245d43bb85e324aa229435086c70a4e43540e7411f9ba22e3c08f8cb50a0a1e0c10b411f8e8a37444b283110d8d045608a82db13f2047a104c39b13a1047e00483570e06033c00483571ba2047c6ae8115072a1f442a38208842f16ac6c8420983ce41f48f181210bde391208fc00906ae374408f958d0bf6033c08a800906ae0e54170854723c5047e1888ebc822b0b6c06795850c82390c5c7844f09962ac444780d8819f033ca5a80cf05b608ac18782c7001e0c9408a81b30e11045606782db023e2a5c06786770456003c6f481151bda047c19282db00120d5c10483232709082606782db023e17f208ac0cf0456003c16d830f058e013c33b8609023e00241ab8e97028e16941c540cf864a37a41048a5d0412009c104888700120d5c0e78209042e0c8400f803300120d5c6ea811f064a0a5412f8d5d0616189c08a83a50246003c13180ce874b4d9c28383cf19550c2e16d83210b422ac4185861c8643082430386448617) (q (ReplayFast.packedGroup 6 0x2546f48543039e045474b8127025a1d7414b88bf09b904b60308543039e0454091812d06f605de28f9474825b34240968cfe824f004c1fb8126822b079c701800f04c6058c6e04095801200b419280e1012a0a4c5d18e2281c337a400794e30a2213c43c64095864a050c11180e705321154711403f9ade3914a5e87da805b019c0bb802d001211a403083310df200fc04a82a5045603843cc80a5212a0074632826504b2150c1f681cf1966141488a90d91d223d2499d804101ba1c94048409580c200fc37c81770346048c27283ed039e045404a41a380c21be401f81a3077213620d1c2331c5900fe0168009007e4edc1158c87014a42541db8b66807f002401693b70df205dc03082e10a860fb40e78d53130a14140d18123027a04dc38b803f1a12115491586e70ace06cc9ed403f807e30320d1c1a3068e098c20d41a38d3a1a5c34d832912720bac0508455154505de443802d80ce1be4016405f995e120a016c02d00be4f24891832704564cac0f381771d2a150c02581de82ef01840048799024608ac6f687f702ed04b66848c0d136e28dc17e81a2824f079c6d585470e06086c11e920a822b27146918bc906f2349a04ac217143d00b637c809503ce08ac0309251022a073c0168127024604b208ac06107da0454004822b18a20d1c091817709da565421d8455024e30e42808c248437151c381909a82ef1254093c12709920bd4a91412d839e150c01f82950f3a1432016cc17181a00b44e240958df2017e03083ed078230a2016c99b025a3032004c02d00121bdc04a805f005a49c403082331b620634737405f805a002437b8095005a017c11592eb0df20184a5a8e6e8237031c037405f8dee017c119820d00c205dc04a802d022a24fc0e7811a80bf0184016809525d60d2409181cf00be00b4a0f4177805a05dc004417d9a1233920bbc6f9130a05dc03086f71cdd05de04a802d127d043e0d3910913d502560bb86f700c200b404a8325224649c41198e03024626a408784db011505de016800882a7138c54c4095805a025400441479cd2333208dc3f102360f3c27241299b5614bc29f84d30579025637b86f9012a01849288129045605f2094c3eb09b1017e08a805f1851025604a802d02520cfc193832902a6051a094c02d2792054c0bb86f7025105de016834882a7025419483270d3a00b411a86f7012a054c19f817700c205f622c8c2882ef05dc0a9c061005a1be44c28349041a3ae41f640958dee02544c286f9005a448c03083c70a7605f472781e7039e150c14a841903be0bf41309064828f051c0258746812b0894016912300c2054c091813b02860a7435b8095042e14342a4821a847b345409083db1c89089637b8153005a448c0bbc061024605dc173417d805a0d0a0bbc5550129054e0168344825326a4030818d07d60bea093c49907360e9a069c66b0c15017e10d951f007f2d5c66a87bb177d00b61ab805f005a05040308067007e1be4737403f80be4edc016833d068226ea016c05f00ce0d5c030802d04561a2c00783470652057c44381cf0a861be41f68505201a3e7420d956d02ca426a016c05f005a14dc02f8c6700ce0d5c030803f041a08cc131888701a500fe02f8c6706ae01841a38327110e344472d8543039e37047df803e805b017c033835700c200b4119826302c61be44438333039e150c6e0880f03d5034e37c8543039e0454069841b1972141473440d3822a141c2da402d80ce1be4030835700be003c1a3869b110e16e40e7802d09aa1414094402d868e0c9c34b800f00ce0f741a3869b001e187c0bb802c80bf019c1ab8061047a08ac54b80d32656017c0f3815302fa49440938225039e150c1e38295210e413c84d85ad0a69089619e80e903ce09dc54b822b00ce179c3b3828f05ae37b426b82c704ca0894a7a8457281d08967d385791b6d05f6030823d152e0d5c9288e6f00c20d5c033823d152e034c995815324a2049c02f833d045603a461880330bce0a8c3b382d709ad054e069805f03ce09dc19e823d152e08ac1ab80611d0a39bc1c580e9063e0a442f3405f81a60cf4091823d152e08ac033835700c20a34928805f09b630a2093c0130a8e1c0c28784b52019017e9958123044a37c408a85050a1e0ff40be8ec3024e0b0461d804703ce054c614928d0a1a0f1414a81a71f6e417c703810b03e2017a093c76705ae135c0f38c290a1a0a5417183a71f6e3bc40939058851b034c9958123047a2a5c115806706ae0184742838b044a0eec0f385050a1e0a3433183c7077e1432146c33d0456019c074813b0bce1c5c1488767051a2f2c6f6869f05ae0e92287cdab09a6151c381922d243d0efe0a9850f03b617aca6e83bf1f6d0cce2a2833281a708f454b8357047a08ac0078061068e0ca40af869b2966079c6b7850501a60994a944333802636ac29784e323f108f603386f90479022e0f38a1f13362cb45ff8c170242022c1994217842e28222aac1530a1a152614a93f08437086c5d743c7878e30fa29dc9eb03b61dc217dca1f13362ffc17d8c0c87d70f041f5452b991a346a287c9db186635043988bdc8a1b260c4e187bb1321141e1f68505822a17ac5f18c391a461eec5c4423d86ae018411e8d6e8a0318a496044db852a0e8c1bd837302f6069c4e8417da9ba05f2094c11b1aba) (ReplayFast.packedGroup 6 0x48c27f85270a2625da119c233130252fc1118b54854709ccad3413b8526514c1f081a301462a9c05f813a8543161c3b0429d852627ea14ac299154d09de36286a30d5209dc420428d8bee17b440d8d8e84ef564c50542658f264b6a11ec627120500de22a8181157a1a6401b422b88aa53b47d341cb8526240c32989fa82fb00240e5822b02fa08349f085f7046a08344ba9585246e149c95b833b024648c45079079281617fa115c17d041a42bc0eed2b716e5072e0e5822b03b908d695b8b7684670c6c45041cb9c7205f60048233046a08f413285bf02fa3d4c4ba86c516e20c640e58d5f0df2356c2f88b0f1aad099611e82350b7e05f47a988570d8e33749478b70847b16fc0be8ac6846b16fc0be8d0c846716fc0be8c2083830cac0e041cba0060e0c0e542319cfe279ca294223a9d23554364419f8a9649520bec00902fa067c11185f7168a2abc9d189aa8447067c9d38b40833f05f4004819f0462077435485f7139e211c1118ce2846317dc5bb41dd8bee4faa0cfd3a716260f3c9568975033e53a40918b7b215e2d3c5b99063161d067e0048a7282fb067c0be86f9196d05f600486bf16822ff4554831912de289c187817d04824a220cfc2250456067c0ee86a90d8e1be4111890883bb0c64801896f256e08440ee83831ffa4a24a7783a301d640fa0eec6a90446300a0cfc225045607744ba8b25046245d41398979033e2c4471982b3140908c62f68b72845717b44ba800914e6089c37c800915cd089e33486051512258c416883103ad089695693a703bb1be45bd41d7a79e0e0c1d081d703ba4ad495282d109364e6a111c3190f91017602e959328f1088610a82ae842f161c10b421b91fe109210bc2150b61082ea5386c48383168c39d41a78056385a0d1c5a11d190636277850a82fb00244ea401f803e384a0bbc0c709e90536027814c82c3100c1f3415d81da21d20a1c07f140502d69de8a7a806f0f9401b80b4827b07041f1413b81ea367a09bd5b30716006c00f9063026e1a6c0ca9030826f0604466845e825b571c65740e381c62382094c6991b1a1442093c299196104862de8d8d2a9d045609994e8821f31cc25d8cb6821b05fc56b40e99d0a02a2070c161086636aa067c05d149d03166408daa812b195c32a80d880230044086408b88aa55942b386990dce48aa033c06716ca1ac45c440678d661ad46914061a0c6089a02ec533147900fe2178435093a10da00bd0e30151002603386f70011003e67283cf1969002600480670d7600fc1928de9001e017430a813d00c2005c46c82210416009a030c03f0012019c35d8325001e37a402e86150d3e04dc0a0806109ee484c657808b22465524aa68543012a1be409440958a4610d2045c08b004e00fa045c03f064a0a84004405d80ce1be4033800f012a002435d80e10a86022c01f9549064a448c1158de900c2017407480cf05ae043ca4f828b018a0362087c2d707222f94062c659018903a631c8e97025203a4643804f1bb6366c4758b8480bb0024045954900c200fc033800f012a1aec0708543064a08ac31c8e97024637a4749869f00ba013c074843507b2137c0e7810f0a060dcc5ab8cd518c60dec60a40e98252120c1638485089a2272045c00f0012019c35d809501c218e401f832501d208cc118808b1bb64e32074c0610012019c35d800f012a038431c8123007e0c94074808b271a05ec4e8839b034d043e0bd84df0a0630341af89b68117018400480670d76003c04a80e1039e150c0f38639265600fc192859b0c9e3a4c34f922b009e137c04582951f66318c29594a92ae903a6a15800881c300fc1928de90012057409d8a76812b003c0918061012a049a067c25d0baa10d2062c2d70ae50256007800900ce1aec01f83251bd204ec0a18bc5049a02543248e5c812b0184004803f1bd20c94033800f028604ec5e282210416388c14c942b049a09cc35d8e5d0c4e02541bd817d05e226cc61e4095807e05dc007c00900ce1aec01f83251bd2380c007822b019e0954941809503161e349098caf12e5025601f800f1c06098c0b180c501c200fe01f806116f234545ea87bb18510026004803f8dee019a004c18d001100b61498e228013019c016832500c2002401f822b131a003c1698123024d00fe0168009012a009a004c06700c2043c0b181e7022a00242a181cf007e2cb460b8121130d002601680090456321c0744115805a043c115800f012a0c940308e2304e600fc61c8c3f297a30f201fc095007e043a074c32501d243542a3811507221bac5f2844d1f4d04566f4949f1ad20a2c45f916a807f00b4115800f02460c9403095a504e600fc1d1837b06e605ec6b581a713c652f44f5410f825a0184928809509b200b42a181cf022a048c0d1810e825b0184928809509b204b40d1c37b02fb0fd46b7412d805a03840918095021f00b4a4f827328ea05ec030803f034e043c4ab4095805a025400480671bd204b4118817d026e1cf438b945708a60ea43748b430136120a0bec02d0012019c04a8d53110e04b411885431bd2380c688826303161c5c3c68e8d075223941b68b43131649241b3412d864a221c0338de900c2003c1c68123026e1c5c00b8127839e05f204ac067005a0c940048095024e08ac1f09031001e028c6ed412780c24944004802d00ce))))) (q (q (q (ReplayFast.packedGroup 6 0xd1657185eb15b90816125820513f50226044834485930b2457743c58012082a1e0c01d2b010efe33584be8777152c2be43b9827e2f2a1dbc5930d723a0a1d4c5951ee24c021a7c6af069d0e962108c288237006408d439f859a50ea1cdc1bf03760444ab7435d9c16309a0c1c39b000a02a42cd91752b0a19040c187970bbe080c1da839f00ba0d721cfc4ed1fae392401a41838d420e6c0c186c6873725d437c8bb90a4e166c0c38641073645d20c1c527015245d4ac2805d073e313410181830f2d0e7e09f850b20f21a541ae439b85a600740178203158239721c6c00906b10e2e0b5816d1c0d0e1e20b9161081d08fe2ba823e86cf009c7aa43418682100c20e8dfe847f07f4004823e86c34e541068a70830340c434d8180855718a4155435f842a002453c43578d2a1b421a4c3ff0e59012607792b921a20a942348048868f25140f543458962370a1a1c5150a350d0684184111bf9022604487d4867f50146a5433d87f20fdc06688ac86675034198d56d037d0ca62518664864f12bc9b9431fa826441c23d42fb841a3a12178ce3b09090b7e3178d8083b307642694287850e0b7a175c5a103161c5c41c809f07c10b9e14394e285c732bc23241b183620b0a170c13f20c50b5e10a959a85a70634645813f0a250b2657f85eb15e9054e269853f02a50b063b4848282a7054c29791f3073e35ba0d3c1a700690af641c8de0856713b473542a38d624de214ec4eb192509de029823e84db3a8431184a91b4108d63408480816b0a4405a422b851e0092112d5a90c461944a61408d8a1621dc289406f861e231a02ec0ad044a0294152805d0cd225d40ce86bf00120c3c57b88c70df20e5411584cb099e1b542fd835900de395c8a98f2923020b3c01c808c8457089402e80ad12ea0c3c9e883612561089602e8225099608ac2fd86d4845708ac00482768457017411285a7099636acac686c8844b002402e8975015a1afc2d3829d292a0ac411285fb0bda223c37c82a30daa08ac1ac82b30b3645d4320823508fa4bf43bb869504da10ac28542b38afa0e544718ceb22fd0ac6229847a8547021c63f812713f50896112805c853b1afc0e78e7100b90a560c583768437114c01a405d801201742fb85a704350176056805d276e25d43648527166e0634285851302fe04fc5b38291179505fe10f822d1bd620e20aad3230fe5017602e86c88117022c0bf869902a9022e0c7808a816b437c05a428d899a4aaa11ac6c10c3d08cea568b02844f5034241422381fa4aaa109c0d9117e53aa0ebd4570c3e0a6401a417f88aa2b6a0aad22b155a523a099d27904264c2208ac29519d102b600480ac821b473c2e59100815b02b408a81330bee37bc91d40ad92ea045405681330b4e04342fb8a7314de072c4fe8a06821b045409980ad12ea18140be8155021a05fc0eb8d3d0275075e2fb86370bda17dc111896f101620340eb422392de25520bfc10d02aa04542fb81330bda05fc4ba410d822a169c09985f7015a00144ba817d14e629bc0e5810d140d072e2fb8215046905fe302884312d620fc0eb8b0082ab045409980ad0bda17dc002897502fa2a3c5958c3712de2874086c293027604340e541338df202b44ba817d026619042cd9585060a45d4915827302aa132c34182f502fe088c1138ffd12de2942113c8c3284a2b9a111ca73044228120bfc975026602b418281150bda2c940bf896f143105fe1138a9282ab25d408a85ed0bf617dc30293cd04820554599817f13ae373a0bfc95d154a207441081d682ab2a1458d896f142904ce05681150bda25d4302813316e6272c6b385ed120a17dc48081d6826717b42fd800512ea05f45948a8d17ea132c447896f14360a4c09d829d021b068c09940ad821a088c08a85f712ea08cc05681552b4e09cc613923517a505562f685f70b4e0f5c9ce8be0815b08cc0868223022a17dc4ba860502fa05fc056859b02aa4e742f685f717d6220c44281d682ab2e946208863070e3074aad8154815b08cc11181150bda17dc4ba817d0b4e0b245f080ad051908ce0868223022a17ec36a897502fa1be4265817f046619042cd91750d0648ac13982f5054648d47fe8bd6854725bc1518c2b10c6306a151c30f141908ce0be811512ea1be40bf82230bda08cc1518bcf056221bc6a442b18bda218c69942a38bda02b45e742338bda308a111c115044629ca0bfc10d022a088c35485fb0daa17dc4ba817d105605fc4f6898f133202b44e3945b138105fe2f6817f139645d41398997246a264c4c49424844717dc11186f916ed088e2fb897904464e7458b422382fa25d4111845516f6097c5b4951116b9088e2f689752b0a2dca086c1150bee25d40be896314e6088c37c810c844705f408a85f70bf61b54539896312ea088c1198a8f14fe2c0456b837d2a222b2a119c9750bf61b5411185ed15122b7c8ba8273118648d4a128a82844717dc086817f88aa4e12099c32d107104365478a7f015a04344194115a74e082cac9890712ea05f4099817f27c2083404e81150445027614983e1014602740d1807b18fe2a9c5c28095089e1882111d593044628020bfc975129627f4a26897c82670ac44838225041608cc1598975044653a40998849169a05fc3628e6705465422158c90702fa25d422a875705610acea748b1328f6) (q (ReplayFast.packedGroup 6 0x1d4879805704c2427402383d50f021e1c37f875b050607cc0fa86b10a3a1a4200ad0f3000211a405582a50092098499a8015213a436c1e783d103e22192024d0f321c209a43388049057631ea00ac261266a427486d80470b5a07c400a405b80ea43cc87082690ce2012425f82cf05961e8487290db258e07f415d921716d501560888145029606740d984f91dfa11c4391404180120522005c71b0fe5000600580011dfa03c41f6400180aa43c40059053081e43b4246842101b601cc03484bd0f421e7c3d2871f0e92016c0f0808f0002010401c8063213a388413090e105ee024a02dc05b1efa002c82980c1033a0684071405b881e43b402a90f10016414c246842101b6069407d400b81223df407c8e210016059c02d40918182015487887e920420734005809103fe032c066877b1dfa01cc07c8e21007203fc870840f21da0154878848d08421fcc7548715059e0b44165871f21ca43d486d85d106d20a6c30c82a5122643aa048c0cb019a1dec77e80f91c4200e407f90e1081e43b421080db213a1fcc15687150e3e10dc04840c180aa002c34e85650182002c089819d023a064c1b790db00ee190c87281ef00aa43c40e981191c4203e482981a5018e3df208cc40f21da0154878848d084200e444b4113888a3bf420790ed00aa43c4246842101b603ee87380f588e234d425b405581ea0152063c04b1441016e08c8fc280ab0154005869b0d2e21fc39b4055a1ce032c066877b1dfa03e471080c7186a4384005869b0d2e1a7443f8fc302ce3df493b811300aa0a9415682a9213a436c0ff876f16460a6c0d5836680ab103c876847100a9002e0058e2100b643bc755817307cd002e00580f58842103c87680db01e203e477e905321ce11c407a819d034a06847be90210832147c875854b09120994a3040f581e23bf420790ed21ce11c407d90e10842036c25b87270f4e03d426140e38a3e408202dc00b081e43b406d813d21d2016c24584451dfa038c07d80f921c2414c87384710086056487290f30ce20d243d187a125c61e5438f828302aa3a9c2a5838882b303e482980fb21c201cc210840f21da036c16781c501ea4342071c4451c423bf42108457018e0334065815920a630d487087a3081e43b409e90e909161084071415983aa0fb20aac0db1c82023c3fa8424827b04f4060c0c11df904f6066800b21e6439c210840f21da036c238815521c203fc07d90531c42065c0ac90f5027a504c11490eb0dda1ea4334925682b3123c1df413da1ce103c8768471010643cc005872b02ba11fc28b92770dee193c2a5855d0152408465293f9168e04f40ac8fc2832f414c3d0871f032e0fc20aec48511cd055600590e7081e43b423880cd21e6108417a867102ba10ac71081550af6091424790eb21ea504c2ad872a82bb0f7c31e8c6f0bae1a0a0aac421081e43b406d90f30fe619c49324055884205543de400ba1e2002c87480c11dfa015482980f908b23882034c40f086e43b202ac07300b6103c876842100aa05741da8e2101f603d4870405580aa103c876848d08420ed471080fb21c20b3c16590e521b601a43d187a125c61e5438f828521d60ec42368fc70b06110c29090210a963f0c1b6819a850b103c87680db0196186421b9433213a07f470a8285054a0db41fa8092876b01940ea83ea80ab43d402a807300b6103c876848d0842036c16884c10f3e1ed442281d1083503d633890f2818303d4078826e8017103c87690f1091a002c77e80f101ea388487080690f464bd4060400ba1e2103c876848d00161c9c3d3806900ab438407f80fb07d9002e878800b00aa43ac1da80c708b2388407d80f921c2414c16882cb21ea436c3b2861908d232f4a198e41213a3df4ac381fd125d116620790ed091a116487080ff20a6065c0b78f7c88b3108403487a308af4bd43f943f5834240820cbc06508ad015620790ed091a01543d087950e3e065c87080f501fe03ec77e905308da39041fa4457a6561cda0cbc40f21da0b3c16590e521b6111477e90e728c212dc2a5854d033a065c810444581e203cc1f640c18182439a02ac421081e43b406d84bd08da3bf407a80e321c1002e20790ed21e21234210800b1dfa03c407a80f321c2038c7108055081e43b424680db0f3e211439b8117204101a6210840f01c643b2005c40f21da43c4246842101b601cc0058fc300ae07443da84568017103c87690f1091a108406d80cd0196031c005905301f2223471090e1007201a438d87a701c7209c879400b80e6103c87690f1091a108406584590f26018c02a80010016388407d90e108de43ac23680e3088a0a9415682a90c0a427470a90da88df0154710806d0ed11166210840f21da036c22bc79f097a10de23890e6884b3df420c90ea8843103c87690f3082a439a20dd021022e3f0a20cc19d03424084088943e881f03f4081826e87eb0f9c39b43f19c823df21f6d0531c420fae39b816f07cf4cac7be43e5aa6e4ada153c2a70e6a4ac21f1c1bd04e634921d9c18f1251022e0458026816b0b1c15f809f01690cd610680e8835b2bac0d641078632511c19b855107660cd42a981f5008a041a1f0d301041a0e84a9f8f9887bb0a2c16143d9917e483a190c19106410f5e3e8805d0fb10d0e1a18930875b0eb42378583188e023a1e3c4a101b1) (ReplayFast.packedGroup 6 0x1d320bcc3f707f200cc1284177850e0fca0b9c5eb0bde31ba0b4d279020d0576004808482b717dc6b240d181a2288c193415982621faa0aad301020d052e0048a848293062c0d18717154e4afc30f406180c221c4029808c81530e0c7fe83a305fe02a207ac34101e9025e04b8e3e827b0724abe40678bea019a099d3eb15fd001e3288006824f01fc09341258b421002090cde9168502a618c94ef284a4adc944849b038e3daa042ca7302422b9c0428ae1025e04ca042ca8901522b7c0428107024a569c139923514e502160548adf010a2a240978ae313fa2b9c53988b329de08f4570412581522b7c5398ae71512021409e82730526049209ec9bd2b5104be04280a915be04bc37c8ae7060a041c8ba82732b1629ca097c6fb0df22b9c71b8ae481530524054813d025e2b9209ec6f70153052409e80a915ca052c37d8344829752d404240a9810a17c405485ed15c60a4c0aa413d95ce2a240a5813c82ab3e3c56e414b820e24945448a7315ce0e0c0a485c5069d05262e0814b0292424c572414982962b9c37d8ae302922a220a5c6f7289a2b920a4d43714e50216090808515ca1bec5448ae713ea2b8c2ac8a72827b53bc539413395c622cc5444121810a0482097c5f10df22b8a042c133025e2b7c3528085261a2b72097c12f15ba29cc05686a902662b9c9da8ae30306024429c900282671be40978add14e61aa49da8ae2825f005c1054125ab16041a090c6f715c90476344836306ca15c434781f9248e1d0208cc30907b9044e10a895e820f04648718bcd020e044c5ea41078012041c53e411382262f4c08e947a8233002453e8975023104760048a7d0f9a04660838bd48227044c5e686fb17aa02b408c811d215e2f3a08ec1831995046637d8bd524762c42089cb1100120f9453e410796222f0c0ab8b9f16221bdc8218bd6807b00e401e8f3881eb423484484051c0d00ee29e8d390a7a046407a80090a4e0ff468a891512322b9461484e70746044c0ce812106b604745bc8d5306b20c6495b86b502ae056c979810706a605e42928fe1092e00ea090c53d0749046607a86f90a7a35bc5279109185103d629e800915ca14f408c8a4f041203d45bc41198a7a075408c8209023b34542738a9b123645740dc81bf0fca32d40bd818b013e549c04ac0951751046629e8d1509ce246448a81d517aa0c6ca628119196a0cdc091812502562744097811d037207c4692411d86360cdc09182a5026606e40bd8e67248e155c16a843c823314f41048b97066d044e4e893a316f103ee7318d1481db03b450440f58a7a246c95b896f041a04846ae40f18256274204bc0371bed022e276856520c640f4a484085a7b2005c8494051a7b613b483180c12ac900de01b86f908aa07ec07840378df6002401b808b0df202144ba80fb012e11ec24186811c764c0c028826b16de0bb412780f506e1025e37c808501f6025c004844d0df2184c37d89750ad6044c27d40978196025c17841138df2044c45c872e8227132c33d93cd049e0f1a07dc009006e022c07d80e681eb1a7427d856b01e9042675388b681f71be44f4861281e31be4042845501e224cc14c867b02ee0c0a07ad01f2b5903c622a88b10e32111c31083210c8e0c0c71d8ac481db0d7c5c140378df200dc2c0830f006e12bc263868281d30b1c15f80a3051e00d201bd3bd006e54949de856309e603a405181a681d3120411a83dd1c7500de01b80090c25038e14583d8818f4cac9fc85108187180c48140c1809e04440d98144816b02941f18b6681572ba41644093813e0b0a048cc05169e024c4d7809100122ad40f381490256245a049ccd30126337c03486fb0dee338ca1b8ce68127024c516954919ba1ad40498a2d00122ad404880690df61bdc6718ce707064adc7fe86dd041a0bd42b58cd9174202d4670409180d202446029547169e541c03486fb10c2338a034c093119e234c6728b4f0d5201a467380ab19ba30141c183a1255a1b6c36e83a305a2126c07581c70bee4ae2055c06919ca545c0498a2d045e03a2034c009156a2d3c0498a2d0156030c4fe8cdf00d20302061c0ab0c0a33945a78009156a024c5db8c05274e0df498080c307460e8466e80eb246a17dc10892e881874e9c19a93008157339459d8b4e812730140618b4f01262edc1be83a105fa02aa049c0930187002455a8ce512ea2d3c4b780c183c63372049c09301571bec671409385fa2d3c1528009156a0e9c95b896f041a3374742802703b626ba034c06919c642bc37d8ce480d330140348b4e81231bdc67340698bd61a3410c8211042a0834a6e8587119e234c18c86b3288e4e841d781090e0a1d8c0348bb706fa0e8c0b2835080d30be4516835b263e52f4670823128a61a6c17a89591d0d018e7de8e0f02d2412a02dc4ad094610ba02ac36d29a9012663f8376802b254c5724001800200540f5905280171e14005401580020ed471081631f8605ac0b290ef1efa030c02587ef21d2439c87683ab07fe122c00480ed00aa408400a8efd034203d200ac1631f8605947be83b51c42012c000816b21de439c3f790ed018643a41d583ff001203b402a9021021601d424581c300ae0054031805b0092442a031c1631f8605947be83b51c42012c000816b21de439c3f790ed018643a41d583ff001203b402a90210216))) (q (ReplayFast.packedGroup 6 0x7c039805500ea250c00489fd27d620344b783e5124d01d602a8073060a1be440a804d12de0f944954073817201cc44580750df2221203ac01f017201cc42886a90d8a222c02a85f70be221ec482954904f501ce02a801f113601cc35495570d8a0904a44804d00121be4acb88430be22412039c00929122062038c6f912550176004883480ab25d400fc01f113601d403981db0351007e00f87de809b0024427401f803e2462024c1310121007e37b801f11361bec49088011222156442e401f8dee0174058804900e601e403b8f0b003e0134798944b1831013603c804900e602c40268f4700aa0772026c0b100e601e4024801f1012217c798805d0186066c76380551e860a940be85210a323cec7a08f3700e201349ec8e2a80e301cc03c80771e161bec3a6404d80e601e403b8f0b001a02ec2e085db1e023d141a585ad04923bdc97b92c9261e1db43898f170ada1ca46d78eed009a03e48a0405d8186007c058804900aa1bdc039807901ae20240cd8ec71e860e5c798805d095a060c79d405d80f201cc0f6404980aa007c06180b100e601c406b86f7095212941cb81270242066c024921928ba186c34f86b9016e24143b380cb00b901c602a801f018602c408b81270dee01cc03b807110be3c1c0c48db727a1062603b80730fce066c7608f0f24aa22540c1c52102f9049e058801f0dee049c99082c2824f01cc05880771e26015437b8f0f03963c1a08bc055003e030c058807319e61bdc09386b9072a2414a098767024201740cd8116824f007c0618cf30dee4004090921928ba1fec024412180aa1bdc058807500e63b7c77081cb1dad045e05b80cb82fa01cc0e58f3f0a423b3205bc0731e663cbc762852111b9015606186f70af9007e06180b1016e1bdc37d805518aa02c406180b70dee1bec02a807500e601dc00f8ed31dbe06f4149828b0fe232f47708ed907324cac76b8ebb0dae1484474401f816e02c40398077003e0db49e88f051f7e045c3678ee51d8205ac786401f845602c406180b70dee1bec02a94b5024e032c06b924f02422d9c9e8935f05ca51ac00f41278162030c05b920f00e20f6437b86fb00aa368c11181f127a2231c1b7887d195e1ae4366865e80ab52d4038807900e601dc2408f0b10122734147828b00aa11dc7988f4724a63d0c36b8188816f1bdc0d58183018602c405b812708c625b44634127816254ca05bc0b1018606ac0fb925500e6060c00181f908c6049c2549405016e06dc0fd836f05c61ae4482876700ba33640988009118507ee03980771e263c3c36b8f0683f301c4463946b095236da0fbc07500e601dc536945905263b4a0d5c0b103061bdca9980b100e601e440480771e160db4798829301861bec0fb4183830606aa0fbc07300f201dc785884d0afe07b67a381dd9e86072e36b8920835702c4404807900e6030c3f48eed1e421b3c08b8f4102d63b1a0c1c0c3016206ac37b818300e20a4c46682eb0fcd06ae03884631b6e231a061c0b10186063c1d981bb280a06ac37b82b2835701c40c7880900ea01dc0398ed3051e072c0048071209a063c40494ad078606aa0e5c18f209a1bdc226845113e60acc2c081ab831e06ec82690df0aca49d434e82c717be0dca0c4c07900ee207a061c6f7018505f644988e906fe21ca058c6f701610476818832d012902c637d80b0816f01d403c88f9160a235a058c07500ee24840588189113502c6058811d014a23b40be80b70ade23720bec099013e01c481882930d360cb41368374823b01e403b89111242030c1d990271215030e49080b9913601d403b8188816f01d4460890b03da23b2058c6fb0dee05f437b86fb0132029415280b1016e02e405d807100ea226c4608911124206ac476811d020e030c48281f711b906ae44d807500ee063c0c4c365020d060e37d817d80f201dc4858911204e2482093c51120c613bc232405d9e063d2c2e58f3c80934ea4957401585262af495f86208023005429980111a8d005660880118022490c5ae401180221aa4920401182fa02b44ba81270092017400a8a3d05260044042860f137e343c34c822480934edc024417d820e490c5ae89750c0a0054354860f0ef1049e02e8c0f0bee049c14e8fa319461be48018ca6824f17dc2f6812703120242093c127002a05f45d98b4b14560df400483e1156505f609389750d7e0f3c0be9519141e232c91a88591a1d05f61e78ccb2a31049e0488189079e25d435f81272a32232c1828d0e824f005464d9518802b017400a817c80930b840d5818f024e012200ad0af002a07740e58d67030635c42fb81f883bb07740048107273202120eec0ad0012072c00a9363255a17b42fb8085042a07ec0c181dc83f739545bb9425184d005600481cb002a242457e81cb15ce005635f81fb002a400a0fdc96f141e400a050c47b090a02840e441cb8012021437c81cb2b2507e6ac983c482d305a404241f5aa7a02120f9c0a503b2483a0f8c10303b107be1c681e720ea08240568dc6805300ac014814483c300d463f9590839b30d40dd41c98102086a0a2c035276e05120bace9d071605d20dcd14b22ee0e7483541a78456009a0d2c5130a1650541dc41a39a3e1ff46974195832a4a120d0c51300960232062c4310189065e065932c832754740dd41759bbe05d47db405b80b6) (q (ReplayFast.packedGroup 6 0xe3410481e701f63eaa026c5ad03dd00f6a6986fc803f1bf483194d303ee0aca005d0630012002c00f94d300161bf200fc0c10565002e00594b51b3a007c98181ec803f002c0288d9d296a418c9c48009003e25d4242804d21aa0e3410481dc801701444ba90d500da002c242838d25e607741048dcd031e02a2005c05112ea01b4a698d650012418c091818300164e84055400ba1aa014400489751aca01b4a6980e10306055c0b184f908d20ff4084843b08fe10b42138ecb1ffe3fec6ef803d0015060e0768b9129422e0a084c051001201b4a6989751aca060c9e98ae11afe341c52f40e183122b32036c4ed00a2002483180c10ad2504c228946503f2013c4ba8d6527120384036821303f604e401a838d049604220fdc0090182519402786e30ddd0146004805083f313b483184790ad207de00480c083db418c02784ed21aa4e2472381ed022210cc23c856883ab075413541f1959a04ac4e141ed884e56ba0eed06909f211a41fe84851dce10b421380431bf241ac005c00b07a50756106833b010902a61468e77014a483c04584c5015205fc82a41d380da133421c41cb8582127c54541098dce04220decc9100b101d603a815c823f17cc02c40759a0a01d43698b69023e06ee18c9298836f0f3402c417399b645320adc527289102b605689c900124e8c042414b88260162077c5eb02b5032e0808c18817702ec31a86291b09030e6ba862b1aed02ee16f8d7c81530294ada405997e202ec59980590186057202cc0bb00b206f42e081d518de09d42b0837b060202a4139867f0176016459c943717ed02a605481bd00b2170413a8c6f06e21a6ca598c6902e65284aa08674817706f4639405980b206f459e8059037a0024552831917f21acc05d8c690152032c63794dd229a4e8427e84df0246144462d40cb80122a9495b820d1c66568c5d540bb9ff202a202cc05903aa31bc0048a85286e29a202cc1d5017605cc637862f0d5602a415294a10f361b6c36c821103a60c7433a805905b2032c077800d2586090a05dc0a91ff231a2054c0a921c6374437d8c6f029602ec17e81bd00122ccca1b8aa527462694013959f175502ee0a581bd144a374437d8c6f001206dc4f840a998d206f46e881dd0152072c51240a998d207b43fc81dd029637445ba86fb18de05cc0dd862f0cea158417c82ff01520e1496180ba83db31a40ee81cb1ba107760a58009037a2a944f881d518de05cc18841d58df63742065c62f0d561b6c33986d903a60c7433a82d90195052e6e88a15029631a40048a850397085c37d81728297052c6e886fb18de06f45fc862f0d561b6c59992b7060208342dc8e850d36458c5fb41bd8dee37420ddc5870c5e1aac2e684971f9906de599800da86e003202ed301041a0de402e409b813649240dd41ab865624b20cdd20d1a21060692d811d871a09c204ac29303360b14463830d045a02540c0808102390256149819b058a08b4463830d00fa02520cdc07b0132027c08e80958316025206ad20d2a4102c6058819b1c0102c635b8693036e02440de81d50162072c0d5815d0d6e1aec6b286a101aa52c469340d58d6e1aec6b285eb0b0e0c64350894701aa138451f94bf06c2270a0dec6b7037a05743ff81d58d6e2de20e5c6b70336024468a8cb5035253f46ae41b78b6e3572058c6b729ee057435d8d65016206a40e381b729ee1d845b241c78b0e16346bf40b181621adc37c8d6e837b1be467f40b18cd21adca7b815d0d76359435081bd16ca251c68d86b7296a02c460b41bd8d6e53dc0ae86bb1aca06f40d48d5c837b161c0dbcd2116f106ae349869524561bb480f41a98d2616da0cdc6b7039d06266958a3f1a0e346a078c0f10109060e6c1890f228905f601d85428007527413b800282c312a4096c009025a119a086c3431a1e04344b84155a80a401a093c1550109025e01b80970c26112c2bd40c3a9de509424d838306320e841d192b7251203ac0e380c2821b18cc08640ef81de123405d40a98d5618bc2f5858729420e7c2e7400d801a02a2090c00d02c1045e00688668227003488840cb801a4aea061c00d1ed502f600693448177003498940b9801a1c2a05bc1e703bd02d688293d9296a36744fc8546816302c48718d1a816334ac51f910903aa0bf4089821513860cec15a8123010606fa03bc0bf0b0101d669d80750df234da03ac075296a01dc69885f716b61b12053c03b0a2501de03b8d3a811700ec0c68b0280ef1bdc69c40759a761bdc69c8d3b00ea01dc4fb8d3100f3438c4ba407780f2290c00b807680f317dc03bc6c50d4e28ea03ac0090dee2b6403a80090bee17c456893d915a501d637b800915b201d43538ac280eb002437b86c515b101ce03991550ce246aa039c66b0cda453a038d1b30b8e466202ed42b1ac9015609180b4809b18c439a401f8b7e16dc8718d9d299e022c053400d80aa438c026800d003e226c42e86a90d8a17c448285f700e6015440289fd120626f4495404d91364174006c85d00aa007c44d86bf0d521b14026838329de189c00685c10b8a01746f98767071a0002006c89b003e48ec02a8605001a02f405d863b0f724bdc9b882070699017600f86a90d8a42bc2e294fb00b9013600f8075120a42bc03b807107ca1be40264077803e01d448290af0012249c1f293ea80eb) (ReplayFast.packedGroup 6 0x3cc36994b503f6018c03a89b31b7e189c21d94f90d05018e1498063296a07ec05d8273195204b2031c0f30da6033c02c829306da03a46e68009005f52d401781fb010a024403183cd0fd503ce37c80c8819f002414980bb04e652d40fd858901e6132c06740f3852602eca5a81fb0b120db4174807f04e602ec30686110c4e1a0c26883c70fc201d4220812c81d30c3c07486f9216103a6a5a81fb01d2231c16180bb04e616240f58101019d03a6074809903d503a60f4810101e60b0c4638273017652d40fd8589019f325430640979c62025c95840a3806e0324a1280e0806f15ac45e81ee805f52d4067803702a215f43098483014611ec340810d005e00cc0ca80e8821b002c5e5883a819f04340a68449010a04bc1f080ce825f2dd4070410d821a03240708b75025d04360d180bb296a07ec2c4810d0212304418c93631f1a01d20fed47f00e9018e03195aa83f7018c6ae41f180c607c202ec06300b903c603180f08347018c0d141f580c607d2076c06301d907e6031820883ef018c6b2415380c6054a007c063001d051e031814683df018c24341ed80c61d4a0eec06311f90756031829e83a7018ca7941c980c618020e3c063122906b6031891a834b018c66a418980c634aa0c1c06316c905fe0318bc882fb018c68a416180c62b320a6c063185105260318b468283018c652413980c63332096c0631969047603189ea821b018c548410980c62cb207dc06314c1039e0318a4e81c7018c6b740e180c62de206bc0631885033e0318bec8193018c6b940c780c62822061c063172103060318a3e8177018c6b540b9a1be01d205bc0bb018501e6276807480c701e403140ad8ea202e2055c38700b102a68318074814f1f1434f408ba12a483c081868103e501ee0c7823280db038c9e840678ac601d2030c2371341016e1e4805880ab14a402c405183b604ac0d6403b960234b4a3e8d00805b46348c3854d205d007e3db843100b100460088c16802f4c0493c820d00a9004600880791825004635f8011182d002e004800b0dee007c9db800b0a7a4fb434a801f0076074c01686fb0d32572409182d300a2093410787d307de016c21480172a9a44f40ea4017849a1f7423c8017041a049a02dc00b27da13bc3c8847b0c06119a028c00b0a7a4fb401680c70f2215f427786fb2632098c12e81a500b600f421495ae807b0e5412f810c8077002c29e835727d900b600595c9027e4fb42778791005a021c658401f801657249f686950d3255fc02984f10a7a0f040a681a1018e1bec27784df02461e44a4d8c7d090a120c21d931924c6005c12c82c703ce01d454f801f1186154200fd3a10eb1005e452826b058a11aa005c00b001200ec9ec8017003e019c20f403b80c6002e004800a803f00ec2858513011a1a649fb400b801601d400f803d02fa018201ec03b018e06841c680b68077367401e85130a4e00ec0088ebc8077014401e803b0a25014600f800b0afa0142030c10716f234543128d72807b007c005803d0afa3674028c05100c1018e0088de480c30e54030403d8df2018c01e802b006601b4148817f16cd01b6031828d007a00ac09f81390e2e031c11c806d00f60e3407d8fe31fa635bc06782fd185101ee0088d9d1bc901b6293803b0022367475e403b801600ea031cd9d0df2002c00f803d0066050443e897500da142c34a806300f606d40d980c700ea11ec1c681df085202bc10780ab00ce35940c48183038e055c18c8fa10a9e3f7a03dc12d24d6058406b839280c700cc0058b02807b04fc09c800b00c639dc24182d3039201b4031803c80a301442434063814a007c09f813900f600d40a082d306460ee4197808b072a002c045857d0a4e031c031869f195e16749c2865d12a2121c2c580fb201d022e005806d92ea05f2031c6bd12ea4f64005857d003e121c030c38d07ae45fa028c0111c55007e005801f00a20a3473b851129c61a64278806114c6018c0528027022a4afc0eb40639cee2c0c08a829904d9018614681eb1a51014600f8e77001604e409f802d05a60ee401a8051014a009c22982b10e2e2922028c01f001600b409f813929a6120c0e486fd12ea022a016c13f1cee00cc0168b03053205240d5402d814a06cc0d58026803f002c00f857d005a121c1c6820903ce41ca016c01f100622a400f801121c60ce49fe401f803e004401694b5015a2dc2016c01f0df200b42428009018e0e340f380510342077a028c9750022109c87181ef1cfa0142016c01f12ea39dc0049303005a031c173838d03ce36ec284804f018231fc073837706e6186c372869e80a302b416d402d8a1613c434c85131cee013c064930303ae193c185401f803e00b48718d5c805b007c004800b1aba00ec030401f8012002c00f817d0a16144c046869d09e20f0463b8ad4803f002c053801f0016014404e8b230059014602880090016013c01d808c80a3359400494d3149e35bc026cd070109007e00580090b4e1be400f95a713fa0a6414b817d0a2602340d082770f960c5408e401f818e169c004800b02fa144c04681a100a625d41c6820903ce41a402680628017002c00f805100da13b4831938905c204e45208db880a30144005801f12ea0024831812309da4e2403682e1027236e418b8337150229e456687bb152101b6028897502c6)))) (q (q (ReplayFast.packedGroup 6 0x6bc0ca806680ff1da423d807b8396134a038cd0f0ade359a036c06d040e085c728406d8416395a02fc191078601d2026c06f23ed00967f091a502da05ac728927320dd008e9cc80fa8037003c88c40078012001c042401581020642003c12f00221be40138015000e006c09b81ab004600940c781872826020402f85770e2215d47298e850a860312012c1370232064437594cc804704340aa81908037004400a81d3000e009c00d843b00461a6c3118273004a004437c8027003610ec011869b0c4609cc03640238022009c00d843b000e008c1b986e903ee1be4004804c8047008c0088027002a02c414c917903a61be40bd85530ad61bd430b8273000e0094036c0e301ce22bc0a64023803610ec00880270c421ba41b8401b8036004400a81d3004e155c0bd837506ee1a6c374861e803701fc00d803106aa0044139801503a6001c012401b802a00440e9855702f6001c3b3924f00fe1be400d8c7f0aea008a00dc009002a00440e985510ad6155c0bd801b000e07dc01386f906e64afc026d02503f6038c02680e6804b07dc37c800903f6021415080c701da030c9178108804715dc388925b071a099a00dc0150162001c00880270532493c03f86f90e02186c37a8369195e006c227809b01b1006e4d3802501aa49ba003c0150162004401395a70eae10ec01181d30aa215ac0038db506d232ba003c011002a008c0e980270eae10ecad380b100da155c0bd82990c9e166c003819b0139001e00d80070aa2155c2b5817b1b6a15dc06580a080db21b44d340238022009c37c80232b4e0a6492787571c86005409b818f02aa08fc0a9805f00d606042bb405f822a00d437580b880470044a9740158022009c37c8009002a569c871808503f609cc01182150442017c17e92b70185017e4b781088047004407340158022009c0fb815d002a031c18c86b303c605cc0fd401582ba0044013801521c607ea00ac1f70022009c00a86f9042a161ca5080c30702062200ad3b7026e01e40c881ab1fae055465840118022005401180a50dca017c03e818b06da0dac043405f8046373400880150722017c9db924901b1017e01194051b99008e00880150dd602543028009010a52d4011813700ea046405c810d010207842308025a80a15da011c1fb0b1205f4010c4e71a42038200ad3df002a09cc145805f056e0ae40368025004202540088009010a52d40fd8023026e05440e64025802a09cc145805f056e0ae403694b5012a0024042869706e6009409b40218022008437a406d80224f7ca5a81fb012a181400480f5016201b4ad086f480db01b46e6807b037d01b607f82a680bf0054049909500e2004414593df00be01b415380cd0ef901b604c920e80bf425400880a5051e4f7c6e68aa106de01b4674814300be20ec058409985164f7c37c8101013201b40f9409986e61a5c6a686f480e30a2c9ef81371b9a15d492482a700e1024e00a8273012a002404294b503f6009409b83730d3a086a012c1fb04e6008e2c48dbf088205241448140804352d40fd80950b1226e400ad3df296a07ec04a80110df2033c1ba8371004a05ec09b869700424f4415f80930586083404c87c70366005437a865b03ee4bbc531814701de451200ac6f90ad61b9c00a82f301b20344111401584aa095c00a402186ea033c010825904a6096c5b382c5013e1f1c0d980148043004437c83710d361a5c1ba813727be52d40fd8095060e36dc18680d70dea196c254802303ee4ac401082ab0271035e0bd86f90ad6035c25383272562088e0fb80212536050204ac011012a02ea043cb6700be20e2038c0b900ea04340f04011a96a07ec04380bb0b1201c409b86fd00220dcc34e819108762a1a043c071026e0a4c1ba80110df901c637e8087025a032411180bb00e204bc04242238882325c0be421b957e06420cac21b233d0086010862901c5046609b8194810f029437c8119010e38ec907412f819204bc0a641659fc20594837421ba34e153481942199b8e075c1ae420b841646a20e4c3fd039101661ff8058842f102402c421389720162108c40700b1082e20580588413108c02c420788220162102c40d00b1080e20a80588403100c02c41ff883a01620f7c53100b107ae1ed805883af17e402c41a38a964aba03ac56500e906562b38074832315a403a418f88aa01d20c3c45b00e9055622e807482a315e403a413b832201d209bc18f00e90436279807480db01f403640f58016022a079d50302a903a61018204816b1bec05a40d780fa0f1a051c043075902760c381d6812f4f640fb40718022554a037c3cb00b1018e07a8058806f10bc1008058805f105c02c401582be36ea008c6f9005e00541bd8009014600dc06b911700210056031802f0df2025c05f8a4b00de02741d9801500e2117a04ed455026d01c68ba941300ee1af40fb803308ba32bc39981ef064a0d640388000812f45d40fb800b00b2027410694b5105207ea017c0632a8600bc031809721c607ec8ba81f70b0e083400785b2812f00bc10680bb296a025a067c32d0529025e0fd812d20320242017c00900c600bc9e88681012d00be01784cb15f100be031802f1f1e07ea017c05900c600bc05d9175019e07da04ec09d0275033e2f785870b5e0f34048402f8c0a1be40174063861e0a4c05d836d04e6) (q (ReplayFast.packedGroup 6 0x10e407c88fb00fa4ac43a78081007a01541fd802d295a020c05b8199079e016c00b917c810700d48c1801b04f9020612b825b166101f6a09803680eb540c03380751a8655b421c802e80e339343af8da300cd019601a80390d2e0174030804706e21d9cab694da80c30e5452580bf183225b438481b103d10176023950300da496cab6865e806706a401c402b8b8a2dca012c5c300e10076019802b003a0092021c0cd008603f401983f3006d010e02180330155016e03082371691010e066803307e6010a02bc56f0041010e021820e803f007c28584ab0d3a18f202ac18d07f5001e1db800680a3526c003404d9c0a001a023d263000d0116366800680871ae400340418a7a001a01cc6d1000d00c63678006804b04540d34015984e30840108b251846075c357862f0501001603a92810321000e0018e51000a00943b48014804b00e483780050062000c12380250a82079ca028509010206bc3be8190806300e483780031ca200140af8031280a0fcc00a4039800601547284005800e000c72886f723520014021804503ce50142c0819d0082469c0b18fe1048e07440d781b520663c8c0858039231201440518713233e4e0c0c28485033d01160018e5100b641ba021c003086501060018e5101b603740728f2320de03cc0da82468007001c004956d20de01340b18fe102ca070c7c580430a7a10ac37b91a900824624ab78961232a06741d58105022240cc0228f230df6011c8a780eb00ba095c00085c7059a015c09085a72356000c6e682bb0d96449490681e527ea124202ec00720660eac0ce91a90dee42f413485ad00ae17042e191ab05de199486384a9032a02e202bc1c90f621ebc9638787027a0fa402e4047875646a4130825b217a00042d680470b8e02f43d781c8808b020c003956d0012058c0b28f8b009a010c29e839b0081010e0038009281a3c8c026956d02c605947c585412312010c284804b1b4a453caa280db019a046c7f0805720de1bdc8d485810402469c8ca83f307f205dc3b480310d72029c0ce80451b66467c0ca81a3011e124c1b5871d022e45ea026d56d20de46940b58171009a3f8202dc06500ab05bc706804da6563e2a010c0070df600246b880551abe075c6158085123a008452882150b220bf488483a10cf20b7410981130efe16c42c385890c7d00860038d7100aa357c03e802103ae248c026954d241e022c0f9849d1a96087c11680fd1aa6353c3678d92809b35c40eb84d3021e013465b405580fa0084491812921c63dc4042833b024e048c11d8026804301f40ce80851ae20244043805500b652d452893d91ace047c6b88c2b05fa4b642c88629221235b417d802080ab024468b8055250d021e04880851abe06dc0ac407d93a602149d18b7a80db1bec003406981fa076202fc0490109014606e8836806b1bdc0034023804608241018e6c80473a2c0ff91f4802b01b400a919a80373fa48da85192361005e27f8f86802b08248ca40138a5a0242008c65d024a2242007cb5d1a2e50dc6894007800e52d40094007801205340078007002e006c03c8015002616dc87185bf0b32165c7178475006a004200bc01b0026003c03c87ab002b01f400a400f800e005c007812d03ee008c4f280ba8047438c009400f801e032200bd3d90025001e00b800701cd005e00980b50035001e0118051000e005c08e40518026017c028820d28563a140fb85bb0175017e00d800b0026047c04b405185fa0ad433c808309661212011c15d020e0c6c009801b066e3844980401382ba004c097401783b644240288132802707ec00d80090df2003c005801703ee004c2c3802300d207ac0b0818900be16bc2e480590ce501a600b86f90036003c0058013063e01a4381920a80d3006c005854680bf0c6c0b9402380be041a00bc05f0df200240fd8023182205840bf8189002e09ec06082d70175005e0bf800902c2005c0f89278802f003c004801702c1008e00d800f001601a40118087142602ea043c00f0df207ec00d800b03da16241b0402380be006c007800b0df207ec13d815d0176008c55b80e6804707740eb802280d3002402f801b001e002c37c81fb03de02140fc81e70a8e426c0ee81d703aa49e202fc009000e017c0c1816103e24e8202fc01b071a003c003800b03de151c043405d8776469a022c07900cd00d601a813b00bd004603c801080434c0495b81c506760abc15a813505aa037c047838f0eea1c7200dc15d003604c40e7944880370694a3e80688023053c02f400f8df2038c004801100ba0a9400d80bb010a04b40e381ad24f24c04022820d0126003c004808500224c0493c812d003602ec2c485ad004202544128090804311040698472801f00240428011260249e4022812300ba006c05d80990b124fa4007817d004202a204cc20d035a071c09682a5012707eca1581f7297a4f4c13f843f10a6087408280ac80bb006c05d801100120214073809300ba07ea049c0852732039a00dc09300220024042809903ee3fe40fd80ef0b0e006c0be8cdb05450266008814d0c9e56a4139923501c1024e004808501ce024c0fd8215256e0382049c3a900230044aaa8007020d0046004808500224e8c0638051021100460838011001207d2008c0110125025609180a881270024078408783ce07e483840818a12) (ReplayFast.packedGroup 5 0x2002c12302d1000e0f3940d24e60cc2000c1630012004c0018011000201040484003800a4f640028015045e01b4001800d037a065c1de400d800a0054117806d02f20fe42f4826e800700042a08015006a01b419e92fb01fa2514525851700060084006802c802b16fc0024013982200149ec8d0f006a345c0368d13286e2d72008d47d0109003ea3e8b5c801b0004020821700b2463a002c035001e00840048085000a004400693a1001e00d40368b5d16e2075c7f3918f00de2d0403f919b00b21484001875f2365003601a800f004200140088009010a048c0068b710256075c4bc8fe702ce0ccc72b400d806a003c0108005002202541dd800d02ae015c7f2400d806a00840048085001a3042008c009010a01b401a8b771a2600449d18157253a372c4e78fdb0ad607f41ca400f80020104002c0910012017c004808502b6000601a806d008e0014001801500721a5400791af002646b400080cd098a128c24f8071236200948cb4001801e46bc023806d006a005c7bc8163003646c47f180010b8a343c0ab8b72802f003c8d780390d2e011c036803522fa097c2cf83710ece1d3448f8001005646c2009c005000600d43af400f806a01b4023801709f2004c608800f1a1d005e0488ac10071005600b8047184601b400b8c11008e00cc01a81eb0029005e01a80171496001400180bf0099005e0028003008e441c00b803b03724a541028c4480770014001806d09a6001400181030076013424e82268077005c0b181de8023309c1c18b76800b005c019806d002201540028c210bd6309a002c01700760024019803900221a5402a8085000a2dc40dd8d0c800b01b401a85eb1ae200145bb405582c602ba002c009010a00d403693a3286e344c4e78dcb0f1e001409b810680370e540748732802300ec0368035008e358c0b1801100ee016c8c0866b23050046036804700aa00d46b18d0f0076017400d801101660d0a02ec0170cd602ba01dc0390d2a12cc0238035006e504c01d87b300cd00ee03680550966011c01b941308f600e434980350022187434a850b08720dec01983bb00ba00ec030918f236e468c27493768077002401d801318220e0c5b14061877612cc039866b04c243048c891b50b5a09e202ec009006a519c8d791b10cd600ea02dd2a1218d0156023803500aa462c02c919707f20f7c25680bf28ce008202ac047006a052c108918507f202fc1089185095a12ac8598020805b46648ce86d722ed009e27884ef057a009a00bd2f3280a011c00b83f9006d005e02380390d2a00d4a02858100ea540c0f3816300da0d1c032869700ba018434980330012))) (q (ReplayFast.packedGroup 3 0x2340018001001600d40368e4d25e6127c06c839901ee00740c94003806a00342858079077613bc27886990a261e2c00480010016004c0368435006e00fc00a806b034239342f2814506520e6401e861d034d00060368001281a001c0348002800f000408d8015001a36f4189804b2a8a010c6a74003801a00da000c0070002005c006878b000600d4009806d001a05d4285801f00f2008c02b8d0d03ae344a00bc007000200343c58003002601b4269807b26de083c1698063043205d2003c00d031a02aa001c06d001a0cfc001802e80030144a1594cf000e000200ac25d0001004e02280008023098c000400d8062) (q (ReplayFast.packedGroup 2 0x2149d0800f01220006006878b0002002c01a806d0a16144c34e8003000a00640358e1d009e014c09f8e4d25e61f043b58399058e09ac384877701110016006850b09de13c42898009000202340148145000e10e40088015000a07040134005801200340028512800f0034289850b09de002427881450052) (ReplayFast.packedGroup 0 0x12000404280490012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37875 : (runProg 6 (evenMask 217) (s37875,get4 s37875 0) p37875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h48 h54 h58 h61 h64 h76 h79 h84 h91 h96 h98 h107 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37875 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4227 u48 48) u112 112),Z7278,(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z5212 u91 91),Z7822,(R u65 Z847 65)⟩,⟨Z1820,(R Z5607 u96 96),Z1820,Z1820⟩,⟨(R Z2690 u20 20),Z6787,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4408,Z7460,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z5338,Z1044,Z1044⟩,⟨(R (R Z1974 u110 110) u118 118),Z5699,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 Z2924 128),Z6870,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4653 u48 48) u112 112),(R Z7603 u116 116),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),Z5416,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5787,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3318,Z6965,Z3318,Z3318⟩⟩,⟨⟨Z615,(R Z4963 u91 91),(R (R Z7739 u28 28) u116 116),Z615⟩,⟨Z1559,(R Z5496 u91 91),Z1559,Z1559⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),Z5859,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3632,Z7112,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4267,(R Z7322 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z892 84),(R Z5246 u96 96),Z7845,(R u84 Z892 84)⟩,⟨Z1836,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1836,Z1836⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6808 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z291,(R Z4452 u96 96),Z7495,Z291⟩,⟨Z1074,Z5360,Z1074,Z1074⟩,⟨(R u71 Z2012 71),(R Z5720 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨Z436,(R (R Z4671 u48 48) u112 112),(R Z7641 u116 116),Z436⟩,⟨(R u57 Z1250 57),(R (R (R Z5434 u91 91) u96 96) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,(R Z5808 u107 107),Z2207,Z2207⟩,⟨Z3375,(R Z6995 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z654,Z4997,(R Z7755 u28 28),Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5515 u96 96),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2550 121),Z6716,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3690,(R Z7178 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4302,Z7383,(R u1 Z41 1)⟩,⟨Z917,(R (R Z5285 u48 48) u112 112),Z917,Z917⟩,⟨Z1879,(R Z5651 u96 96),Z1879,Z1879⟩,⟨Z2852,(R Z6831 u98 98),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4527 u48 48) u112 112),(R Z7530 u28 28),(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),Z5381,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2055 u48 48),Z5743,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3079,Z6905,Z3079,Z3079⟩⟩,⟨⟨Z485,Z4724,Z7675,Z485⟩,⟨Z1328,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1328,Z1328⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z5826,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3445,Z7023,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R Z5026 u107 107),(R Z7773 u98 98),(R u7 Z707 7)⟩,⟨Z1713,Z5550,Z1713,Z1713⟩,⟨Z2613,Z6744,Z2613,Z2613⟩,⟨Z3854,Z7211,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4352 u91 91),Z7435,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),Z5310,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1920,(R Z5675 u107 107),Z1920,Z1920⟩,⟨Z2874,Z6853,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z337 7),(R Z4600 u107 107),(R Z7578 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R (R Z5399 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R (R Z5770 u48 48) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z3242 128),Z6931,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4942,Z7718,(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5476 u91 91) u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2339,(R (R Z5843 u48 48) u112 112),Z2339,Z2339⟩,⟨Z3519,Z7061,Z3519,Z3519⟩⟩,⟨⟨(R Z782 u48 48),Z5048,Z7791,(R Z782 u48 48)⟩,⟨Z1787,Z5578,Z1787,Z1787⟩,⟨(R Z2661 u116 116),Z6763,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R Z4096 u48 48) u112 112),(R Z7252 u28 28),(R (R Z4096 u48 48) u112 112),(R (R Z4096 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4240,Z7282,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5220 u91 91),Z7827,(R u65 Z856 65)⟩,⟨Z1824,(R Z5612 u96 96),Z1824,Z1824⟩,⟨Z2738,Z6793,Z2738,Z2738⟩⟩,⟨⟨Z265,Z4416,(R (R Z7466 u98 98) u116 116),Z265⟩,⟨Z1050,(R (R (R Z5345 u48 48) u96 96) u112 112),Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z5704,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6874,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4658 u48 48) u112 112),Z7615,(R u1 Z396 1)⟩,⟨Z1212,(R Z5420 u91 91),Z1212,Z1212⟩,⟨Z2166,(R Z5794 u107 107),Z2166,Z2166⟩,⟨Z3323,Z6975,Z3323,Z3323⟩⟩,⟨⟨Z625,(R Z4970 u107 107),(R (R Z7743 u28 28) u98 98),Z625⟩,⟨Z1574,(R Z5501 u91 91),Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z5863,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R Z7131 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4278 u107 107),(R Z7341 u116 116),(R u65 Z28 65)⟩,⟨Z899,Z5266,(R Z7851 u116 116),Z899⟩,⟨Z1851,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1851,Z1851⟩,⟨Z2826,Z6812,Z2826,Z2826⟩⟩,⟨⟨Z295,(R Z4468 u96 96),Z7508,Z295⟩,⟨Z1079,(R (R Z5366 u48 48) u112 112),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R (R Z5725 u48 48) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6892,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z450,Z4688,(R Z7651 u28 28),Z450⟩,⟨(R u121 Z1271 121),(R (R Z5438 u91 91) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2244,(R Z5813 u107 107),Z2244,Z2244⟩,⟨Z3382,(R (R Z6999 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5008,(R (R Z7761 u28 28) u116 116),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1659,Z5530,Z1659,Z1659⟩,⟨Z2563,Z6720,Z2563,Z2563⟩,⟨Z3753,Z7188,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4308,Z7400,(R u65 Z62 65)⟩,⟨Z943,(R (R Z5293 u48 48) u112 112),Z943,Z943⟩,⟨Z1897,Z5659,Z1897,Z1897⟩,⟨Z2856,Z6838,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z319 71),Z4544,Z7534,(R u71 Z319 71)⟩,⟨Z1129,(R Z5386 u107 107),Z1129,Z1129⟩,⟨Z2062,Z5748,Z2062,Z2062⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6913,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z489 u76 76),Z4921,(R Z7688 u28 28),(R Z489 u76 76)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5463 u91 91),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2294 u76 76) u112 112),Z5831,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3472,(R Z7032 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5036 u48 48) u112 112),Z7777,(R u7 Z716 7)⟩,⟨Z1723,(R Z5557 u107 107),Z1723,Z1723⟩,⟨Z2630,Z6750,Z2630,Z2630⟩,⟨Z4056,Z7221,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4368 u91 91),(R (R Z7445 u28 28) u98 98),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5315 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1924,(R (R Z5687 u48 48) u112 112),Z1924,Z1924⟩,⟨Z2878,(R Z6858 u98 98),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),(R Z4619 u107 107),(R Z7590 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z5403,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),Z5774,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z3246 128),Z6937,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u12 Z551 12),Z4948,Z7724,(R u12 Z551 12)⟩,⟨Z1484,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1484,Z1484⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5847 u48 48) u112 112),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3545,Z7070,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5053,Z7795,(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1791,Z5584,Z1791,Z1791⟩,⟨Z2665,Z6767,Z2665,Z2665⟩,⟨Z4112,(R Z7256 u28 28),Z4112,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4245,Z7295,(R u1 Z15 1)⟩,⟨Z873,Z5233,Z7833,Z873⟩,⟨Z1828,(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),Z1828,Z1828⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6797,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z270,(R Z4428 u96 96),Z7475,Z270⟩,⟨Z1056,(R Z5350 u96 96),Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z5709,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6879 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4663 u48 48) u112 112),Z7622,(R u65 Z418 65)⟩,⟨Z1224,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1224,Z1224⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z5798 u48 48) u107 107) u112 112),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3328,(R Z6980 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z644,Z4977,(R (R Z7747 u28 28) u98 98),Z644⟩,⟨Z1594,(R Z5506 u91 91),Z1594,Z1594⟩,⟨(R u57 Z2525 57),Z5868,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3651,Z7139,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4287 u48 48) u112 112),(R Z7356 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),Z5272,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1866 u98 98),(R Z5640 u96 96),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2831,Z6817,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4486 u48 48) u112 112),Z7516,(R u7 Z302 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5371,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2024,(R (R Z5734 u48 48) u112 112),Z2024,Z2024⟩,⟨(R u57 Z3032 57),Z6896,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4700,Z7656,(R u12 Z456 12)⟩,⟨Z1288,(R (R Z5445 u91 91) u107 107),Z1288,Z1288⟩,⟨(R u12 Z2251 12),(R (R Z5817 u48 48) u112 112),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3388,Z7003,Z3388,Z3388⟩⟩,⟨⟨Z680,Z5015,(R Z7765 u28 28),Z680⟩,⟨(R u1 Z1672 1),Z5541,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6727,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3794,Z7196,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4315 u91 91),Z7411,(R u65 Z67 65)⟩,⟨(R Z969 u91 91),(R (R Z5297 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1902,Z5666,Z1902,Z1902⟩,⟨Z2863,(R Z6843 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4562 u48 48) u112 112),Z7546,(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5391,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2075,Z5752,Z2075,Z2075⟩,⟨(R (R Z3121 u116 116) u122 122),Z6918,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z496 12),Z4931,(R Z7693 u28 28),(R u12 Z496 12)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5467 u91 91),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z5835,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3495,(R Z7043 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5040 u48 48) u112 112),Z7781,(R u7 Z723 7)⟩,⟨Z1730,(R (R Z5568 u48 48) u112 112),Z1730,Z1730⟩,⟨Z2651,(R Z6754 u28 28),Z2651,Z2651⟩,⟨Z4068,Z7232,Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z194,Z4384,(R Z7449 u28 28),Z194⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5319 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1937,(R (R Z5691 u48 48) u112 112),Z1937,Z1937⟩,⟨Z2897,(R Z6862 u98 98),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z361 71),Z4632,(R Z7594 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5407,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z5779,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3256,(R Z6944 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u12 Z559 12),(R Z4952 u91 91),(R Z7730 u116 116),(R u12 Z559 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5488 u48 48) u91 91) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2415,(R (R Z5851 u48 48) u112 112),Z2415,Z2415⟩,⟨Z3551,Z7076,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z817 1),Z5196,(R (R Z7801 u98 98) u116 116),(R u1 Z817 1)⟩,⟨Z1803,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1803,Z1803⟩,⟨Z2671,Z6772,Z2671,Z2671⟩,⟨Z4192,Z7261,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4255 u91 91),Z7303,(R u65 Z20 65)⟩,⟨Z884,(R (R (R Z5240 u48 48) u96 96) u112 112),(R Z7840 u116 116),Z884⟩,⟨Z1832,(R (R Z5624 u96 96) u107 107),Z1832,Z1832⟩,⟨Z2761,Z6803,Z2761,Z2761⟩⟩,⟨⟨Z287,(R (R (R Z4442 u48 48) u96 96) u112 112),Z7483,Z287⟩,⟨Z1067,(R (R Z5356 u48 48) u112 112),Z1067,Z1067⟩,⟨(R u7 Z1996 7),Z5715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4667 u48 48) u112 112),Z7631,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5429 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z5803 u107 107),Z2196,Z2196⟩,⟨Z3357,Z6988,Z3357,Z3357⟩⟩,⟨⟨Z650,(R Z4988 u96 96),(R Z7751 u28 28),Z650⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5510 u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u121 Z2542 121),Z5872,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3666,(R Z7161 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4296,Z7363,(R u1 Z36 1)⟩,⟨Z908,Z5276,Z908,Z908⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z5645 u96 96),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2847,Z6822,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z308 7),Z4498,(R Z7524 u28 28),(R u7 Z308 7)⟩,⟨Z1105,Z5377,Z1105,Z1105⟩,⟨Z2036,Z5738,Z2036,Z2036⟩,⟨(R u121 Z3046 121),Z6900,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,Z4712,(R Z7661 u98 98),Z473⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5450 u91 91),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u12 Z2258 12),(R (R Z5821 u48 48) u112 112),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3428,(R (R Z7014 u98 98) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5020,(R Z7769 u98 98),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z5545,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6735,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3821,Z7203,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4332 u91 91),(R Z7421 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),Z5304,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1909,Z5670,Z1909,Z1909⟩,⟨Z2868,(R Z6847 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4592 u107 107),(R Z7562 u116 116),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1146 7),Z5395,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u112 112),(R (R Z5761 u48 48) u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z6925,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z509,Z4936,Z7699,Z509⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z5472 u91 91),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R (R Z2321 u61 61) u173 173),(R (R Z5839 u48 48) u112 112),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3503,(R Z7051 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z769 12),Z5044,(R Z7785 u116 116),(R u12 Z769 12)⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨Z2657,Z6759,Z2657,Z2657⟩,⟨(R Z4088 u107 107),Z7244,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4396 u48 48) u112 112),Z7455,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1030,(R Z5325 u91 91),Z1030,Z1030⟩,⟨Z1954,Z5695,Z1954,Z1954⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6866,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z365 71),Z4647,Z7598,(R u71 Z365 71)⟩,⟨Z1191,Z5412,Z1191,Z1191⟩,⟨Z2136,Z5783,Z2136,Z2136⟩,⟨(R u128 (R u126 Z3292 126) 128),Z6955,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u140 140),(R (R (R Z4959 u48 48) u91 91) u112 112),(R Z7735 u28 28),(R (R (R u12 Z571 12) u28 28) u140 140)⟩,⟨(R Z1499 u125 125),(R (R (R Z5492 u48 48) u91 91) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2441,Z5855,Z2441,Z2441⟩,⟨Z3609,Z7089,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z828 1),Z5204,(R (R Z7813 u98 98) u116 116),(R u1 Z828 1)⟩,⟨(R Z1816 u107 107),(R Z5597 u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2678,(R Z6783 u28 28),Z2678,Z2678⟩,⟨Z4205,(R Z7268 u98 98),Z4205,Z4205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4228 u48 48) u112 112),Z7279,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z5214 u91 91),Z7823,(R u65 Z849 65)⟩,⟨Z1821,(R (R Z5608 u96 96) u107 107),Z1821,Z1821⟩,⟨(R Z2691 u20 20),Z6789,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z247,Z4409,(R Z7461 u98 98),Z247⟩,⟨Z1046,Z5339,Z1046,Z1046⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5700,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6871,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4654 u48 48) u112 112),Z7604,(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),Z5417,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5788,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3319,Z6968,Z3319,Z3319⟩⟩,⟨⟨Z620,(R Z4964 u91 91),(R Z7740 u28 28),Z620⟩,⟨Z1560,(R Z5497 u91 91),Z1560,Z1560⟩,⟨(R (R Z2453 u79 79) u107 107),Z5860,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3633,Z7113,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4272,Z7323,(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R (R Z5251 u48 48) u112 112),(R Z7846 u116 116),(R u84 Z894 84)⟩,⟨Z1837,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1837,Z1837⟩,⟨(R (R Z2770 u118 118) u125 125),Z6809,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z292,(R Z4456 u96 96),(R Z7502 u28 28),Z292⟩,⟨Z1075,Z5361,Z1075,Z1075⟩,⟨(R u71 Z2013 71),(R Z5722 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z6889,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z440,(R (R Z4672 u48 48) u112 112),(R Z7646 u28 28),Z440⟩,⟨Z1256,(R (R Z5435 u91 91) u96 96),Z1256,Z1256⟩,⟨Z2209,(R Z5809 u107 107),Z2209,Z2209⟩,⟨Z3376,(R Z6996 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z657,Z5000,(R (R Z7757 u28 28) u116 116),Z657⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5516 u96 96),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2551 121),Z6717,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3691,Z7179,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4303,(R Z7386 u116 116),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z5286,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,(R Z5652 u96 96),Z1893,Z1893⟩,⟨Z2853,Z6833,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4528 u48 48) u112 112),(R Z7531 u98 98),(R u7 Z316 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5382 u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2056 u48 48),Z5744,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6906,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z486,Z4727,(R Z7676 u116 116),Z486⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5459 u91 91),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z5827,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3446,Z7024,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R Z5027 u107 107),(R (R Z7774 u98 98) u116 116),(R u7 Z710 7)⟩,⟨Z1717,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1717,Z1717⟩,⟨Z2619,Z6745,Z2619,Z2619⟩,⟨Z3866,(R Z7217 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4359 u91 91),Z7438,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),Z5311,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1921,(R Z5678 u107 107),Z1921,Z1921⟩,⟨Z2875,Z6855,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z338 7),(R Z4602 u107 107),Z7582,(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R (R Z5400 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R (R Z5771 u48 48) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z3243 128),Z6933,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R Z4945 u48 48) u112 112),(R Z7721 u116 116),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5478 u91 91) u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5844 u48 48) u112 112),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3521,Z7062,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5049,(R Z7792 u116 116),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1788,Z5579,Z1788,Z1788⟩,⟨(R Z2662 u116 116),Z6764,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4100,(R Z7253 u28 28),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4241,Z7287,(R u1 Z11 1)⟩,⟨Z859,(R Z5221 u91 91),(R Z7828 u116 116),Z859⟩,⟨Z1825,(R Z5614 u96 96),Z1825,Z1825⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6794,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,Z4419,Z7468,Z267⟩,⟨Z1051,(R Z5346 u96 96),Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z5705,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6875,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4659 u48 48) u112 112),Z7618,(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R Z5421 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z5795 u107 107),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3325,Z6976,Z3325,Z3325⟩⟩,⟨⟨Z631,Z4971,(R (R Z7744 u28 28) u98 98),Z631⟩,⟨Z1577,(R Z5502 u91 91),Z1577,Z1577⟩,⟨(R u57 Z2515 57),Z5864,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,(R Z7132 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4284,Z7344,(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R Z5268 u107 107),(R Z7852 u116 116),(R u84 Z901 84)⟩,⟨Z1853,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1853,Z1853⟩,⟨Z2827,Z6813,Z2827,Z2827⟩⟩,⟨⟨Z296,Z4474,(R Z7510 u116 116),Z296⟩,⟨Z1082,Z5367,Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z5730,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),(R Z6893 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4691,(R Z7652 u98 98),(R u12 Z452 12)⟩,⟨(R u121 Z1279 121),(R (R Z5440 u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z5814 u107 107),Z2245,Z2245⟩,⟨Z3384,(R Z7000 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5009,(R Z7762 u28 28),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),Z5531,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2564,Z6722,Z2564,Z2564⟩,⟨Z3756,(R Z7192 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4309,(R Z7401 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z944 84),(R (R Z5294 u48 48) u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1898,Z5661,Z1898,Z1898⟩,⟨Z2857,(R Z6839 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z321 71),Z4552,Z7536,(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5387 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2068,Z5749,Z2068,Z2068⟩,⟨(R u128 Z3103 128),(R Z6915 u116 116),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4922 u91 91),(R Z7690 u28 28),(R Z490 u76 76)⟩,⟨Z1358,(R (R Z5464 u91 91) u107 107),Z1358,Z1358⟩,⟨Z2295,Z5832,Z2295,Z2295⟩,⟨Z3488,Z7035,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5037 u48 48) u112 112),Z7778,(R u7 Z719 7)⟩,⟨Z1724,(R Z5558 u107 107),Z1724,Z1724⟩,⟨Z2632,Z6751,Z2632,Z2632⟩,⟨Z4060,Z7223,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4372 u96 96),(R Z7446 u28 28),(R u84 Z183 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5316 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1925,(R (R Z5688 u48 48) u112 112),Z1925,Z1925⟩,⟨Z2884,(R Z6859 u98 98),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4622 u48 48) u112 112),(R Z7591 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5404,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2102 57),Z5775,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z3247 128),Z6939,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u12 Z553 12),Z4949,Z7727,(R u12 Z553 12)⟩,⟨Z1485,(R Z5485 u91 91),Z1485,Z1485⟩,⟨Z2401,(R (R Z5848 u48 48) u112 112),Z2401,Z2401⟩,⟨Z3546,(R Z7072 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z5054,(R Z7796 u116 116),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1792,Z5585,Z1792,Z1792⟩,⟨Z2667,Z6768,Z2667,Z2667⟩,⟨Z4114,Z7258,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4248,Z7298,(R u1 Z17 1)⟩,⟨Z881,Z5234,(R Z7835 u116 116),Z881⟩,⟨Z1829,(R (R Z5619 u96 96) u107 107),Z1829,Z1829⟩,⟨(R (R Z2745 u61 61) u181 181),Z6799,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨Z271,(R (R Z4435 u96 96) u107 107),Z7476,Z271⟩,⟨Z1058,(R Z5351 u96 96),Z1058,Z1058⟩,⟨(R u7 Z1992 7),(R (R Z5710 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z6881 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4664 u48 48) u112 112),Z7624,(R u65 Z421 65)⟩,⟨(R u84 Z1227 84),(R Z5425 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z5799 u48 48) u107 107) u112 112),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3351,Z6981,Z3351,Z3351⟩⟩,⟨⟨(R Z646 u79 79),Z4978,(R Z7748 u28 28),(R Z646 u79 79)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5507 u91 91),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u121 Z2535 121),Z5869,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z7147 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4288 u48 48) u112 112),(R Z7357 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5273,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z5641 u96 96),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2832,Z6818,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4487 u48 48) u112 112),Z7518,(R u7 Z305 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5373 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2030,(R (R Z5735 u48 48) u112 112),Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z6897,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,Z4704,Z7657,Z459⟩,⟨Z1296,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1296,Z1296⟩,⟨(R u12 Z2252 12),(R (R Z5818 u48 48) u112 112),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3390,Z7006,Z3390,Z3390⟩⟩,⟨⟨Z683,Z5016,(R (R Z7766 u28 28) u116 116),Z683⟩,⟨(R u1 Z1678 1),(R Z5542 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6728,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3799,Z7198,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4316 u91 91),(R Z7413 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),Z5298,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1903,Z5667,Z1903,Z1903⟩,⟨Z2864,(R Z6844 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4563 u48 48) u112 112),Z7552,(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z5392,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u112 112),(R (R (R Z5754 u48 48) u107 107) u112 112),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3211,Z6920,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z497 12),Z4933,(R (R Z7695 u28 28) u116 116),(R u12 Z497 12)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5468 u91 91),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z5836,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3498,Z7047,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5041 u48 48) u112 112),Z7782,(R u7 Z725 7)⟩,⟨Z1734,(R (R Z5569 u48 48) u112 112),Z1734,Z1734⟩,⟨Z2652,Z6755,Z2652,Z2652⟩,⟨(R Z4072 u96 96),(R Z7238 u28 28),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4387 u107 107),(R Z7450 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R (R Z5320 u48 48) u91 91) u112 112),Z1023,Z1023⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z5692 u48 48) u112 112),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6863,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z362 71),Z4636,(R (R Z7595 u28 28) u116 116),(R u71 Z362 71)⟩,⟨Z1177,Z5409,Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z5780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,(R Z6949 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4953 u91 91) u96 96),Z7731,(R u12 Z561 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5489 u48 48) u91 91) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2417,(R (R Z5852 u48 48) u112 112),Z2417,Z2417⟩,⟨Z3559,Z7078,Z3559,Z3559⟩⟩,⟨⟨(R u1 Z819 1),Z5198,(R Z7808 u98 98),(R u1 Z819 1)⟩,⟨(R Z1813 u107 107),(R Z5592 u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2672,Z6773,Z2672,Z2672⟩,⟨(R Z4196 u91 91),Z7262,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4260,Z7308,(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z5242 u96 96),(R Z7842 u116 116),(R Z885 u20 20)⟩,⟨Z1833,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1833,Z1833⟩,⟨Z2764,Z6805,Z2764,Z2764⟩⟩,⟨⟨Z288,(R (R (R Z4443 u48 48) u96 96) u112 112),(R Z7484 u116 116),Z288⟩,⟨Z1070,Z5357,Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z5716,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4668 u48 48) u112 112),Z7634,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5431 u91 91) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z5805 u107 107),Z2198,Z2198⟩,⟨Z3359,(R Z6990 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z651 u79 79),(R Z4989 u96 96),(R (R Z7752 u28 28) u116 116),(R Z651 u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5511 u96 96),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u121 Z2544 121),Z6713,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3668,Z7162,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4298,Z7364,(R u1 Z38 1)⟩,⟨Z909,(R Z5277 u107 107),Z909,Z909⟩,⟨Z1871,(R Z5646 u96 96),Z1871,Z1871⟩,⟨Z2848,Z6823,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z309 7),Z4510,(R Z7525 u28 28),(R u7 Z309 7)⟩,⟨Z1108,Z5378,Z1108,Z1108⟩,⟨Z2042,Z5739,Z2042,Z2042⟩,⟨(R u121 Z3055 121),Z6901,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z476,Z4716,Z7667,Z476⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5451 u91 91),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u12 Z2262 12),(R (R Z5822 u48 48) u112 112),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3430,Z7016,Z3430,Z3430⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5022 u48 48) u107 107) u112 112),(R Z7770 u98 98),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z5546,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),(R Z6738 u28 28),(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,⟨Z3823,Z7204,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4342 u48 48) u91 91) u112 112),Z7425,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),Z5305,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1911,Z5671,Z1911,Z1911⟩,⟨Z2869,Z6849,Z2869,Z2869⟩⟩,⟨⟨Z334,(R (R (R Z4594 u48 48) u107 107) u112 112),(R Z7568 u28 28),Z334⟩,⟨(R u7 Z1148 7),Z5396,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u112 112),Z5762,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6926,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z512,(R Z4937 u91 91),Z7701,Z512⟩,⟨Z1447,(R (R Z5473 u91 91) u107 107),Z1447,Z1447⟩,⟨Z2332,(R (R Z5840 u48 48) u112 112),Z2332,Z2332⟩,⟨Z3505,Z7053,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z770 12),Z5045,Z7787,(R u12 Z770 12)⟩,⟨Z1773,Z5574,Z1773,Z1773⟩,⟨Z2658,Z6760,Z2658,Z2658⟩,⟨Z4092,(R Z7248 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4399,Z7456,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5326 u91 91),Z1032,Z1032⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5696,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u128 Z2912 128),(R Z6867 u116 116),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4648,Z7599,(R u71 Z366 71)⟩,⟨Z1196,Z5413,Z1196,Z1196⟩,⟨Z2140,Z5784,Z2140,Z2140⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z6957 u116 116),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z599,(R Z4960 u91 91),(R Z7736 u28 28),Z599⟩,⟨Z1553,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z5856,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3610,Z7090,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),Z5207,Z7818,(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z5598 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2680,Z6784,Z2680,Z2680⟩,⟨(R Z4220 u107 107),(R (R Z7270 u98 98) u116 116),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4231,Z7280,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5215 u48 48) u91 91) u112 112),Z7824,(R u65 Z851 65)⟩,⟨Z1822,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1822,Z1822⟩,⟨Z2719,Z6790,Z2719,Z2719⟩⟩,⟨⟨Z261,Z4411,(R Z7462 u98 98),Z261⟩,⟨Z1047,(R Z5340 u96 96),Z1047,Z1047⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5701,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R Z6872 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R (R Z4655 u48 48) u112 112),(R Z7606 u98 98),Z387⟩,⟨(R Z1207 u20 20),(R (R Z5418 u91 91) u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z5789 u48 48) u107 107) u112 112),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3321,(R Z6972 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z621,(R Z4965 u91 91),(R (R Z7741 u28 28) u98 98),Z621⟩,⟨Z1563,(R Z5498 u91 91),Z1563,Z1563⟩,⟨Z2507,Z5861,Z2507,Z2507⟩,⟨Z3641,Z7122,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4274,Z7326,(R u65 Z26 65)⟩,⟨Z895,Z5257,Z7847,Z895⟩,⟨Z1838,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1838,Z1838⟩,⟨(R Z2771 u125 125),(R Z6810 u98 98),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z293,(R Z4460 u96 96),Z7503,Z293⟩,⟨Z1076,Z5362,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5723 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6890,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z443 12),Z4676,(R Z7647 u28 28),(R u12 Z443 12)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5436 u48 48) u91 91) u96 96) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2213 u171 171),(R Z5811 u107 107),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3378,(R Z6997 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z663,Z5001,(R Z7759 u28 28),Z663⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5518 u96 96),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2556,Z6718,Z2556,Z2556⟩,⟨Z3692,Z7182,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4304,(R Z7393 u116 116),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z5290,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z5655,Z1894,Z1894⟩,⟨Z2854,Z6835,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z317 7),Z4532,Z7532,(R u7 Z317 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5383 u48 48) u107 107) u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2057,Z5745,Z2057,Z2057⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6908,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z487 u76 76),Z4728,Z7677,(R Z487 u76 76)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5461 u91 91),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5829,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3447,(R Z7025 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5029 u48 48) u112 112),(R Z7775 u98 98),(R u7 Z713 7)⟩,⟨Z1718,(R Z5553 u107 107),Z1718,Z1718⟩,⟨Z2620,(R Z6746 u116 116),Z2620,Z2620⟩,⟨Z3868,Z7218,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,(R Z4360 u91 91),Z7440,Z141⟩,⟨(R u84 Z1013 84),Z5312,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1922,(R (R Z5680 u48 48) u112 112),Z1922,Z1922⟩,⟨Z2876,(R Z6856 u98 98),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z339 7),(R Z4604 u107 107),(R Z7588 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R (R Z5401 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R (R Z5772 u48 48) u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z3244 128),Z6934,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u12 Z547 12),Z4946,Z7722,(R u12 Z547 12)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5479 u91 91) u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5845 u48 48) u112 112),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3522,Z7064,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5051,Z7793,(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1789,Z5580,Z1789,Z1789⟩,⟨(R Z2663 u116 116),Z6765,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4104,(R Z7254 u28 28),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4243,(R Z7288 u116 116),(R u1 Z13 1)⟩,⟨Z864,(R Z5222 u96 96),(R Z7830 u116 116),Z864⟩,⟨Z1826,(R Z5615 u96 96),Z1826,Z1826⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6795,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z268,Z4420,(R Z7472 u116 116),Z268⟩,⟨Z1053,(R Z5347 u96 96),Z1053,Z1053⟩,⟨(R u7 Z1986 7),Z5706,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z6876 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4660 u48 48) u112 112),Z7619,(R u1 Z405 1)⟩,⟨(R u84 Z1220 84),(R (R Z5422 u91 91) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5796 u48 48) u107 107) u112 112),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3326,Z6978,Z3326,Z3326⟩⟩,⟨⟨Z632,(R (R Z4972 u48 48) u112 112),(R (R Z7745 u28 28) u98 98),Z632⟩,⟨Z1578,(R Z5504 u91 91),Z1578,Z1578⟩,⟨(R u57 Z2518 57),Z5866,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z7134 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4285 u48 48) u112 112),Z7347,(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R (R Z5270 u48 48) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1862,(R Z5638 u96 96),Z1862,Z1862⟩,⟨Z2829,Z6815,Z2829,Z2829⟩⟩,⟨⟨Z297,Z4484,(R Z7512 u28 28),Z297⟩,⟨Z1088,Z5369,Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R (R Z5732 u48 48) u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),Z6894,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4692,Z7653,(R u12 Z453 12)⟩,⟨(R u121 Z1280 121),(R (R Z5441 u91 91) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2246 12),(R Z5815 u107 107),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3385,(R Z7001 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5010,(R Z7763 u28 28),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),Z5532,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6724,Z2576,Z2576⟩,⟨Z3757,Z7193,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4310,Z7405,(R u65 Z64 65)⟩,⟨(R u84 Z947 84),(R (R Z5295 u48 48) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1899,(R Z5663 u107 107),Z1899,Z1899⟩,⟨Z2858,(R Z6841 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z322 71),(R Z4556 u107 107),(R Z7537 u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5388 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2069,Z5750,Z2069,Z2069⟩,⟨(R u128 Z3104 128),Z6916,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z491,Z4927,(R Z7691 u28 28),Z491⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5465 u91 91),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2310,Z5833,Z2310,Z2310⟩,⟨Z3489,Z7040,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5038 u48 48) u112 112),Z7779,(R u7 Z720 7)⟩,⟨Z1726,(R (R Z5566 u48 48) u112 112),Z1726,Z1726⟩,⟨(R Z2634 u179 179),Z6752,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨(R Z4062 u91 91),Z7224,(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4374,(R Z7447 u28 28),(R u84 Z186 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5317 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1928,(R (R Z5689 u48 48) u112 112),Z1928,Z1928⟩,⟨Z2885,(R Z6860 u98 98),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4623 u48 48) u112 112),(R Z7592 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5405,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z5777,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3254,Z6940,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z555 12),Z4950,(R Z7728 u116 116),(R u12 Z555 12)⟩,⟨Z1487,(R Z5486 u91 91),Z1487,Z1487⟩,⟨Z2412,(R (R Z5849 u48 48) u112 112),Z2412,Z2412⟩,⟨Z3547,Z7073,Z3547,Z3547⟩⟩,⟨⟨Z811,Z5055,(R Z7798 u98 98),Z811⟩,⟨Z1794,Z5586,Z1794,Z1794⟩,⟨Z2668,(R Z6769 u28 28),Z2668,Z2668⟩,⟨Z4116,Z7259,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4251,Z7300,(R u1 Z18 1)⟩,⟨Z882,(R Z5235 u96 96),Z7836,Z882⟩,⟨Z1830,(R (R Z5622 u96 96) u107 107),Z1830,Z1830⟩,⟨Z2757,Z6800,Z2757,Z2757⟩⟩,⟨⟨Z285,(R (R Z4436 u96 96) u107 107),(R Z7477 u116 116),Z285⟩,⟨Z1060,Z5353,Z1060,Z1060⟩,⟨(R u7 Z1993 7),Z5711,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6882,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4665 u48 48) u112 112),(R Z7628 u116 116),(R u65 Z422 65)⟩,⟨(R Z1232 u96 96),(R Z5426 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2194,(R (R (R Z5800 u48 48) u107 107) u112 112),Z2194,Z2194⟩,⟨Z3352,Z6983,Z3352,Z3352⟩⟩,⟨⟨(R Z647 u79 79),(R Z4981 u96 96),(R Z7749 u28 28),(R Z647 u79 79)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5508 u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u121 Z2538 121),Z5870,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3663,Z7152,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4291,(R Z7358 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),Z5274,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z5642 u96 96),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2836,(R Z6819 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4488 u48 48) u112 112),(R Z7520 u116 116),(R u7 Z306 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5375 u48 48) u112 112),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2031,(R (R Z5736 u48 48) u112 112),Z2031,Z2031⟩,⟨(R u57 Z3034 57),Z6898,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z460,Z4706,(R Z7658 u116 116),Z460⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5448 u91 91),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,(R (R Z5819 u48 48) u112 112),Z2256,Z2256⟩,⟨Z3425,(R Z7007 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z689,Z5017,(R Z7767 u28 28),Z689⟩,⟨(R u65 Z1698 65),Z5543,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6730,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3800,Z7199,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4320 u91 91) u96 96),Z7417,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),Z5300,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1905,Z5668,Z1905,Z1905⟩,⟨Z2865,(R Z6845 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z329 71),Z4582,Z7553,(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5393,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u112 112),(R Z5759 u107 107),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3228,Z6921,Z3228,Z3228⟩⟩,⟨⟨(R u12 Z499 12),Z4934,(R Z7696 u28 28),(R u12 Z499 12)⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z5470 u91 91),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z5837,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3500,Z7049,Z3500,Z3500⟩⟩,⟨⟨Z758,Z5042,Z7783,Z758⟩,⟨Z1735,(R (R Z5570 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2655,(R Z6756 u98 98),Z2655,Z2655⟩,⟨Z4080,Z7239,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4388 u107 107),(R (R Z7451 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R Z5321 u91 91),Z1025,Z1025⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5693,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6864,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z363 71),Z4640,(R Z7596 u28 28),(R u71 Z363 71)⟩,⟨Z1182,Z5410,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5781,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3263 u125 125),Z6950,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4955 u91 91),(R (R Z7733 u28 28) u98 98),(R u12 Z564 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5490 u48 48) u91 91) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2425 u48 48),Z5853,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3606,Z7079,Z3606,Z3606⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5201 u48 48) u112 112),(R Z7809 u98 98),(R u1 Z821 1)⟩,⟨Z1814,(R Z5593 u96 96),Z1814,Z1814⟩,⟨Z2674,Z6776,Z2674,Z2674⟩,⟨Z4200,(R Z7263 u116 116),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4265,Z7309,(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R Z5244 u96 96),Z7843,(R Z887 u20 20)⟩,⟨Z1834,(R Z5629 u96 96),Z1834,Z1834⟩,⟨(R (R Z2766 u118 118) u125 125),Z6806,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z289,(R (R (R Z4444 u48 48) u96 96) u112 112),(R Z7491 u28 28),Z289⟩,⟨Z1072,Z5358,Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R Z5717 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6886,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4669 u48 48) u112 112),Z7637,(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R (R Z5432 u91 91) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2204,(R Z5806 u107 107),Z2204,Z2204⟩,⟨Z3372,(R Z6992 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z652,(R Z4990 u96 96),(R Z7753 u28 28),Z652⟩,⟨Z1614,(R (R Z5512 u96 96) u107 107),Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z6714,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z7168 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4300,Z7367,(R u1 Z39 1)⟩,⟨Z910,(R (R (R Z5278 u48 48) u107 107) u112 112),Z910,Z910⟩,⟨Z1876,(R Z5648 u96 96),Z1876,Z1876⟩,⟨Z2850,Z6826,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z310 7),Z4524,(R Z7526 u28 28),(R u7 Z310 7)⟩,⟨Z1114,Z5379,Z1114,Z1114⟩,⟨(R Z2052 u48 48),Z5740,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6902,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z483,Z4719,Z7673,Z483⟩,⟨Z1317,(R Z5453 u91 91),Z1317,Z1317⟩,⟨Z2282,Z5823,Z2282,Z2282⟩,⟨Z3441,Z7019,Z3441,Z3441⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5023 u107 107),(R Z7771 u98 98),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z5548,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6741,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3824,(R Z7205 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4343 u48 48) u91 91) u112 112),Z7428,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),Z5306,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1914,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1914,Z1914⟩,⟨Z2872,Z6850,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4595 u48 48) u107 107) u112 112),Z7569,(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R (R Z5397 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u112 112),(R (R Z5768 u48 48) u112 112),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6928,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z519,Z4940,(R Z7706 u98 98),Z519⟩,⟨Z1461,(R (R (R (R Z5474 u48 48) u91 91) u107 107) u112 112),Z1461,Z1461⟩,⟨Z2334,(R (R Z5841 u48 48) u112 112),Z2334,Z2334⟩,⟨Z3506,Z7056,Z3506,Z3506⟩⟩,⟨⟨Z772,Z5046,Z7788,Z772⟩,⟨Z1776,Z5575,Z1776,Z1776⟩,⟨Z2659,Z6761,Z2659,Z2659⟩,⟨(R (R Z4094 u48 48) u112 112),(R Z7250 u28 28),(R (R Z4094 u48 48) u112 112),(R (R Z4094 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4400,Z7457,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,(R (R Z5333 u48 48) u112 112),Z1038,Z1038⟩,⟨(R (R Z1972 u98 98) u110 110),Z5697,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u128 Z2913 128),Z6868,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4650 u48 48) u112 112),Z7601,(R u71 Z367 71)⟩,⟨Z1197,Z5414,Z1197,Z1197⟩,⟨Z2145,Z5785,Z2145,Z2145⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),(R Z6961 u28 28),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨Z606,(R Z4961 u91 91),(R Z7737 u28 28),Z606⟩,⟨Z1554,(R Z5494 u91 91),Z1554,Z1554⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z5857,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3611,(R Z7097 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),(R Z5208 u91 91),Z7819,(R u65 Z843 65)⟩,⟨Z1818,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1818,Z1818⟩,⟨Z2683,(R Z6785 u98 98),Z2683,Z2683⟩,⟨Z4224,Z7272,Z4224,Z4224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4236,(R Z7281 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5219 u91 91),(R Z7825 u116 116),(R u65 Z854 65)⟩,⟨Z1823,(R Z5611 u96 96),Z1823,Z1823⟩,⟨Z2735,(R Z6791 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z262,Z4412,(R Z7464 u98 98),Z262⟩,⟨Z1049,(R Z5342 u96 96),Z1049,Z1049⟩,⟨Z1977,Z5702,Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6873,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4656 u48 48) u112 112),Z7612,(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),(R Z5419 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z5791 u107 107),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3322,Z6973,Z3322,Z3322⟩⟩,⟨⟨Z623,(R Z4966 u96 96),(R (R Z7742 u28 28) u98 98),Z623⟩,⟨Z1566,(R Z5500 u91 91),Z1566,Z1566⟩,⟨(R u57 Z2509 57),Z5862,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7128 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4276,Z7337,(R u65 Z27 65)⟩,⟨Z897,(R (R Z5261 u48 48) u112 112),(R Z7849 u116 116),Z897⟩,⟨Z1849,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1849,Z1849⟩,⟨Z2825,Z6811,Z2825,Z2825⟩⟩,⟨⟨Z294,(R Z4464 u96 96),Z7506,Z294⟩,⟨Z1077,Z5363,Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5724 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R Z6891 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z446,Z4683,(R Z7648 u28 28),Z446⟩,⟨(R u121 Z1270 121),(R (R Z5437 u91 91) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z5812 u107 107),Z2242,Z2242⟩,⟨Z3380,(R Z6998 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5006,(R Z7760 u28 28),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5519 u96 96),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,Z6719,Z2560,Z2560⟩,⟨Z3696,Z7185,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4306,Z7398,(R u1 Z45 1)⟩,⟨(R Z942 u20 20),(R (R Z5292 u48 48) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1895,(R (R Z5656 u48 48) u112 112),Z1895,Z1895⟩,⟨Z2855,Z6836,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z318 71),Z4540,Z7533,(R u71 Z318 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5384 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2059,Z5746,Z2059,Z2059⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6911,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z488 u76 76),Z4732,(R Z7683 u116 116),(R Z488 u76 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5462 u91 91),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z5830,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3449,Z7026,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z714 7),Z5033,Z7776,(R u7 Z714 7)⟩,⟨Z1720,(R Z5556 u107 107),Z1720,Z1720⟩,⟨Z2623,Z6748,Z2623,Z2623⟩,⟨Z3966,Z7220,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4364 u91 91),(R Z7444 u28 28),(R u12 Z152 12)⟩,⟨(R u84 Z1017 84),(R Z5313 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1923,Z5681,Z1923,Z1923⟩,⟨Z2877,(R Z6857 u98 98),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z340 7),(R Z4616 u107 107),(R (R Z7589 u28 28) u98 98),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R Z5402 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R (R Z5773 u48 48) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z3245 128),(R Z6936 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u12 Z548 12),Z4947,Z7723,(R u12 Z548 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5480 u91 91) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5846 u48 48) u112 112),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3524,Z7069,Z3524,Z3524⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z5052,(R Z7794 u116 116),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1790,Z5582,Z1790,Z1790⟩,⟨(R Z2664 u116 116),Z6766,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4108,(R (R Z7255 u28 28) u116 116),Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4244,Z7291,(R u1 Z14 1)⟩,⟨Z869,(R Z5226 u107 107),Z7831,Z869⟩,⟨Z1827,(R Z5616 u96 96),Z1827,Z1827⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6796 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z269,(R Z4422 u96 96),Z7474,Z269⟩,⟨Z1054,(R Z5349 u96 96),Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R Z5708 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4662 u48 48) u112 112),(R Z7621 u116 116),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),(R Z5423 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R (R Z5797 u48 48) u107 107) u112 112),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3327,Z6979,Z3327,Z3327⟩⟩,⟨⟨Z635,Z4976,(R (R (R Z7746 u28 28) u98 98) u116 116),Z635⟩,⟨Z1579,(R Z5505 u91 91),Z1579,Z1579⟩,⟨(R u57 Z2524 57),Z5867,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3649,(R Z7136 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4286 u48 48) u112 112),(R (R Z7354 u28 28) u98 98),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5271,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z5639 u96 96),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2830,(R Z6816 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z298,(R (R Z4485 u48 48) u112 112),Z7513,Z298⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5370,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),(R (R Z5733 u48 48) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z6895,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z454 12),Z4696,Z7654,(R u12 Z454 12)⟩,⟨(R Z1282 u91 91),(R Z5444 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2250,(R Z5816 u107 107),Z2250,Z2250⟩,⟨Z3386,Z7002,Z3386,Z3386⟩⟩,⟨⟨Z679,(R (R Z5014 u48 48) u112 112),(R (R Z7764 u28 28) u116 116),Z679⟩,⟨(R u1 Z1668 1),Z5540,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6725,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3793,Z7195,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4311,Z7407,(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R (R Z5296 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1900,(R (R Z5665 u48 48) u112 112),Z1900,Z1900⟩,⟨Z2862,(R Z6842 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4561 u48 48) u112 112),Z7538,(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R Z5390 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2072,Z5751,Z2072,Z2072⟩,⟨(R u128 Z3116 128),Z6917,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4930 u48 48) u112 112),(R Z7692 u28 28),(R Z492 u76 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R (R Z5466 u48 48) u91 91) u112 112),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2313,Z5834,Z2313,Z2313⟩,⟨Z3491,Z7041,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5039 u48 48) u112 112),(R Z7780 u116 116),(R u7 Z722 7)⟩,⟨Z1729,(R (R Z5567 u48 48) u112 112),Z1729,Z1729⟩,⟨(R Z2635 u179 179),Z6753,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨(R Z4064 u91 91),Z7227,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4380,(R Z7448 u28 28),(R Z189 u76 76)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5318 u91 91) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1931,(R (R Z5690 u48 48) u112 112),Z1931,Z1931⟩,⟨Z2888,(R (R Z6861 u98 98) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4624 u48 48) u112 112),(R Z7593 u28 28),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5406,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5778,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3255,Z6942,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z557 12),Z4951,Z7729,(R u12 Z557 12)⟩,⟨Z1490,(R Z5487 u91 91),Z1490,Z1490⟩,⟨Z2413,(R (R Z5850 u48 48) u112 112),Z2413,Z2413⟩,⟨Z3550,Z7075,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),Z5056,(R Z7799 u98 98),(R u1 Z814 1)⟩,⟨Z1797,(R Z5588 u96 96),Z1797,Z1797⟩,⟨Z2669,Z6770,Z2669,Z2669⟩,⟨Z4120,Z7260,Z4120,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4252,Z7301,(R u65 Z19 65)⟩,⟨Z883,(R Z5237 u96 96),(R Z7838 u116 116),Z883⟩,⟨Z1831,(R (R Z5623 u96 96) u107 107),Z1831,Z1831⟩,⟨Z2758,Z6802,Z2758,Z2758⟩⟩,⟨⟨Z286,(R Z4440 u96 96),Z7478,Z286⟩,⟨Z1064,(R Z5354 u107 107),Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z5713,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z6883 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4666 u48 48) u112 112),(R Z7630 u116 116),(R u65 Z424 65)⟩,⟨Z1235,(R Z5428 u91 91),Z1235,Z1235⟩,⟨Z2195,(R (R (R Z5801 u48 48) u107 107) u112 112),Z2195,Z2195⟩,⟨Z3353,Z6986,Z3353,Z3353⟩⟩,⟨⟨(R Z649 u79 79),(R (R (R Z4984 u48 48) u96 96) u112 112),(R Z7750 u28 28),(R Z649 u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5509 u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 Z2541 121),Z5871,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,Z7158,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,Z4292,(R Z7359 u28 28),Z35⟩,⟨Z907,Z5275,Z907,Z907⟩,⟨(R Z1869 u116 116),(R Z5644 u96 96),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2839,Z6820,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z307 7),Z4494,(R Z7522 u28 28),(R u7 Z307 7)⟩,⟨Z1103,Z5376,Z1103,Z1103⟩,⟨Z2033,(R (R Z5737 u48 48) u112 112),Z2033,Z2033⟩,⟨(R u121 Z3045 121),(R Z6899 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z472,Z4708,Z7659,Z472⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5449 u91 91),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u12 Z2257 12),(R (R Z5820 u48 48) u112 112),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3427,(R Z7010 u98 98),Z3427,Z3427⟩⟩,⟨⟨(R Z700 u110 110),Z5019,(R (R Z7768 u28 28) u116 116),(R Z700 u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z5544 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),Z6733,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,⟨Z3818,(R Z7200 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4330 u91 91),Z7420,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),Z5301,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1908,Z5669,Z1908,Z1908⟩,⟨Z2866,(R (R Z6846 u28 28) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z332 71),Z4587,(R Z7555 u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5394,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2079,(R Z5760 u107 107),Z2079,Z2079⟩,⟨Z3231,Z6923,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z503 12),Z4935,Z7698,(R u12 Z503 12)⟩,⟨(R u84 Z1435 84),(R Z5471 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z5838 u48 48) u112 112),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3501,Z7050,Z3501,Z3501⟩⟩,⟨⟨Z761,Z5043,Z7784,Z761⟩,⟨Z1736,(R (R Z5571 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2656,Z6758,Z2656,Z2656⟩,⟨Z4084,Z7242,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4392,Z7454,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1028,(R Z5322 u91 91),Z1028,Z1028⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5694,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6865,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z364 71),Z4644,(R Z7597 u98 98),(R u71 Z364 71)⟩,⟨Z1184,Z5411,Z1184,Z1184⟩,⟨(R Z2131 u107 107),Z5782,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z6953,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R Z4956 u91 91),(R Z7734 u28 28),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5491 u48 48) u91 91) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2427,Z5854,Z2427,Z2427⟩,⟨Z3608,(R Z7080 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z823 1),Z5203,(R (R Z7810 u98 98) u116 116),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),(R Z5594 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2677,Z6779,Z2677,Z2677⟩,⟨(R Z4204 u96 96),(R Z7266 u98 98),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4266,Z7314,(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R Z5245 u96 96),(R Z7844 u116 116),(R u84 Z891 84)⟩,⟨Z1835,(R Z5630 u96 96),Z1835,Z1835⟩,⟨(R (R Z2767 u118 118) u125 125),Z6807,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z290,(R Z4448 u96 96),Z7492,Z290⟩,⟨Z1073,Z5359,Z1073,Z1073⟩,⟨(R u71 Z2010 71),(R (R (R Z5718 u48 48) u107 107) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6887,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4670 u48 48) u112 112),Z7639,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R Z5433 u91 91) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2206,(R Z5807 u107 107),Z2206,Z2206⟩,⟨Z3373,(R (R Z6993 u28 28) u98 98),Z3373,Z3373⟩⟩,⟨⟨Z653,(R (R Z4995 u48 48) u112 112),(R Z7754 u28 28),Z653⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z5514 u48 48) u96 96) u112 112),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u121 Z2548 121),Z6715,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z7173,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4301,Z7377,(R u1 Z40 1)⟩,⟨Z915,(R Z5283 u107 107),Z915,Z915⟩,⟨Z1877,(R Z5650 u96 96),Z1877,Z1877⟩,⟨Z2851,Z6830,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4526 u48 48) u112 112),(R Z7528 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5380,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2053,Z5741,Z2053,Z2053⟩,⟨Z3071,Z6903,Z3071,Z3071⟩⟩,⟨⟨Z484,Z4720,Z7674,Z484⟩,⟨Z1322,(R Z5454 u91 91),Z1322,Z1322⟩,⟨(R (R Z2289 u107 107) u112 112),Z5825,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3443,Z7021,Z3443,Z3443⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5025 u107 107),(R Z7772 u98 98),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1706 u98 98),Z5549,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z6742,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,⟨Z3825,Z7209,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4350 u91 91),(R Z7432 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1007 84),Z5308,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,(R Z5674 u107 107),Z1919,Z1919⟩,⟨Z2873,Z6852,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4596 u48 48) u107 107) u112 112),Z7572,(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R (R Z5398 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R (R Z5769 u48 48) u112 112),Z2083,Z2083⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z6929,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4941,Z7712,(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1464,(R (R Z5475 u91 91) u107 107),Z1464,Z1464⟩,⟨Z2336,(R (R Z5842 u48 48) u112 112),Z2336,Z2336⟩,⟨Z3517,Z7059,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z775 12),Z5047,(R Z7789 u116 116),(R u12 Z775 12)⟩,⟨Z1777,Z5576,Z1777,Z1777⟩,⟨(R Z2660 u116 116),(R Z6762 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R (R Z4095 u48 48) u112 112),(R Z7251 u28 28),(R (R Z4095 u48 48) u112 112),(R (R Z4095 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4404,(R Z7459 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,Z5337,Z1041,Z1041⟩,⟨(R (R Z1973 u98 98) u118 118),Z5698,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2914,Z6869,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4652 u48 48) u112 112),Z7602,(R u71 Z368 71)⟩,⟨Z1202,Z5415,Z1202,Z1202⟩,⟨Z2151,Z5786,Z2151,Z2151⟩,⟨Z3317,Z6962,Z3317,Z3317⟩⟩,⟨⟨Z609,(R Z4962 u91 91),(R Z7738 u28 28),Z609⟩,⟨Z1557,(R Z5495 u91 91),Z1557,Z1557⟩,⟨(R (R Z2451 u79 79) u112 112),Z5858,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3613,Z7101,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5209 u91 91) u96 96),(R Z7821 u116 116),(R u65 Z845 65)⟩,⟨Z1819,(R Z5606 u96 96),Z1819,Z1819⟩,⟨(R Z2689 u20 20),Z6786,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R (R Z4226 u48 48) u112 112),(R Z7276 u116 116),(R (R Z4226 u48 48) u112 112),(R (R Z4226 u48 48) u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37875 ok37875)
