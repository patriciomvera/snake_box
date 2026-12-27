import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s11426 : Store4 := (node (node (node (node (node (lf 286725) (lf 35738356244535) (lf 9060679720) (lf 101165136543766)) (node (lf 1433759) (lf 13893198023) (lf 100059182432296) (lf 7674638258362913259556)) (node (lf 1826975) (lf 53332690018385) (lf 105561572507700) (lf 1826975)) (node (lf 7449600047) (lf 3522841) (lf 117656200593492) (lf 7449600047))) (node (node (lf 1597603) (lf 12953526449) (lf 105561572507659) (lf 114360215797796)) (node (lf 1204243) (lf 15101206673) (lf 112158239719464) (lf 1204243)) (node (lf 123158188507280) (lf 1654954) (lf 8053882932) (lf 123158188507280)) (node (lf 12953460911) (lf 3506485) (lf 117656200724566) (lf 12953460911))) (node (node (lf 13221666949) (lf 1712327) (lf 8456699915) (lf 107763951239216)) (node (lf 5838725143) (lf 122609976533143) (lf 8053899304) (lf 5838725143)) (node (lf 88858040197222780681601030) (lf 8523817079) (lf 100064014827574) (lf 88858040197222780681601030)) (node (lf 101717107859607) (lf 3293521) (lf 8456700006) (lf 101717107859607))) (node (node (lf 1155211) (lf 44535388921869) (lf 918820094346887196) (lf 118760007204926)) (node (lf 711654513434574986) (lf 8120967257) (lf 94566456393772) (lf 711654513434574986)) (node (lf 1417261) (lf 3162371) (lf 105561572720704) (lf 1417261)) (node (lf 66524279119913) (lf 3359079) (lf 122054918258696) (lf 66524279119913)))) (node (node (node (lf 1106053) (lf 106115691405495) (lf 9328820276) (lf 114359276273686)) (node (lf 1187857) (lf 16040714439) (lf 8053489704) (lf 1187857)) (node (lf 12819095703) (lf 123709958062288) (lf 123151745450036) (lf 12819095703)) (node (lf 16040468655) (lf 3522845) (lf 123153758814292) (lf 16040468655))) (node (node (lf 2483101701) (lf 13624729795) (lf 9060728916) (lf 101166210285606)) (node (lf 1220629) (lf 6107603027) (lf 8053751848) (lf 1220629)) (node (lf 11476967587) (lf 1958063) (lf 8456699956) (lf 11476967587)) (node (lf 12953460881) (lf 3350935) (lf 123153758814298) (lf 12953460881))) (node (node (lf 319495) (lf 1777861) (lf 85768618180636) (lf 118759067680816)) (node (lf 963857191810515078) (lf 999917878962077846) (lf 963864884029063212) (lf 963857191810515078)) (node (lf 100066766635142) (lf 8523800663) (lf 102262635135034) (lf 100066766635142)) (node (lf 104465886920854) (lf 3473749) (lf 84671522357256) (lf 104465886920854))) (node (node (lf 42334217805837) (lf 112713499443340) (lf 85770363371548) (lf 118760409858116)) (node (lf 156132597465100) (lf 53332690034775) (lf 94566053871660) (lf 156132597465100)) (node (lf 97318390292621) (lf 3178761) (lf 105561170165824) (lf 97318390292621)) (node (lf 8120705081) (lf 3252619) (lf 82473304375316) (lf 8120705081)))) (node (node (node (lf 1597573) (lf 106115691372703) (lf 9060728884) (lf 91270471270436)) (node (lf 3288473609) (lf 1513262256791076880) (lf 918834384642424872) (lf 3288473609)) (node (lf 15100797085) (lf 195719848296484) (lf 1008923970718318644) (lf 15100797085)) (node (lf 12819226791) (lf 3178801) (lf 8456552532) (lf 12819226791))) (node (node (lf 9463472261) (lf 11953868503918561476612) (lf 123153356161035) (lf 111061815083046)) (node (lf 5704687637) (lf 1531270608053633044) (lf 117655797940264) (lf 5704687637)) (node (lf 55528357437477) (lf 15973613744) (lf 864791192066850870) (lf 55528357437477)) (node (lf 3959873587) (lf 3211591) (lf 8456699994) (lf 3959873587))) (node (node (lf 1368199) (lf 1777801) (lf 774704906270769180) (lf 108863999754296)) (node (lf 5972877321) (lf 66526426882133) (lf 7084369473998944649260) (lf 5972877321)) (node (lf 22542605918217) (lf 8523735103) (lf 1008908579568877626) (lf 22542605918217)) (node (lf 66524279136309) (lf 3539291) (lf 96766150443016) (lf 66524279136309))) (node (node (lf 95118293082253) (lf 5436465223) (lf 1008892086894460956) (lf 122059079008326)) (node (lf 4228112411) (lf 123710025162959) (lf 963870381587218484) (lf 4228112411)) (node (lf 95119165653132) (lf 3244301) (lf 963882478899740748) (lf 95119165653132)) (node (lf 1573049) (lf 3187075) (lf 101165002326036) (lf 1573049)))) (node (node (node (lf 1335435) (lf 864796144030826654) (lf 102263037575179) (lf 104464611000356)) (node (lf 1187981) (lf 15101206735) (lf 864793387331960872) (lf 1187981)) (node (lf 15101075613) (lf 13208400242012121219110) (lf 8053801012) (lf 15101075613)) (node (lf 11215908654132681342992) (lf 3375413) (lf 1008923970986836054) (lf 11215908654132681342992))) (node (node (lf 10000375941) (lf 14430036163) (lf 8456536075) (lf 101166478721066)) (node (lf 85771907383428) (lf 52232775720983) (lf 123153356161064) (lf 85771907383428)) (node (lf 11544076450) (lf 811091) (lf 963870383869182006) (lf 11544076450)) (node (lf 1499191) (lf 3195211) (lf 123153758863456) (lf 1499191))) (node (node (lf 106507) (lf 13893214411) (lf 85770363109404) (lf 130854232637496)) (node (lf 1269787) (lf 8120901719) (lf 837764097147093036) (lf 1269787)) (node (lf 11611234467) (lf 1040449) (lf 918839885556187200) (lf 11611234467)) (node (lf 35737953542185) (lf 3391845) (lf 108860778528776) (lf 35737953542185))) (node (node (lf 7526974222789667537028) (lf 7449731143) (lf 85770363666460) (lf 122060286967896)) (node (lf 6375858207) (lf 123160269275294) (lf 102260219002932) (lf 6375858207)) (node (lf 4228259887) (lf 3211535) (lf 112158642585676) (lf 4228259887)) (node (lf 12752216234) (lf 85771235524636) (lf 118757188632596) (lf 12752216234))))) (node (node (node (node (lf 548869) (lf 69823350956091) (lf 9329115176) (lf 104463671476246)) (node (lf 1695903) (lf 14966972619) (lf 5637570600) (lf 1695903)) (node (lf 10671579287) (lf 6510288977) (lf 112158642372660) (lf 10671579287)) (node (lf 11879702699) (lf 3195163) (lf 8456454228) (lf 11879702699))) (node (node (lf 1089541) (lf 106115624272048) (lf 117656804573268) (lf 118758262374436)) (node (lf 1812111379) (lf 1712273) (lf 112158642372648) (lf 1812111379)) (node (lf 1335331) (lf 1957999) (lf 8456536116) (lf 1335331)) (node (lf 106114751766673) (lf 3522869) (lf 117656200872022) (lf 106114751766673))) (node (node (lf 13221798021) (lf 1777863) (lf 774704900767809564) (lf 108863462883376)) (node (lf 5838921751) (lf 122060287959238) (lf 8456699944) (lf 5838921751)) (node (lf 88859811084653856798556166) (lf 8121147495) (lf 864793389747929146) (lf 88859811084653856798556166)) (node (lf 855785096552431766) (lf 3342673) (lf 76974940848136) (lf 855785096552431766))) (node (node (lf 1269899) (lf 44535388872717) (lf 963856087936303132) (lf 108864805060676)) (node (lf 1286173) (lf 15101272279) (lf 963864884968865836) (lf 1286173)) (node (lf 26941055131685) (lf 3187075) (lf 1008911877701107776) (lf 26941055131685)) (node (lf 8120639541) (lf 3309935) (lf 90169349013516) (lf 8120639541)))) (node (node (node (lf 1138821) (lf 106115691405487) (lf 9060679732) (lf 118757322850326)) (node (lf 1140957193) (lf 16040845519) (lf 8456142888) (lf 1140957193)) (node (lf 14966579351) (lf 6913040483) (lf 6711574580) (lf 14966579351)) (node (lf 11745452199) (lf 3162407) (lf 8053882964) (lf 11745452199))) (node (node (lf 4630585349) (lf 1613893) (lf 117656804900950) (lf 104464745218086)) (node (lf 3557007381) (lf 48933972254741) (lf 8456405032) (lf 3557007381)) (node (lf 11476983971) (lf 1958097) (lf 837769592960401462) (lf 11476983971)) (node (lf 864788446912544912) (lf 3547567) (lf 8456536154) (lf 864788446912544912))) (node (node (lf 581639) (lf 1613961) (lf 85770363011100) (lf 122057602613296)) (node (lf 963870386419851398) (lf 122060220711062) (lf 94566053478444) (lf 963870386419851398)) (node (lf 100067236438150) (lf 7986798679) (lf 102263037788218) (lf 100067236438150)) (node (lf 1515577) (lf 3490133) (lf 90169080578056) (lf 1515577))) (node (node (lf 80999653353768227677749252) (lf 114362968211596) (lf 963856090218020892) (lf 122058944790596)) (node (lf 10537361549) (lf 69825498701915) (lf 94566456524844) (lf 10537361549)) (node (lf 95119232770189) (lf 3227913) (lf 105561572819008) (lf 95119232770189)) (node (lf 8120639529) (lf 3408249) (lf 90169885884436) (lf 8120639529)))) (node (node (node (lf 1204359) (lf 864796144299327662) (lf 8456142859) (lf 93469494558756)) (node (lf 5435957257) (lf 14027448525) (lf 963870381587218472) (lf 5435957257)) (node (lf 15101075615) (lf 56631493189671) (lf 117654455762996) (lf 15101075615)) (node (lf 16040452263) (lf 3244337) (lf 8456699988) (lf 16040452263))) (node (node (lf 10000343173) (lf 112163408068740) (lf 123154363039840) (lf 114360350015526)) (node (lf 46732801187861) (lf 1531272257522401300) (lf 117656200593448) (lf 46732801187861)) (node (lf 55528894308389) (lf 974947) (lf 864791192469504054) (lf 55528894308389)) (node (lf 1387139475112869924) (lf 3227975) (lf 123153356193888) (lf 1387139475112869924))) (node (node (lf 1630343) (lf 972891882010476680) (lf 85767544537116) (lf 114361557975096)) (node (lf 5972860937) (lf 5973401685) (lf 819749696892747820) (lf 5972860937)) (node (lf 26940786663433) (lf 69826438225983) (lf 102263037919290) (lf 26940786663433)) (node (lf 3825655849) (lf 3318163) (lf 101164197019656) (lf 3825655849))) (node (node (lf 112711552868493) (lf 6376005711) (lf 85770363502620) (lf 118760812511306)) (node (lf 6375596059) (lf 123160269340878) (lf 100062269456436) (lf 6375596059)) (node (lf 96768634421388) (lf 3293453) (lf 1008918475173527628) (lf 96768634421388)) (node (lf 34638576050203) (lf 3219847) (lf 104463537258516) (lf 34638576050203)))) (node (node (node (lf 1597579) (lf 860289795624386718) (lf 105562176946240) (lf 107763145932836)) (node (lf 1187977) (lf 1712333) (lf 102263037575208) (lf 1187977)) (node (lf 15101075601) (lf 16040681643) (lf 8456454196) (lf 15101075601)) (node (lf 11215908654132681310224) (lf 3391797) (lf 1008923972329013334) (lf 11215908654132681310224))) (node (node (lf 11074117765) (lf 963883583311200390) (lf 9329115238) (lf 118758665027626)) (node (lf 10470203524) (lf 48934106488855) (lf 123153758814248) (lf 10470203524)) (node (lf 11074289796) (lf 811059) (lf 1008906380545622070) (lf 11074289796)) (node (lf 34638307581975) (lf 3178833) (lf 123153759010912) (lf 34638307581975))) (node (node (lf 221195) (lf 927853687049044106) (lf 819740902544556060) (lf 107764890763326)) (node (lf 50031738724379) (lf 66526963769429) (lf 864785694911365164) (lf 50031738724379)) (node (lf 12550774955) (lf 991329) (lf 105561170018368) (lf 12550774955)) (node (lf 4362543157) (lf 3457381) (lf 111059801817096) (lf 4362543157))) (node (node (lf 81605370723245044590002182) (lf 7449862223) (lf 819749693805658152) (lf 130856380121176)) (node (lf 1302683) (lf 1008928926440472734) (lf 102262634922036) (lf 1302683)) (node (lf 7449485359) (lf 3244303) (lf 1008923970718318676) (lf 7449485359)) (node (lf 12752216218) (lf 85771235786780) (lf 122055723565076) (lf 12752216218))))) (node (node (node (node (lf 548899) (lf 69823350956087) (lf 9060728872) (lf 107762206408726)) (node (lf 1695919) (lf 16040714443) (lf 117653515960360) (lf 1695919)) (node (lf 12819095707) (lf 15101321433) (lf 117653516222516) (lf 12819095707)) (node (lf 11879702695) (lf 3440925) (lf 123152013983828) (lf 11879702695))) (node (node (lf 872488965) (lf 4765294659) (lf 9060679764) (lf 122056797306916)) (node (lf 10134659219) (lf 15101206673) (lf 117653516222504) (lf 10134659219)) (node (lf 2617548835) (lf 13503584176538181550126) (lf 8053899316) (lf 2617548835)) (node (lf 12953460909) (lf 3359035) (lf 123152013983834) (lf 12953460909))) (node (node (lf 73735) (lf 1630345) (lf 85765396955164) (lf 111062486171696)) (node (lf 118209782145171) (lf 122060287959190) (lf 819749693805723692) (lf 118209782145171)) (node (lf 819750800901554310) (lf 8121147479) (lf 864793391090106426) (lf 819750800901554310)) (node (lf 104465954168998) (lf 3391829) (lf 81372987424776) (lf 104465954168998))) (node (node (lf 1400971) (lf 114362968260804) (lf 85768618541084) (lf 111063828348996)) (node (lf 156132597514260) (lf 15034163414) (lf 1008900882584829996) (lf 156132597514260)) (node (lf 26941055082509) (lf 3195139) (lf 1008911878103760960) (lf 26941055082509)) (node (lf 4362543145) (lf 3482023) (lf 101164465455116) (lf 4362543145)))) (node (node (node (lf 1204357) (lf 106115691405471) (lf 8053489675) (lf 122055857782806)) (node (lf 3288473613) (lf 12396644407632502292496) (lf 837769590141796392) (lf 3288473613)) (node (lf 14966841503) (lf 195719848542276) (lf 8053751860) (lf 14966841503)) (node (lf 12819226795) (lf 3227943) (lf 8456536148) (lf 12819226795))) (node (node (lf 4630618117) (lf 55531042086981) (lf 8053800971) (lf 107763280150566)) (node (lf 5704491029) (lf 1531272257522516036) (lf 1008923970718318632) (lf 5704491029)) (node (lf 1351717) (lf 1958065) (lf 837769594302578742) (lf 1351717)) (node (lf 3691421747) (lf 3195205) (lf 8053899354) (lf 3691421747))) (node (node (lf 1122439) (lf 1777873) (lf 774704901304713244) (lf 104465953177656)) (node (lf 1543675913) (lf 1777753) (lf 94566456131628) (lf 1543675913)) (node (lf 819750800901554310) (lf 7986798647) (lf 102263037837370) (lf 819750800901554310)) (node (lf 31339772813353) (lf 3539285) (lf 91268592222216) (lf 31339772813353))) (node (node (lf 81000833945388945089052676) (lf 1695823) (lf 963856090620674076) (lf 114362497499206)) (node (lf 10537312397) (lf 69825498701911) (lf 94566053888044) (lf 10537312397)) (node (lf 96768634470564) (lf 3293449) (lf 105561572966464) (lf 96768634470564)) (node (lf 12886417590) (lf 3449251) (lf 91269397528596) (lf 12886417590)))) (node (node (node (lf 1335431) (lf 864796144299327646) (lf 100064618856502) (lf 96768029491236)) (node (lf 5436219409) (lf 15101206735) (lf 100063611633704) (lf 5436219409)) (node (lf 12953297041) (lf 61029808136231) (lf 117655797940276) (lf 12953297041)) (node (lf 16040583343) (lf 3309873) (lf 117654455795798) (lf 16040583343))) (node (node (lf 11074084997) (lf 12027664488512300269574) (lf 9060679780) (lf 118758396592166)) (node (lf 10470203538) (lf 1761367) (lf 8053801000) (lf 10470203538)) (node (lf 55528894341157) (lf 974931) (lf 918834387998048310) (lf 55528894341157)) (node (lf 1387139475112869908) (lf 3293511) (lf 123153758847072) (lf 1387139475112869908))) (node (node (lf 9740061023700435124228) (lf 1663051) (lf 85768618278940) (lf 118759604551736)) (node (lf 5973155861) (lf 66526963769431) (lf 819749698637578284) (lf 5973155861)) (node (lf 26940786647049) (lf 1040505) (lf 102262635282490) (lf 26940786647049)) (node (lf 66524279136297) (lf 3514795) (lf 104462731952136) (lf 66524279136297))) (node (node (lf 112710479093893) (lf 5302214727) (lf 85769960865820) (lf 118761215164496)) (node (lf 4228112407) (lf 1008928926440472734) (lf 100063611633716) (lf 4228112407)) (node (lf 3288719403) (lf 3326221) (lf 112158642569292) (lf 3288719403)) (node (lf 1414164371814629402) (lf 3416479) (lf 108861583835156) (lf 1414164371814629402)))) (node (node (node (lf 1335443) (lf 1581121) (lf 105561169854475) (lf 108862657576996)) (node (lf 1450129) (lf 15101206733) (lf 105561169854504) (lf 1450129)) (node (lf 105563720745104) (lf 1949898) (lf 123153356161076) (lf 105563720745104)) (node (lf 106114751783085) (lf 3424565) (lf 117655798054998) (lf 106114751783085))) (node (node (lf 13221601413) (lf 1630405) (lf 9060728934) (lf 101166881374256)) (node (lf 1237015) (lf 52232641372183) (lf 8053882920) (lf 1237015)) (node (lf 11544076420) (lf 679987) (lf 100064014663734) (lf 11544076420)) (node (lf 105015777091751) (lf 3211601) (lf 8053899364) (lf 105015777091751))) (node (node (lf 352267) (lf 1679437) (lf 837755301054070812) (lf 108864402407486)) (node (lf 85231410240267290920763402) (lf 6510288981) (lf 1008900880974118956) (lf 85231410240267290920763402)) (node (lf 12550791339) (lf 991297) (lf 105561572671552) (lf 12550791339)) (node (lf 66524816023605) (lf 3506533) (lf 114358336749576) (lf 66524816023605))) (node (node (lf 1302673) (lf 14027448523) (lf 94566053412904) (lf 7010501419716539875348)) (node (lf 1302679) (lf 122609909481630) (lf 102263037575220) (lf 1302679)) (node (lf 4228243499) (lf 3293455) (lf 117654455763028) (lf 4228243499)) (node (lf 104466155389082) (lf 85769960259595) (lf 90170020102166) (lf 104466155389082))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69823216705591) (lf 8456044555) (lf 111060741341206)) (node (lf 7600842271574581133446) (lf 14966972615) (lf 6711312424) (lf 7600842271574581133446)) (node (lf 14966579355) (lf 15101272273) (lf 6040485940) (lf 14966579355)) (node (lf 12819243183) (lf 3490077) (lf 123153356161108) (lf 12819243183))) (node (node (lf 1409359877) (lf 5033746499) (lf 8053751819) (lf 96768163708966)) (node (lf 10403111059) (lf 5839167571) (lf 123151745450024) (lf 10403111059)) (node (lf 11208532131) (lf 1958095) (lf 8456552500) (lf 11208532131)) (node (lf 11879686289) (lf 3440955) (lf 123153356161114) (lf 11879686289))) (node (node (lf 188423) (lf 1712325) (lf 85767544438812) (lf 114361021104176)) (node (lf 819742003734659206) (lf 118761685827734) (lf 94563637559340) (lf 819742003734659206)) (node (lf 95668720124038) (lf 8121147447) (lf 918836587021303866) (lf 95668720124038)) (node (lf 104465954168982) (lf 3424597) (lf 82472499068936) (lf 104465954168982))) (node (node (lf 1663115) (lf 114362968260748) (lf 85769960718364) (lf 114362363281476)) (node (lf 1279038238836817932) (lf 1558295504352788506) (lf 1008900882987483180) (lf 1279038238836817932)) (node (lf 97318390292645) (lf 3318163) (lf 105561572802624) (lf 97318390292645)) (node (lf 66524816023593) (lf 3359091) (lf 111060070252556) (lf 66524816023593)))) (node (node (node (lf 1335429) (lf 106115691372719) (lf 9329115188) (lf 101165404979226)) (node (lf 5435957261) (lf 1513254010252525584) (lf 864791188308672552) (lf 5435957261)) (node (lf 12953313437) (lf 195719848542244) (lf 8456405044) (lf 12953313437)) (node (lf 16040452267) (lf 3309863) (lf 8053899348) (lf 16040452267))) (node (node (lf 4630814725) (lf 55531042021381) (lf 123154362990688) (lf 108862791794726)) (node (lf 3556941829) (lf 1531272257522515988) (lf 117654455762984) (lf 3556941829)) (node (lf 29140078370853) (lf 1712305) (lf 864791190724673590) (lf 29140078370853)) (node (lf 3959857203) (lf 3162439) (lf 8456552538) (lf 3959857203))) (node (node (lf 1237127) (lf 1712265) (lf 774704904525938716) (lf 107764488110136)) (node (lf 5972877333) (lf 53332287348821) (lf 6863008545114027376684) (lf 5972877333)) (node (lf 26940786663461) (lf 1693419988264353848) (lf 1008908579166224442) (lf 26940786663461)) (node (lf 3825655861) (lf 3391835) (lf 93467615510536) (lf 3825655861))) (node (node (lf 81000834017446539126980612) (lf 5436465227) (lf 1008892086491807772) (lf 118760544075846)) (node (lf 86321998758028) (lf 69825364451415) (lf 864791188308672564) (lf 86321998758028)) (node (lf 96768634470540) (lf 3326217) (lf 112158642438220) (lf 96768634470540)) (node (lf 1515702) (lf 3473785) (lf 96766955749396) (lf 1515702)))) (node (node (node (lf 1204363) (lf 864796144299262110) (lf 102263642112058) (lf 101166076067876)) (node (lf 9731940489) (lf 1712335) (lf 100064014286888) (lf 9731940489)) (node (lf 15100780689) (lf 65427854647335) (lf 117656200593460) (lf 15100780689)) (node (lf 11215841098488869093392) (lf 3326257) (lf 117655797973078) (lf 11215841098488869093392))) (node (node (lf 13221568645) (lf 12027736546106338197510) (lf 9060728932) (lf 122056931524646)) (node (lf 10000416900) (lf 52232775721031) (lf 8456454184) (lf 10000416900)) (node (lf 94569074278532) (lf 974899) (lf 100064014532662) (lf 94569074278532)) (node (lf 1387139475112755220) (lf 3342663) (lf 123153356210272) (lf 1387139475112755220))) (node (node (lf 79174032212100) (lf 12175202411205714526218) (lf 85769960456220) (lf 122058139484216)) (node (lf 1261056277933637652) (lf 6510288983) (lf 7084387488397454164012) (lf 1261056277933637652)) (node (lf 1400875) (lf 1040481) (lf 102263038083130) (lf 1400875)) (node (lf 8120639543) (lf 3375461) (lf 107761266884616) (lf 8120639543))) (node (node (lf 112711552966797) (lf 6375989319) (lf 85770363519004) (lf 122059750096976)) (node (lf 6375596055) (lf 123160269340830) (lf 100064014286900) (lf 6375596055)) (node (lf 3288719399) (lf 3162383) (lf 112158239932492) (lf 3288719399)) (node (lf 1414162721943142426) (lf 3383707) (lf 114359142055956) (lf 1414162721943142426)))) (node (node (node (lf 1597587) (lf 12953575609) (lf 105562176995392) (lf 111061680865316)) (node (lf 1712273) (lf 1843409) (lf 105561572507688) (lf 1712273)) (node (lf 123155906789520) (lf 1949866) (lf 123153758814260) (lf 123155906789520)) (node (lf 11879702701) (lf 3473717) (lf 117656200708182) (lf 11879702701))) (node (node (lf 11074183301) (lf 14564335815) (lf 9060728952) (lf 104465416306736)) (node (lf 5838659603) (lf 119311441649815) (lf 8456536104) (lf 5838659603)) (node (lf 56628540153895) (lf 1666396739890462770) (lf 100063612026934) (lf 56628540153895)) (node (lf 105015777091735) (lf 3244369) (lf 8456700004) (lf 105015777091735))) (node (node (lf 614411) (lf 44535388921925) (lf 864776898818342940) (lf 114361960628286)) (node (lf 102815008792731) (lf 8120901717) (lf 94566053740588) (lf 102815008792731)) (node (lf 12550758563) (lf 794689) (lf 105561170067520) (lf 12550758563)) (node (lf 3825639465) (lf 3539301) (lf 118756383326216) (lf 3825639465))) (node (node (lf 1695889) (lf 14966989007) (lf 94566456066088) (lf 8781388850795878055956)) (node (lf 1564831) (lf 1843297) (lf 105561169854516) (lf 1564831)) (node (lf 4228243495) (lf 3326223) (lf 117655797940308) (lf 4228243495)) (node (lf 12550750362) (lf 85770967695388) (lf 96767089967126) (lf 12550750362))))))
set_option maxRecDepth 524288 in
private def p11426 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b6e1ad85b48da711243694339845a0ce2159c2b307b91b66099847e861b08b4186446f835a06ca226c44d08dd1b5e05a85ea83b3076426146d585a20b6c2cc444986b61122226c35b089916fe2df83570b65164e10481fa85670f2c159445588aa0d5c1ad859288f3073424e446f88f20d5c23746d38a520d5c28e46af84fa1aba2cac22d0d15159604182188ac30bb42ca455f8ac20d641aa855e8ac315841ae85b08ab715941ac855a8acb15741ae859286bf0d7c2b1c35b06ba0d542b2435f8ac60d641af85ba8ac715b41ab85628d9f1b3c368c35d01e11b3e294835909fd1b16008813a867b040c070c0a701c106d61f5839b076a06d419e82ae8d6302b422b46af850a0cc21ccc1a302e507de0fb839903e91a8e021826a8a9f15441aa854e870b0e140db45878d8a0aca2adc3550ab511c61aa856688ab161c227c3550b1111361aa847088930d5428f444381f6021a1d8c341068e13da0f2c2db059e1452078c3550a01037607880dc80930124358408f83d20792036c08f00d9061e0c386ae8507041c1414361820e03821a5c0fd019101be045806e86930a2c0c78086830b06140a54143803a003409d4005812200140a142f98516043417c40b9807e02e20bfc34b068a0d242e04125824a05fc0a0428385060be216bc2d706c21134099844e86c304bc098845485af110c224813508890b4e0ad816c8463098c016808f04e2089416983e107620ecc1b083bf04620b7414642d384c600b404782d305ae08c4351828c8d9b0b4c16b82d90b0d1b2e07580788d930aa415646c7824a0502362c3cd074606da35dc1350d7306dc219c6bf062110be0098009016d08de2178355086500160028001046d1a96185830c87070da41c182348a171a9405d433f835a04cc18580bb069a0cfa1b1c0b107220e841e586ba82870d8c0a143d587aa0efa164c08300fe04820f2c1e503b6122214ac2e306120b2414a44658a1602ac05884648a171154056850a80a301440a38019010d0cde19a83370d711aae07f86aa8d8701dc0b746a58d4a0f7a360c13106211afe1e1839e8d7b018403281a502dd10260338061053a099a1fdc061002e002c03180b701dd0fe61fc80ad015610221fcc3f901620fea35dc2a705a60aba35cc2af036a0e8c1e646b7827605c235ac3c30619062e09880ba8257062c09581468d2f061434b40078092049400346b3813a08840d546b182fe03e434d46818122024c34046af813a1a4a164c04f00a60b22356c03f016d1aae032818d010d1aa610481f881770c2c18740b58176003405a46a7831a0862352c3a303650ce61da82a1061a0ce415646a386c20ef21bec19f06f9044608b8111010d039e05980e68d43056c18f469f834a0cc20fbc1af03ed1a7615482e6891b01842464237846e0f4e1e98054879f029c1e7469586d201521fbc02900a90fce0768039017505f603080ee81bb01740be80dc87e30dbc1f2c3a90521031e08580c6842f07fc10b4057809e015a106c20d010d0f86112823487b70c9c043406d84c601b2001c3ab06fe0da40b58055000608d21eac36b00a90ede1db836c806b00d434243b7872a065a00fc01f01910d8e025836280df01640374055808a01520a0c049028108de025823680d70164035425780be095a11ac04b0469050e024814280db016403643ab87e20eda003c3f1000d0e8e1d583a287130eac1c4438187560e021e5c3d507950e1e1ea838687870f941ed43ad87ee0f821d4c3a907850d861f983ac800f0d84003425b80ce096a0a6c0510299052e028814a818f013c06340cb809e032a03cc06100f1032602780c881c3018c070468380a21a0a1e7c04f079d0e3602780fd071908ee029823a8d0f049c1f1c193028d015e07e8086806300c40268056871b0e3406343d387060da21dcc3f307710ebe0328183010d0df60d38086864b09fc17e414980a20522037c02500dd01ee03d837d07a60f8c192437b86f601ea1bbc07b075e0dda246c099010d0dee1bd836b00a90dfe1bf807a876f0ddc03d43658406123204bc00700f6025c1b24379825205ba09ec0a5027905ae1d483b6826f00ec0b58129026d03760f9807b06f203720a2c12702890fd617485b487d30f0c1d4837487cf00d43434215809a08521e7c0fd018d0f161fa83ce842b00cc10a43b587ea0f121c8c1af036907d60d781b2836306c410381f4871f0a2c17c413d809e042409e438d801a08521c5c3e907190dae1f4836a860f027c183812086cf0e440cb433f867e0f9c1eb436387160e3c1b1836706d20ed434a469b86f601ea34ac69500a90ece1f483b28d3309f40434697824e051e0288146833306641cac36707291a560018236828b064402881bd02891a4e07f80868d230fc41c543af86c60eec147438387e20eba1bcc383012f0fcc1bc4057812e015a1f3c3f707cd04f60df80c6827304e4007813c872301ec1c883f106ed0e9623e835508fd085604d805684270854040821287330e641d2468f81b603921cdc3f507350e661fb839887db0aa415743c787da0f1a1cec10105f90e161c283ed07391a360d481a1010d1a2e15382ac85ef08a417b468980fa01fc17c42f582020bd2343c09b0d0b013402b42f780ce0a0412d42f385ee020c17943d984fe0be2150c3f507b10a5614a82a1010d1a0e095818b0299) (ReplayFast.packedGroup 6 0x1ac00682510ca90036045806b0be201340068037056a0d2c30081c705760ae407f86510cae005e143801681170034019405785120f8c010823a802306940f8801102d200340d3819f034a00e40ff808f011618e4030804500ae03f413682c9023a0a6407180eb0ca6183c10b809301460372035c1a5011d00460678093002200a40d381a502c207c40478125019a01ac1b8836b00aa05440cc8628819b023c0f880e3023a02d40ff80cd01fa1802067c1a503e2023c197865281170334300401181160694008812480df010c119401181a6022c06781670022002c00681a7033e06940b0818700de098c076406f812601bc1ba81f1011e1ab40a641878126010c119825d00de0dd40f8808f008205360ff83a9019a0a3c300826d00ad034e067800d034a07c404786ad03fe194c06980cd0caa0abc300412583e2023c2f240ed83e2023c32740cf834a029e0f8808f0c2d022e196808a8107020c147408b82d20c7a041c3bd0772095a03cc25f099d005e0d3837d075e004e030800b02e100360d281f1034a023c05380cf001a004c00b81a701060df409280930116194c2f2829301da01e2092c013002e020c1be80a7019e050c30b8029034e06940b0826d016a0fcc09080e30bca0bfc14c806b0ca60f941ba4083819e050c30b8029014e02943008013002e00740cf8161010602d4071818701da071c32685e5029a022c035862906e205440dd838b0249029e06781a5011e07c40ff832f0ca6024c02280a1002e069c0cf80cd0c02029c02b80fd0c1e09b408e80e301de05a431c821701bb037432642af81fa0c1a153c1ed03b619520ffc1f1011e17c20d9c0b7006d033e00681a7034a07fa05bc0cf016e0b3c16a850c816f033c0d980b6819f033c05b82d10b6604cc25c40cf859e0b5406742958ca20af432b423183da076c2e941ff8d0a06420d9c2d10a390666095869702e106460f8808f0ba5004601080110d6d04160ff810503f105f605880ad08b1006615382d1055d002e00580190275055e0338065064104a61aa859e81c3096418e40d58126024432340cf8b1604cc25440af86aa12aa046c4730266112a027c33b036500de166808d05be013c17080d301aa05f4057803107ce026c01b80b7019e119423184df052a047404280e1033a05ca070c2d70156131a067c031023214040f885e5049e091432982310ca102de2c284a70266142201bc09b0a5a00da057c08d05be0b8406980d50ba607c40578119089d02be06980cf0b8e03542e9808d05be03f40f880af08a6141c07081910b92036c27c40af81560d54234408d81a6033c06a846709e61394254850d0b1604cc05780b7022a02342118221006e175c2e58139008604ec01081290d8608ca01bc68507ce00dc30d408d843a14342c584a9026614b42e985cb043e08842ea808d01d604dc2e481570b9d02362e881790a1a162c25481330b9604e40b080e30b860234035819906e514b601883e70bc6093c12286210462187205bc1f10c0202dc2e944f3823214040f882ab0ba612a4286858b07ce1b72233c4f308cd140608c81f10847193c12585d2809f013c211411789be045c14a44f582b61aa214ac295010d13ce16f80b10d61118e27982df08c602ac282434d847a193a00dc01b069913ce28a857f016611aa272c2dd0162147226fc10101fa0b1214ac2f10529119e28680ab08cd0fe623380b108ad05f6054817c809f013c02982c6869b002c0338267046507ce1ab85c082fb05f41fc413f869a04fa0abc15701b207cc0fe854889a712f4244813508f9131609781310a4112ce25984f3025e134a259c13302621312140c355096502de04d80fd024101b6053806c806700cc05b4229850208a411d414b8326052a26ec10901950ede04883b700a9133e137828e893b137c16e84e489330b8416f84dc891f1abc193831c800b05dc00240fb81f6018c04f869886f701141bd4397812a065c14783a9072d08d613a822704690d8605383608733024402a400782a200a4003869484d301dc13441a3814a0d2a0cec1a3033a021a1b2c0b3072101c603883988083010405b41dd8dc207742d3420d86ca15b20bfc17f04190bee19480c906610626031806503fd060e1028203099d040e13f82fa8193060c0c4831e80db040c064402d805a01b203fc35500fd074e0e981df09e906462c981ee80ff078c0f5848a80fb01f403f41478322051a1b2c55704021502176c52d05d90cd624b849b0402127a0ecc33506ca123a047c1d906aa023a19ac205040e1262156c33505590bb62a282070a610776176859683b312740ee81d90a5112762b683e983c614020eec1dd0ac1023e1f4808f03be1272296c205040614b2106c3430b41076e0ed81e783c6079a105c20b041910ce21981b2818f0b1c06382c289db13b409a85248d4f04d4099847c8b530fac1a744c7898e04c4241407f80fe0bf22bec2d50af913fe0f7822283b307642b641db83b60fa604784fe851b0fa41464319826a1b64266413f827e0c62237c13508dd16262d483550dc500e601c80b689df07fc35381fa83cf075c24081e709dd11e6170858883b7078c0ed84788ac314040f3848a82fb018c0be447988f214c2173c0d905cd0bae17585608dc7169c1ab85b08dc30bbc175859a8b330bbc2cc46df86ae16da36ec1330c2d)) (q (ReplayFast.packedGroup 6 0x142c1aa857881e30d5429a40bb80d60d54281406b86ba01ac0f3806b06aa023409680bb031a05ba05dc0f100d70d540eb835501760234096806b0a6e06b4285859081770d541ad851f0a4e0234096830b01760f5c1d68139053e069419884f7027e122a046c08d05920d540da808d03d106de11682b0836b06d4046835d065906d61aa808d0da20d742ad825b045a127c09986b8831b06b4285856a830302040c682fc82e30d6c28f416986b6113422a831f0675023603f801480f70bc4108400582a60012038c18100f50016138800480d708b418883df07460b6200ac35502d201a4038808d002a01ac074c1db05ae03a41ad855081d304cc103822d08a9023608c801582d20d540748071002a128c23085470ade04cc1b286bf055900560b881b50266023400a84aa836b06bc103850b045a16420b8c49b051e152c099822d0d7103a603481a505a501c61aa80e902d101ae169817100e2018403582dd041506762ef864902aa188a0b4c6d302320d5422c85030a460054287406b82b605a40fe86a1050a0672034c06906aa06d418c806b0ade0ab41ef83a3016206da156c0bb0af101ae0da82ad00d6115411680b10d750ab608c81b5055a15bc23082cf85be0cea156c319055a0b641cf83c306220b3c11684aa85b305f40db42cf8d8208b416742ad89c2114411680b30d7106d6245850f099a140c11686c107ba0f2c16f822d055a030a034c307023201a2074c58d061e06d2034c35500d211cc2758523097e04bc055838501d109561ad82d90da616e418c8254869311fc25f846f09150d0606c820b0445070e354859302560cf40e141b5816206d219dc0b3036b0cdc0da834e8667046c0d3431f8a3e074429d41e983d20fa200ac01505be0ccc06141eb86aa075e0f581d7092d0b3e2c8858d0956062c270426984d212e425882cf09510bf60d3831e84330f3c277810903f504160fc810504310ba614582fc810b02142b2427d8ad20d642e041dd87ea16aa0e3c1dd038e09f417485a285b70b1412182ca85a3075c0f5849082830d5425140a984e60502032c2d10185014e1f686c90152014a009c06500250b5616d850505aa142219cc2df0ab506160c2814b06610bae0a982ea865f0894075432d86aa1562183c3070b7d025e02380968007012c001414181260502000c177000103760ba80dc822f0b8c08b432382a60012029c22b00a50b6e16d82d10a210bae0bb83b6855f0bac15742938daa0a4a187c2df0b190bde16f859085db164416d85b885cf14ec16d853680f709ec03d416f86ba0d542994099813205ba16cc35506b614ea16bc35b097509a6176826885930d7423842af85921692034c47309d601a42ba404d83d60132149c57d0b0909a625282d5094d00ee0b6803b02dd08d616c82348423046c043413b8422021a01dc03b027509560d6850a819703f4065419d81be067209fc323027d002600482d6846f002417b41a78012069a0b1c00902c5045e0048116833b00240ce40fb801203ea105c0090415078e00486aa8223002424640ef8012044206cc0090d19021e004808681af06fc26e40c3867216a2029c07704d203bc12a82e6809b12f40f184868033053c2e6401585be02b415740098012005421f4009801200641aa81df08150066202835508010056004835503d61012004c00906b608dc149811900120d541ff8015061e10ac1498429003202b41e683810712035c07280c301b210542c9841706c6104200ac00906b608dc1aa8053009a0b8c14f8253087a10dc11583430d4a0f0c1f7834f06aa0b7c2144009884a002400a8401086a10bc205813b016204cc2f543298d220da407f430f85b210aa186c07702e50a4e149841f06aa106a00cc0ad00310c1e1aa86da85ef018c22142ed85a20b6c25642e182020c2216ec169050a1a82152c2a5066105660ac831e85af01941a442c98b3216d215dc319091604c409984cc8573145c168850e856701740ba869a855f08b4159830c854f093c135429386b20d7421f417d82fa11a4055850e851f13f422e80b30a950a1e1fc80ad01561432067c4c306ae12e2066c0cd019d09f60ee85b082ff09c41f0401b80c2006a060c34102fd02fe04c86ca80f703e41a9807a812f030405f809684db08b42ca86b50791096e2ae80b308bd095e14f82e4846b0b7c2c0421786160c32027c13505420e6c027830e841b04e41bc813a840f06bc21942058166161a101c2f704a609f412d40eb81d609c41c1420187a608d20edc35b0ae5071e0ee85ba82e3056c0b84197832e0d3a0d3c32907b5067e09984b68333078425b419786820d0c2d741878d9a061c16f82e10af5061e366859b0d9a0b742bf4183834a088a0b4c15b0641059e13980f90755058e0ca8692829b09cc1808290824b05d40924011805600420a0c30107e203aa092c163032d00060a980ff0002050208ec2c101d903fe0a9839881db0a2411d40eb8126015206ec163029e065a069c2df05c21612067c53d0ace08042a940cd819a14bc1038542819b0814101852a8147028c26884d7040e136a051c18309aa080426c408b85da0832035c35b09cd005e24c849c8023024c1ea8078801b06940088191034a003400b8251054d005e0d2800d03b607b41c68601011617c4026803705760ae432886570202005a006c1a503e2) (ReplayFast.packedGroup 6 0xc0405485c5014a010405a80390bae038c01685c2815300dc15582b70bae08f42ec4001818a05341df836b07160b34184800d0156061c15a82c5058600dc000863d010e0d3405286ad005602dc30b4001801a0cc40f7805f037202a409785ef000217b2054c019021e02a2062c00d059a0c24198864b0c1a02ac0c38657056a07bc01b805f037203142fd86370d5a019c312410f804e009401485eb07e6178a064c30908a9006606480190b96054c308401982aa0062064c00d0ba218540a8862680770034093803a816f05541cc40a1806e17ba017c0a10bae00bc2e5403b807604e2050c02b0052186a049c16101c902160428269016e04cc149859c800f00a4121824d04920c1406486510ca6193c32b82bd01260894300800701420d2a070c1c7021e041206dc16b0295033609c80da8117022c08780cc81a7034c09a84988193093412482430ca2194c197864e813b046c2f5400d81c2003404e80c903550386055800d0272068409f800d015604e40d08115001a0382072c0e1023501a603f806881c30d5407240b181c20ce41ae804d06aa0384058834e81c303840af829f0d3e1af4078415f81c2057c171835502be03840b180e50272188a0b1c2b501ca04e408c80370dad03861ad804d06aa03841a783430b71057e1aa8235009a03041a740b1868615aa038c0b1066d016602c8070812f016404b400380b2000a0aec05902cd056e02c837a800f0164003404980b201220a7c05906ed052e02c837e81cf01641d540df80b21a6a056c05906cd021e0568654802716c428d85ab033e06642af8013010e0fac0cb82df0b05021e1cd81f5010e153205dc0370be902b601b85f080bf07040a5405d80ba037c05d405d809a02b4249405b8bf2171406885e880b301641ae805f00b2016c02e815b009a0d54209840701ce04cc0fb814f0831056e02c815b00bd039e073805882b7004c073c3550871017e02c83550841016602c841d06b2110202cc15b084e0ff402d805f00b210b434e83d10712039c206415b823211041ab8430826b0d540878563010e0134224813506b6153c0d7850b0b7104ee107813a82b309bc14840fb823207c204cc0fb0132144a07dc13301f5055e018803502e504be0a186ac81f704bc27140ad809a03ec29c407b80f602b4058844480cf00a41948066829f021c009414783260142098c2e9064a0cc2072c2bb097e13ac097852281b7046c30b40d983e20712055c04d03d6074c02681eb0912073c24a40538552014a04cc48502621322042c2d5010900b6131828d005901ee22380ab090501d613e843b028e01d42aa81a500f6026434f81f30b6e0a9414c820a81330c9c21d814700ea155403d81a50416056c04c407b828e039406c407580ea04642d681470b7a039429f847501b6163c15480750b8206c41d383c700f615dc05681b6828f16f427680e50a7e14942608139039a07bc30b40e580ea046404385550a4a11d402680ab07220e841c380e501b616b207dc1e109e1037e0e681d50a2902ee25881d10909021e2c986a902ba02ec18d808701be06a411b40df81f60cc2043c0870412123c11081c2810f1aa405d84f5027205740c48593009a037c043848f04b2005409fc11b022b1acc30b4087822a021a05dc1890b2602ec06f831d022a069a05dc6a902be02ec2c98209067a072208dc4d30236131435384ca823712f426284e880cf05dc0a786c680c30184033826682270c541914105820a0abc2cf4105855e0772067c1d90669028e25f835509790136051804c817704ac0a381f8809b013425e81df0a4101ae093806a814701fc051840303be103a051c0cf011e072c05d80cf00fe028c244808f0272132c0988105041204640788529016a0a1c33f83510cf90416047811900fe13ec2658457050e1224292818b07ba0e1c3478518819f1b4c051c0a3011e072c06780bb8306044c08d820f010e0a6405d40cf8146077c03f808f023212a4058847d026a04e436b40a380fe077c06740858a3a079428640758dbe1702035c3e30d2e0cc2027c29b00d6013c0068077061a01d4106406b80d6004c14e835e80d7004c027810f081207b409c806b014e0bec10c81050c021a0c31480850c9a06ec2598481026a11ea042c08501dd01ae0098339002601ac0f6834f07d60e6c1098139014e1934051813103b20d2424b410f8026158a03ac0750d45038616f8478802707ac00940d983de060a009c013009e055c06c810f022a07bc0d380e1068103660278157022a03640c0810f04350366009804f02ae045427f810f034e038406c40e980421b12009c04f00d2004c0d284ff0232045409f832706aa082c0748170827f069434f8159052e078c01d404f86aa075c027855f0ab61b3c1aa835d02de0aa424f833f0ad501ae1a3816e809f013c09f835500d601ec0b1835b08aa05a42c482a909760cfc176416388b60b9c19d8536827f013c03586d300f71af414e80f10d3d013e09f807b06aa013c22882cf09c1013e1aa804f026a0fac0b1817d068e06b41a7850b05ed05f6167853682c704d422d81ad0a1611da03dc06b08120a741aa83b105f6146c0b182cd05720c24170807a82c7143c1a783eb076a05f41f6413f86aa0952078c113066502ee35e869f03060c9c08d816280d701ac16880bb00d6023409680f1035a))) (q (q (ReplayFast.packedGroup 6 0x40c040801080270034095803b02da003c126804d053e000c16381c10caa034c0664011801e0a7c151800104fe000c028810b058e0bca007c003001a0cc434383e3030a04ac0b6800f0042048c02680e50b96188430a861d0d02184c30b804504e205d40e081bd0bfa186407a82b3029e0ecc12e8233005e186c0bf8225012d000e006800304820cc400886870256005c2e540118022000c0558191043e174a008c00102020034120833100220724160801f02390046001800d09fe08c2001c2410005001e0f6864c8007003419880d5048608f400186690c9219d401580070c4600b405b801106da19cc1ca8125063618ea003c00d0c9204e4035816105d618d2001c00300260ad401b800d047a090c00380150272050c02d80b9007200fc1064039847201dc10140158006003419880150636005e0b680e4802b001c06885fc8007004c15a823d0486001c00b8037001a035400a83bf06d6000c02a805b025e006200bc12b0641005600680d5002a04e40b080030072005c006864700f2191201cc00d0071000e01580028017003400580398c820bac316400b801a0354005801785d618c403c8632802b00bc01c8017002900e600680d50cce199413783030521004e006823d04860354198800701da015c11480e9005e006402a836f0752004c134800d01aa00bc00c805506de0ea400982ff002a005c0ac8666802f003406a801900aa0dbc1d4807901a2182200ac0d10c0d004e334867500f219ca003c001001a042c16082410662007c076400381a21812000c001049a000414f80130586061c000832b0cf2004c33782770006198407c800d0c9205e40038091008a000433d8059002a0c54015863502b604ac01d802c8007004c1618001053e000c0038045001a005c19581870cf21924337867b04f602440bd80390c160af407b80db07c100e60df80e0802f004c16180010006001c00a829f001a091c13480850c82054c30d81450c59005612386688027090400040038002000c00980fd013e0a7c0904013852e0a7c006809f0446042408f83fb0276032c12682410585000e00180130589000e0008003000202ac12b8654800f000400380150bbe0b1400140158002095c0038013800208fc16540078002001c12685de800f00342e88003056a00dc2e280a500721ab42e181730b96059414f801680070a7c0c3400180060004002c0ab0ba500060018007000a171c00085df057e176402585dd0bc209cc00a82b50026175c0bf83b303de06fc0e080470ba9004e00080030492177a001c0070002003419880d505b6004c055800d0006090c11e86490cf21954334827303de017c01581bf0c6a014c330400381560ad400682c30492000c328864f0c7a089401580eb02aa054c30b86870c51000e00681ef037e070402786630c8219ac32d862d04e205e407c81530005013e006802b009e19c4321865d0c5e09cc029c0f902f2054c0ad404f80560114006827102fe08941d980eb0092011c32581530c6d0126006862b02a618fa023c00d01f2012406f81790c4d004e055800d01aa0ad433a86770ca60afc3368277049207bc33381bf03820f8432f863307660122003c00d002603540228005000202ac00386490caa0c2433a86790c16035c0f781c104e6198431a80f902f2071c0828153026a02b2003c0ab001a004c06a8045000a0b9417f80070c0217fc304860d03e209cc10f82910c060eec0bc815c800f0b94055800d0662032c0d1834b037200740a183e30032010403d811903e2029c0038628808300342f585ef00ce17b2009c00d000a00042e885dd0bc2171c2ef801504e6090c2ec804b01560b9403685d305fe172406b829101e617541dd817901cd002e00686470ba200443224005817a0b6c000800d066201040058139028603a4343816101da011c02e80050026013c2ce85150afe04b400680b908d602cc10285c50bde17b411782ea809f0034198832705f603bc0e3401380ba04a400983550b02145c03880c280270d5428b8571009e02c42c0833b08da0fac1da83c500a6004a002c05d0002003433b85e10c9619c431b817704e2054c0028397095e12c425283170185011e0068331008203a4076813902c21a1c00080470cee178432586710c6e05dc1388153000a0e5c0308313014609b4254406180fe0d141a783eb05420d542558217097d011e02380f7057a003433686430bb218bc00a827302ee054c056404180020034198804100c20064095805702da039431282bd0c3901860518061095201d4185826d0942003419884c300ca19e431282490236099418d816c80cb0bbc25a4061815e003403f80c10662028c0328099011a018405480b500f603c40ff40a9801a01fc060834f07d60ed41988135074a1a2c0b6822b0636099204cc07f001a026409a83a5061a050204cc3090232090c0f882948083010414084b080830034023800106620064095805702da00b412480990b96188431286150c26187430d80d501ee09cc15983b302fd00b6006819c80030b341848001017a0b140c34015801a00b2000c00d002a0004016c0d5012a174200ac2cd0612003419886090cee00542fb8037056a0adc3368289047606cc0748620802b0294020800d01561ab401c86530c4209ac0b981f1002a046a000c2cd0002178406485c704e6) (ReplayFast.packedGroup 4 0x3c06c80ce803b003c00c800d044604640f780b500f606e402085c4802f003c00b81c90002042c006801d07b20cc200ec38f0001005e00581fb001a13fc045401380260004006833105160e72005c00b0002041c00681308017000400580630006005c163836105060a7c17d8116802f000400582e30505002e0078003001a007c00e8017003200bc01180d504a601541b783a900160584012802100520ad410080e50c3900a6000830505c900961908023001a0cc4000828b031e041c088402386560c7200bc321003a007c0008107001e003409b8139041a0584011803f004a0a7c1268103056a005c1758635006e17b2012c00300020034198825300120c14344401d8642091c00e800d003e003c00c8003004a190c317861d02ee00a404983b6804b00341238001020e0c841988009031e0a2c00f80d50222003c00c8001004200ac01280290bc500ae10082b500f900860078019001a1914318861f0bce05dc0148165076d007e000810700c6000c2ec85db04ea089c18e81a701120a8c2ee808304ba098412f85c30bae00f405f401d81d204dc133806e802f00340508648802b09e40894011800619bc05d813d01561942007c011001e000c0098015029200740634015849a003a009c29f000209fc17a4011801e0a7c000824d0026)) (q (ReplayFast.packedGroup 3 0x404d800d0c7a194c04a82ff04e20a441e08395006a037430b4001801a00040018013056a001c0868005053e0b8c178833104a6065400d8117042202d404781f1010d00160038013000600340058331049a0b1c00281bf03dd00160068005001e02ac31e400f8026000c0068331049a0b1c00382b5001e004400b8015015618a200bc0ab0cb1002e00082f9000f002c007801701b2023c0034017801a002c31f800f0c5605dc2ea8091009208740cd839306d603fc1fb80270c3204bc2f9400b8026000c0068017053e0b8c26f833104a6006c005813901d201bc021820d00e6069a005c017001e006400e800b03f6) (q (ReplayFast.packedGroup 2 0x61a004c00700020034311811b006205ca002c001042a00340028173013a001e00080030136000400681570062092c0f882a700d100160188000800702ac0018001048a094432a8187056a0b1c04380a50065000e195800104a20004170830901360a2c0048639000a194400181470c51001612280008007) (ReplayFast.packedGroup 1 0x3001a0cc41278000800700041f3800104a200140048037056a001c001828701f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11426 : (runProg 5 (evenMask 217) (s11426,get4 s11426 0) p11426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h100 h109 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u122 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126) u128 128)
  have u123 := (R u122 (R u121 Z2949 121) 122)
  have u113 := (R u122 (R u121 Z2951 121) 122)
  have u105 := (R u122 (R u121 Z2952 121) 122)
  have u89 := (R u122 (R u121 Z2953 121) 122)
  have u106 := (R u126 (R u122 (R u121 Z2997 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2998 121) 122) 126)
  have good : Claims4 f s11426 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1554,(R (R Z4182 u84 84) u124 124),(R u122 Z6194 122)⟩,⟨(R u71 Z330 71),(R u71 Z2016 71),(R (R Z5073 u84 84) u90 90),Z7517⟩,⟨(R u80 (R u71 Z740 71) 80),Z2459,(R (R Z5351 u90 90) u127 127),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u7 Z1149 7),Z3439,(R (R Z5760 u106 106) u127 127),(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z33 65),(R u80 Z1649 80),(R Z4467 u127 127),(R u122 Z6382 122)⟩,⟨Z387,(R u100 Z2074 100),(R (R Z5146 u84 84) u124 124),Z387⟩,⟨(R u80 (R Z809 u76 76) 80),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u120 Z1217 120),Z3569,(R (R Z5810 u115 115) u127 127),(R u120 Z1217 120)⟩⟩,⟨⟨(R u65 Z70 65),(R u116 (R u100 Z1850 100) 116),(R (R Z4731 u124 124) u127 127),(R u122 Z6502 122)⟩,⟨(R u12 Z500 12),Z2233,(R (R (R Z5185 u84 84) u115 115) u124 124),(R u12 Z500 12)⟩,⟨Z938,(R u57 Z3019 57),(R (R Z5508 u124 124) u127 127),Z938⟩,⟨Z1375,Z3694,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1375⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1928,(R Z5011 u127 127),(R u122 Z6586 122)⟩,⟨(R Z647 u109 109),(R u12 Z2261 12),(R (R Z5276 u106 106) u127 127),(R Z647 u109 109)⟩,⟨Z1076,Z3317,(R (R Z5631 u109 109) u127 127),Z1076⟩,⟨Z1409,Z3784,(R u122 Z6018 122),Z1409⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1580,(R (R Z4276 u90 90) u106 106),(R u122 Z6214 122)⟩,⟨Z334,(R u71 Z2022 71),(R (R (R Z5086 u84 84) u90 90) u124 124),Z334⟩,⟨(R u71 Z748 71),(R (R Z2501 u110 110) u128 128),(R (R Z5375 u90 90) u106 106),(R u71 Z748 71)⟩,⟨(R u71 Z1165 71),Z3458,(R (R Z5773 u106 106) u127 127),(R u71 Z1165 71)⟩⟩,⟨⟨(R u1 Z38 1),(R u65 Z1698 65),(R (R Z4586 u106 106) u127 127),(R u122 Z6410 122)⟩,⟨Z440,(R u57 Z2089 57),(R (R (R Z5155 u84 84) u106 106) u124 124),Z440⟩,⟨(R u65 Z843 65),(R u120 (R u117 Z2855 117) 120),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u65 Z843 65)⟩,⟨(R u120 Z1228 120),Z3613,(R (R Z5822 u109 109) u127 127),(R u120 Z1228 120)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u116 (R u100 Z1858 100) 116),(R (R Z4915 u84 84) u114 114),(R u122 Z6518 122)⟩,⟨(R Z541 u76 76),(R Z2240 u123 123),(R Z5199 u90 90),(R Z541 u76 76)⟩,⟨(R (R Z967 u84 84) u115 115),(R u57 Z3030 57),(R (R Z5549 u106 106) u124 124),(R (R Z967 u84 84) u115 115)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3712,(R u122 Z5966 122),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z267,(R (R Z1975 u110 110) u118 118),(R (R Z5020 u106 106) u127 127),(R u122 Z6614 122)⟩,⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z2402,(R (R Z5301 u114 114) u124 124),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1105,Z3351,(R (R Z5645 u115 115) u124 124),Z1105⟩,⟨(R u12 Z1413 12),Z3854,(R u122 Z6102 122),(R u12 Z1413 12)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1585,(R (R Z4310 u90 90) u127 127),(R u122 Z6350 122)⟩,⟨(R u7 Z340 7),(R (R Z2055 u36 36) u56 56),(R Z5091 u84 84),(R u7 Z340 7)⟩,⟨(R u80 Z788 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5383 u90 90),(R u80 Z788 80)⟩,⟨(R u71 Z1172 71),Z3545,(R (R (R Z5782 u106 106) u115 115) u127 127),(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1734 u36 36),(R Z4667 u124 124),(R u122 Z6426 122)⟩,⟨(R u12 Z456 12),(R (R Z2161 u46 46) u58 58),(R (R Z5163 u84 84) u124 124),(R u12 Z456 12)⟩,⟨Z877,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z5441 u124 124),Z877⟩,⟨(R u57 Z1248 57),Z3644,(R (R (R Z5837 u109 109) u124 124) u127 127),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u116 (R u100 Z1864 100) 116),(R Z4936 u127 127),(R u122 Z6542 122)⟩,⟨(R u12 Z555 12),Z2245,Z5209,(R u12 Z555 12)⟩,⟨Z973,(R u64 Z3220 64),(R Z5571 u127 127),Z973⟩,⟨Z1398,Z3741,(R u122 Z5986 122),Z1398⟩⟩,⟨⟨Z287,(R u7 Z1984 7),(R Z5041 u127 127),(R u122 Z6642 122)⟩,⟨(R u7 Z719 7),Z2432,(R Z5318 u90 90),(R u7 Z719 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z3375,(R Z5724 u127 127),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z3866,(R u122 Z6130 122),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1604 u127 127),(R Z4419 u127 127),(R u122 Z6366 122)⟩,⟨(R u80 (R u71 Z362 71) 80),(R u120 Z2064 120),(R Z5102 u84 84),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u80 Z800 80),(R Z2635 u52 52),(R (R (R Z5395 u90 90) u109 109) u124 124),(R u80 Z800 80)⟩,⟨(R Z1206 u56 56),Z3563,(R Z5796 u114 114),(R Z1206 u56 56)⟩⟩,⟨⟨(R u65 Z66 65),(R u100 Z1793 100),(R (R Z4691 u114 114) u127 127),(R u122 Z6454 122)⟩,⟨(R (R Z491 u90 90) u106 106),Z2196,(R (R Z5176 u84 84) u124 124),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R u57 Z2945 57),(R Z5479 u124 124),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1341,Z3663,(R (R Z5846 u115 115) u127 127),Z1341⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u117 Z1900 117),(R (R Z4951 u90 90) u127 127),(R u122 Z6566 122)⟩,⟨Z599,(R u12 Z2252 12),(R Z5234 u127 127),Z599⟩,⟨(R u117 Z1056 117),(R u64 (R u62 Z3268 62) 64),(R Z5607 u127 127),(R u117 Z1056 117)⟩,⟨Z1405,Z3776,(R u122 Z6002 122),Z1405⟩⟩,⟨⟨Z295,(R u7 Z1996 7),(R (R Z5056 u124 124) u127 127),(R u122 Z6690 122)⟩,⟨(R u7 Z725 7),(R (R Z2451 u109 109) u127 127),(R (R Z5330 u90 90) u106 106),(R u7 Z725 7)⟩,⟨(R u7 Z1137 7),Z3384,(R (R Z5746 u115 115) u127 127),(R u7 Z1137 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z4060 u90 90),(R u122 Z6154 122),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1557,(R (R Z4184 u84 84) u124 124),(R u122 Z6198 122)⟩,⟨(R u71 Z331 71),(R u71 Z2018 71),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u71 Z331 71)⟩,⟨(R u71 Z742 71),(R u64 Z2471 64),(R (R Z5372 u90 90) u127 127),(R u71 Z742 71)⟩,⟨(R u71 Z1158 71),Z3443,(R (R (R Z5767 u106 106) u109 109) u127 127),(R u71 Z1158 71)⟩⟩,⟨⟨Z35,(R (R Z1654 u94 94) u128 128),(R Z4554 u106 106),(R u122 Z6386 122)⟩,⟨(R u1 Z392 1),(R u120 (R u100 Z2075 100) 120),(R (R Z5147 u84 84) u127 127),(R u1 Z392 1)⟩,⟨Z811,Z2825,(R (R (R Z5407 u90 90) u114 114) u127 127),Z811⟩,⟨Z1222,Z3570,(R (R Z5816 u124 124) u127 127),Z1222⟩⟩,⟨⟨(R u65 Z71 65),(R u116 (R u100 Z1852 100) 116),(R Z4904 u84 84),(R u122 Z6506 122)⟩,⟨(R u12 Z503 12),(R (R Z2236 u105 105) u123 123),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u12 Z503 12)⟩,⟨Z940,(R u57 Z3020 57),(R Z5515 u114 114),Z940⟩,⟨(R Z1388 u89 89),Z3696,(R u122 Z5954 122),(R Z1388 u89 89)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1937,(R Z5012 u106 106),(R u122 Z6602 122)⟩,⟨Z652,(R u100 Z2273 100),(R Z5279 u114 114),Z652⟩,⟨Z1077,Z3318,(R Z5636 u124 124),Z1077⟩,⟨(R u12 Z1410 12),Z3824,(R u122 Z6046 122),(R u12 Z1410 12)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1581,(R (R Z4306 u90 90) u124 124),(R u122 Z6218 122)⟩,⟨(R u7 Z335 7),(R u71 Z2023 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z335 7)⟩,⟨(R u71 Z749 71),(R u57 Z2509 57),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u71 Z749 71)⟩,⟨(R u71 Z1167 71),Z3498,(R (R (R Z5777 u106 106) u114 114) u124 124),(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z39 1),Z1712,(R Z4618 u127 127),(R u122 Z6414 122)⟩,⟨(R u12 Z452 12),Z2151,(R (R (R Z5156 u84 84) u106 106) u127 127),(R u12 Z452 12)⟩,⟨(R u65 Z849 65),(R u120 (R u116 Z2910 116) 120),(R Z5425 u114 114),(R u65 Z849 65)⟩,⟨(R Z1229 u84 84),Z3620,(R (R (R Z5827 u109 109) u114 114) u127 127),(R Z1229 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u116 (R u100 Z1860 100) 116),(R (R Z4920 u84 84) u127 127),(R u122 Z6522 122)⟩,⟨(R Z544 u76 76),(R (R Z2241 u105 105) u123 123),(R (R Z5206 u90 90) u124 124),(R Z544 u76 76)⟩,⟨(R (R Z968 u84 84) u115 115),(R u57 Z3032 57),(R (R Z5550 u106 106) u127 127),(R (R Z968 u84 84) u115 115)⟩,⟨Z1394,Z3713,(R u122 Z5974 122),Z1394⟩⟩,⟨⟨Z268,(R (R Z1976 u110 110) u118 118),(R Z5027 u124 124),(R u122 Z6618 122)⟩,⟨(R u80 Z680 80),Z2404,(R (R Z5302 u114 114) u127 127),(R u80 Z680 80)⟩,⟨Z1108,Z3353,(R (R Z5646 u115 115) u127 127),Z1108⟩,⟨(R u12 Z1414 12),Z3859,(R u122 Z6114 122),(R u12 Z1414 12)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1601 u127 127),(R (R Z4311 u90 90) u127 127),(R u122 Z6354 122)⟩,⟨(R u7 Z341 7),(R u120 Z2059 120),(R Z5093 u84 84),(R u7 Z341 7)⟩,⟨(R u80 Z794 80),Z2629,(R (R Z5384 u90 90) u114 114),(R u80 Z794 80)⟩,⟨(R u71 Z1174 71),Z3547,(R (R (R Z5788 u106 106) u124 124) u127 127),(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1763 u106 106) u114 114),(R Z4670 u127 127),(R u122 Z6430 122)⟩,⟨Z459,(R (R Z2162 u46 46) u58 58),(R (R Z5164 u84 84) u127 127),Z459⟩,⟨Z879,(R u57 Z2939 57),(R Z5442 u127 127),Z879⟩,⟨(R (R Z1310 u30 30) u58 58),Z3645,(R (R Z5841 u114 114) u124 124),(R (R Z1310 u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u100 Z1866 100),(R (R Z4942 u90 90) u106 106),(R u122 Z6550 122)⟩,⟨(R u12 Z561 12),(R u12 Z2246 12),(R Z5216 u114 114),(R u12 Z561 12)⟩,⟨Z976,Z3231,(R (R Z5576 u114 114) u127 127),Z976⟩,⟨(R u12 Z1402 12),Z3756,(R u122 Z5990 122),(R u12 Z1402 12)⟩⟩,⟨⟨Z289,(R u7 Z1986 7),(R (R Z5046 u114 114) u127 127),(R u122 Z6658 122)⟩,⟨(R u7 Z720 7),(R (R Z2448 u109 109) u127 127),(R (R Z5321 u90 90) u114 114),(R u7 Z720 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z3378,(R Z5737 u127 127),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1461,Z3868,(R u122 Z6134 122),Z1461⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1605 u127 127),(R Z4462 u124 124),(R u122 Z6370 122)⟩,⟨(R u80 (R u71 Z365 71) 80),(R u120 (R u100 Z2068 100) 120),(R (R Z5114 u84 84) u127 127),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u80 Z804 80),(R u117 Z2761 117),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u80 Z804 80)⟩,⟨(R Z1207 u56 56),Z3564,(R Z5800 u124 124),(R Z1207 u56 56)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1817 u115 115),(R (R Z4704 u115 115) u124 124),(R u122 Z6478 122)⟩,⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z2198,(R (R Z5177 u84 84) u127 127),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u57 Z2946 57),(R Z5493 u127 127),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1358,Z3689,(R (R Z5852 u124 124) u127 127),Z1358⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1919 u109 109),(R Z4965 u127 127),(R u122 Z6570 122)⟩,⟨Z609,Z2254,(R Z5246 u127 127),Z609⟩,⟨(R u117 Z1058 117),(R u64 (R u62 Z3276 62) 64),(R (R Z5615 u106 106) u124 124),(R u117 Z1058 117)⟩,⟨(R u12 Z1406 12),Z3780,(R u122 Z6006 122),(R u12 Z1406 12)⟩⟩,⟨⟨(R u7 Z317 7),(R u7 Z1997 7),(R Z5058 u84 84),(R u122 Z6698 122)⟩,⟨(R u80 (R u71 Z733 71) 80),(R Z2452 u127 127),(R (R Z5338 u90 90) u124 124),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u7 Z1139 7),Z3385,(R Z5754 u106 106),(R u7 Z1139 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z4084 u106 106),(R u122 Z6158 122),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1560,(R (R Z4186 u84 84) u127 127),(R u122 Z6202 122)⟩,⟨(R u71 Z332 71),(R u71 Z2019 71),(R (R Z5079 u84 84) u90 90),(R u71 Z332 71)⟩,⟨(R u71 Z745 71),(R u80 Z2487 80),(R (R Z5373 u90 90) u106 106),(R u71 Z745 71)⟩,⟨(R u71 Z1161 71),Z3454,(R (R Z5768 u106 106) u114 114),(R u71 Z1161 71)⟩⟩,⟨⟨(R u1 Z36 1),(R u1 Z1663 1),(R (R Z4582 u106 106) u124 124),(R u122 Z6390 122)⟩,⟨(R u65 Z415 65),(R u120 Z2076 120),(R (R Z5148 u84 84) u106 106),(R u65 Z415 65)⟩,⟨(R u1 Z814 1),(R Z2850 u56 56),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u1 Z814 1)⟩,⟨(R u120 Z1223 120),Z3589,(R (R Z5817 u109 109) u114 114),(R u120 Z1223 120)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u116 (R u100 Z1854 100) 116),(R (R Z4905 u84 84) u90 90),(R u122 Z6510 122)⟩,⟨Z535,(R (R Z2238 u105 105) u123 123),(R Z5193 u90 90),Z535⟩,⟨(R Z964 u84 84),(R u57 Z3021 57),(R Z5519 u124 124),(R Z964 u84 84)⟩,⟨(R (R Z1389 u89 89) u123 123),Z3708,(R u122 Z5958 122),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z1971 u110 110) u118 118),(R (R Z5015 u106 106) u114 114),(R u122 Z6606 122)⟩,⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5296 u124 124),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1088,Z3319,(R Z5637 u127 127),Z1088⟩,⟨(R u12 Z1411 12),Z3830,(R u122 Z6062 122),(R u12 Z1411 12)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1582,(R (R Z4307 u90 90) u124 124),(R u122 Z6222 122)⟩,⟨(R u7 Z337 7),(R Z2052 u36 36),(R Z5088 u84 84),(R u7 Z337 7)⟩,⟨(R u71 Z751 71),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u71 Z751 71)⟩,⟨(R u71 Z1169 71),Z3501,(R (R (R Z5778 u106 106) u114 114) u127 127),(R u71 Z1169 71)⟩⟩,⟨⟨(R u1 Z42 1),Z1729,(R (R Z4643 u109 109) u124 124),(R u122 Z6418 122)⟩,⟨(R u12 Z453 12),(R (R Z2157 u46 46) u58 58),(R Z5158 u84 84),(R u12 Z453 12)⟩,⟨Z864,(R u120 (R u116 Z2911 116) 120),(R Z5429 u124 124),Z864⟩,⟨(R u57 Z1239 57),Z3633,(R (R (R Z5830 u109 109) u115 115) u124 124),(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u116 (R u100 Z1861 100) 116),(R Z4921 u90 90),(R u122 Z6534 122)⟩,⟨(R u12 Z548 12),Z2242,(R (R Z5207 u90 90) u127 127),(R u12 Z548 12)⟩,⟨(R Z969 u115 115),(R u57 Z3033 57),(R (R Z5565 u109 109) u127 127),(R Z969 u115 115)⟩,⟨Z1396,Z3715,(R u122 Z5978 122),Z1396⟩⟩,⟨⟨Z269,Z1977,(R Z5028 u127 127),(R u122 Z6634 122)⟩,⟨(R u80 Z689 80),Z2407,(R (R Z5305 u115 115) u124 124),(R u80 Z689 80)⟩,⟨(R (R Z1124 u94 94) u118 118),Z3357,(R (R Z5652 u124 124) u127 127),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z3861,(R u122 Z6118 122),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1602 u127 127),(R Z4366 u127 127),(R u122 Z6358 122)⟩,⟨(R u7 Z344 7),(R u100 Z2061 100),(R (R Z5100 u84 84) u124 124),(R u7 Z344 7)⟩,⟨(R u80 Z798 80),Z2632,(R (R Z5388 u90 90) u124 124),(R u80 Z798 80)⟩,⟨(R u71 Z1175 71),Z3550,(R (R Z5790 u109 109) u114 114),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1787 u36 36),(R (R Z4686 u114 114) u124 124),(R u122 Z6434 122)⟩,⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z2189,(R (R (R Z5170 u84 84) u109 109) u124 124),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z882,(R u57 Z2940 57),(R Z5463 u127 127),Z882⟩,⟨(R (R Z1311 u30 30) u58 58),Z3649,(R (R Z5842 u114 114) u127 127),(R (R Z1311 u30 30) u58 58)⟩⟩,⟨⟨(R Z164 u36 36),Z1871,(R (R Z4946 u90 90) u114 114),(R u122 Z6554 122)⟩,⟨(R u12 Z562 12),Z2248,(R Z5221 u127 127),(R u12 Z562 12)⟩,⟨Z982,(R u64 (R u62 Z3265 62) 64),(R (R Z5579 u115 115) u124 124),Z982⟩,⟨Z1403,Z3763,(R u122 Z5994 122),Z1403⟩⟩,⟨⟨Z291,(R u7 Z1990 7),(R (R Z5049 u115 115) u124 124),(R u122 Z6674 122)⟩,⟨(R u7 Z722 7),(R Z2449 u109 109),(R (R Z5325 u90 90) u124 124),(R u7 Z722 7)⟩,⟨(R u7 Z1132 7),Z3380,(R (R Z5742 u114 114) u127 127),(R u7 Z1132 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3875,(R u122 Z6142 122),(R (R Z1470 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1606,(R Z4463 u124 124),(R u122 Z6374 122)⟩,⟨(R u80 (R u71 Z368 71) 80),(R u120 Z2070 120),(R (R Z5125 u84 84) u124 124),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u80 (R Z805 u76 76) 80),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z5401 u90 90) u124 124),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1210,Z3566,(R (R Z5805 u114 114) u124 124),Z1210⟩⟩,⟨⟨(R u65 Z68 65),(R u116 (R u100 Z1847 100) 116),(R (R Z4706 u115 115) u127 127),(R u122 Z6494 122)⟩,⟨Z493,Z2207,(R (R (R Z5181 u84 84) u114 114) u124 124),Z493⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R u57 Z2947 57),(R (R Z5498 u114 114) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1372,Z3690,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1372⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1924,(R Z4978 u127 127),(R u122 Z6574 122)⟩,⟨Z620,(R u12 Z2255 12),(R Z5270 u106 106),Z620⟩,⟨(R u117 Z1064 117),(R u64 (R u62 Z3277 62) 64),(R (R Z5616 u106 106) u127 127),(R u117 Z1064 117)⟩,⟨Z1407,Z3782,(R u122 Z6010 122),Z1407⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z2007 71),(R (R Z5071 u84 84) u124 124),Z7086⟩,⟨(R u80 (R u71 Z736 71) 80),(R (R Z2453 u109 109) u127 127),(R (R Z5339 u90 90) u127 127),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u7 Z1143 7),Z3388,(R (R Z5755 u106 106) u114 114),(R u7 Z1143 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4115 u124 124),(R u122 Z6178 122),(R (R Z1497 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1566,(R (R Z4187 u84 84) u127 127),(R u122 Z6210 122)⟩,⟨(R u71 Z333 71),(R u71 Z2021 71),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u71 Z333 71)⟩,⟨(R u71 Z746 71),(R u80 Z2498 80),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u71 Z746 71)⟩,⟨(R u71 Z1163 71),Z3456,(R (R Z5772 u106 106) u124 124),(R u71 Z1163 71)⟩⟩,⟨⟨(R u1 Z37 1),(R u1 Z1672 1),(R (R Z4583 u106 106) u124 124),(R u122 Z6406 122)⟩,⟨(R u65 Z424 65),(R u57 Z2086 57),(R (R Z5150 u84 84) u106 106),(R u65 Z424 65)⟩,⟨(R u65 Z840 65),(R u120 (R u117 Z2854 117) 120),(R (R (R Z5411 u90 90) u115 115) u127 127),(R u65 Z840 65)⟩,⟨(R u120 Z1224 120),Z3593,(R (R Z5821 u109 109) u124 124),(R u120 Z1224 120)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u116 (R u100 Z1856 100) 116),(R (R Z4911 u84 84) u106 106),(R u122 Z6514 122)⟩,⟨(R Z540 u76 76),(R (R Z2239 u105 105) u123 123),(R (R Z5198 u90 90) u106 106),(R Z540 u76 76)⟩,⟨(R (R Z966 u84 84) u115 115),(R u57 Z3022 57),(R Z5541 u127 127),(R (R Z966 u84 84) u115 115)⟩,⟨(R (R Z1390 u89 89) u123 123),Z3710,(R u122 Z5962 122),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z1974 u110 110) u118 118),(R (R Z5019 u106 106) u124 124),(R u122 Z6610 122)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z2320 u46 46) u61 61),(R Z5297 u127 127),(R (R Z677 u30 30) u46 46)⟩,⟨Z1103,Z3326,(R (R Z5642 u114 114) u127 127),Z1103⟩,⟨Z1412,Z3833,(R u122 Z6078 122),Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1584,(R (R Z4308 u90 90) u124 124),(R u122 Z6254 122)⟩,⟨(R u7 Z338 7),(R (R Z2053 u36 36) u56 56),(R Z5089 u84 84),(R u7 Z338 7)⟩,⟨(R u80 Z787 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u80 Z787 80)⟩,⟨(R u71 Z1171 71),Z3505,(R (R (R Z5781 u106 106) u115 115) u124 124),(R u71 Z1171 71)⟩⟩,⟨⟨(R u1 Z45 1),Z1732,(R Z4666 u124 124),(R u122 Z6422 122)⟩,⟨(R u12 Z454 12),(R (R Z2159 u46 46) u58 58),(R (R Z5159 u84 84) u114 114),(R u12 Z454 12)⟩,⟨Z875,(R u120 (R u116 Z2923 116) 120),(R Z5437 u114 114),Z875⟩,⟨(R u57 Z1242 57),Z3642,(R (R (R Z5831 u109 109) u115 115) u127 127),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u116 (R u100 Z1863 100) 116),(R Z4931 u114 114),(R u122 Z6538 122)⟩,⟨(R u12 Z550 12),Z2243,Z5208,(R u12 Z550 12)⟩,⟨Z971,(R (R Z3095 u52 52) u58 58),(R Z5570 u124 124),Z971⟩,⟨(R u12 Z1397 12),Z3735,(R u122 Z5982 122),(R u12 Z1397 12)⟩⟩,⟨⟨Z270,(R u7 Z1981 7),(R Z5040 u124 124),(R u122 Z6638 122)⟩,⟨(R (R Z703 u94 94) u110 110),Z2413,(R Z5314 u90 90),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1126 u94 94) u118 118),Z3359,(R (R Z5716 u106 106) u127 127),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z3862,(R u122 Z6126 122),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1603 u127 127),(R Z4418 u127 127),(R u122 Z6362 122)⟩,⟨(R u71 Z361 71),(R u120 (R u100 Z2062 100) 120),(R (R Z5101 u84 84) u127 127),(R u71 Z361 71)⟩,⟨(R u80 Z799 80),Z2633,(R (R Z5389 u90 90) u127 127),(R u80 Z799 80)⟩,⟨(R Z1205 u56 56),Z3551,(R (R Z5794 u109 109) u124 124),(R Z1205 u56 56)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1788 u36 36),(R (R Z4690 u114 114) u127 127),(R u122 Z6438 122)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z2194,(R (R (R Z5171 u84 84) u109 109) u127 127),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z911 u84 84) u90 90),(R u57 Z2941 57),(R (R Z5472 u106 106) u127 127),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1314 u30 30) u58 58),Z3651,(R (R Z5845 u115 115) u124 124),(R (R Z1314 u30 30) u58 58)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z1894 u53 53),(R (R Z4950 u90 90) u124 124),(R u122 Z6558 122)⟩,⟨(R (R u12 Z569 12) u16 16),(R u12 Z2249 12),Z5222,(R (R u12 Z569 12) u16 16)⟩,⟨Z1023,(R u64 (R u62 Z3267 62) 64),(R (R Z5586 u124 124) u127 127),Z1023⟩,⟨(R u12 Z1404 12),Z3775,(R u122 Z5998 122),(R u12 Z1404 12)⟩⟩,⟨⟨Z293,(R u7 Z1995 7),(R (R Z5050 u115 115) u127 127),(R u122 Z6678 122)⟩,⟨(R u7 Z723 7),(R (R Z2450 u109 109) u127 127),(R (R Z5326 u90 90) u127 127),(R u7 Z723 7)⟩,⟨(R u7 Z1135 7),Z3382,(R (R Z5745 u115 115) u124 124),(R u7 Z1135 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3881,(R u122 Z6150 122),(R (R Z1472 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u80 Z1638 80),(R Z4466 u127 127),(R u122 Z6378 122)⟩,⟨(R u80 (R u71 Z369 71) 80),(R u120 (R u100 Z2073 100) 120),(R (R Z5126 u84 84) u127 127),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u80 (R Z806 u76 76) 80),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z5402 u90 90) u127 127),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u120 Z1212 120),Z3568,(R (R Z5806 u114 114) u127 127),(R u120 Z1212 120)⟩⟩,⟨⟨(R u65 Z69 65),(R u100 Z1849 100),(R (R Z4730 u124 124) u127 127),(R u122 Z6498 122)⟩,⟨(R u12 Z497 12),Z2224,(R (R (R Z5182 u84 84) u114 114) u127 127),(R u12 Z497 12)⟩,⟨Z926,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5501 u115 115) u124 124),Z926⟩,⟨Z1373,Z3691,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1373⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1925,(R Z4990 u127 127),(R u122 Z6582 122)⟩,⟨Z628,(R u12 Z2258 12),(R (R Z5275 u106 106) u124 124),Z628⟩,⟨(R u117 Z1067 117),(R u64 (R u62 Z3280 62) 64),(R (R Z5630 u109 109) u124 124),(R u117 Z1067 117)⟩,⟨(R u12 Z1408 12),Z3783,(R u122 Z6014 122),(R u12 Z1408 12)⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z2012 71),(R (R Z5072 u84 84) u127 127),Z7094⟩,⟨(R u80 (R u71 Z739 71) 80),Z2454,(R (R Z5350 u90 90) u124 124),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u7 Z1146 7),Z3390,(R (R Z5759 u106 106) u124 124),(R u7 Z1146 7)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z4118 u127 127),(R u122 Z6190 122),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11426 ok11426)
