import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s34369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117656804704342) (lf 57349) (lf 57349)) (node (lf 6509830161) (lf 12080513130) (lf 6509830161) (lf 6509830161)) (node (lf 8707854109071898132676) (lf 1103469879568367636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105581) (lf 666609715362562060) (lf 2105581) (lf 2105581))) (node (node (lf 352267) (lf 98966247882776) (lf 352267) (lf 352267)) (node (lf 1515697) (lf 116560715825236) (lf 1515697) (lf 1515697)) (node (lf 9003002017000365523092) (lf 138001058627616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326241) (lf 936849888703545382) (lf 3326241) (lf 3326241))) (node (node (lf 3422740499) (lf 12081004656) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 116555346903124) (lf 12282388627) (lf 12282388627)) (node (lf 105785658228184424664121374) (lf 1130517867088445482) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211615)) (node (node (lf 10330573015638421438472) (lf 954863188640956470) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033730115) (lf 8456585318) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574799) (lf 134705073340486) (lf 69826572574799) (lf 69826572574799)) (lf 83571944439832))) (node (node (node (lf 1597573) (lf 123154362876000) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 102266796228662) (lf 6644097059) (lf 6644097059)) (node (lf 14027448523) (lf 1103512760522489876) (lf 14027448523) (lf 14027448523)) (node (lf 3252619) (lf 720657310145576980) (lf 3252619) (lf 3252619))) (node (node (lf 385041) (lf 7822338305145354944536) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 12483166314) (lf 97318390292645) (lf 97318390292645)) (node (lf 135254360342678) (lf 1103475378200330276) (lf 135254360342678) (lf 135254360342678)) (node (lf 3178801) (lf 111063023157322) (lf 3178801) (lf 3178801))) (node (node (lf 117108257235091) (lf 12483657830) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 981902374564741206) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 134701986283568) (lf 1843297) (lf 1843297)) (lf 3424615)) (node (node (lf 1269787) (lf 12483723390) (lf 1269787) (lf 1269787)) (node (lf 14295802051) (lf 1103472077786349576) (lf 14295802051) (lf 14295802051)) (node (lf 62129856716849) (lf 138004682096728) (lf 62129856716849) (lf 62129856716849)) (lf 117659824873558))) (node (node (node (lf 2483200005) (lf 8053899275) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 963870382929657910) (lf 11611185285) (lf 11611185285)) (node (lf 14027448525) (lf 1130514567211335702) (lf 14027448525) (lf 14027448525)) (node (lf 3195149) (lf 792716003695263766) (lf 3195149) (lf 3195149))) (node (node (lf 1433735) (lf 963853890657894424) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 963882478497087564) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 1130525563267301412) (lf 1794139) (lf 1794139)) (lf 3227973)) (node (node (lf 47832447000599) (lf 116559776251988) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 117655798153302) (lf 12416639129) (lf 12416639129)) (node (lf 1013431976714698912) (lf 16845832280) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391859)) (node (node (lf 14832279693) (lf 116560313008212) (lf 14832279693) (lf 14832279693)) (node (lf 13960249480) (lf 1103492968507588616) (lf 13960249480) (lf 13960249480)) (node (lf 2023651) (lf 8191029983444245594120) (lf 2023651) (lf 2023651)) (lf 1008906381149601846))) (node (node (node (lf 319495) (lf 963864888458526744) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 100064014680118) (lf 12416508069) (lf 12416508069)) (node (lf 14295916739) (lf 1130511268944838682) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 101165807747104) (lf 3211543) (lf 3211543))) (node (node (lf 5436219409) (lf 83569998086168) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 8265105231896812109908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101305037) (lf 1130517866820010022) (lf 15101305037) (lf 15101305037)) (lf 3375445)) (node (node (lf 7896026205551489900678) (lf 11543560292) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11732696719070564040734) (lf 123152416669792) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 65427854647335) (lf 1103512763341062206) (lf 65427854647335) (lf 65427854647335)) (lf 3473791)) (node (node (lf 10805829787) (lf 119858848055386) (lf 10805829787) (lf 10805829787)) (node (lf 119860459299010) (lf 1130494775330652172) (lf 119860459299010) (lf 119860459299010)) (node (lf 8523800679) (lf 8781505937789120135176) (lf 8523800679) (lf 8523800679)) (lf 963886877550231636)))) (node (node (node (node (lf 548869) (lf 117656804851798) (lf 548869) (lf 548869)) (node (lf 123705863954585) (lf 12080627824) (lf 123705863954585) (lf 123705863954585)) (node (lf 8707854109071898083468) (lf 1130496974890811412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153058959936815324) (lf 8191020978444014092300) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 9887797105876965343236) (lf 98966248079384) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1400875) (lf 1008926175781453914) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 1130511269347491872) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309861) (lf 8781505954281794551846) (lf 3309861) (lf 3309861))) (node (node (lf 12013707411) (lf 918834391085056054) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319140) (lf 116555346919508) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195727) (lf 1103512761998884906) (lf 123710025195727) (lf 123710025195727)) (lf 3342687)) (node (node (lf 88520954929289) (lf 100067638558774) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624713411) (lf 8456700010) (lf 13624713411) (lf 13624713411)) (node (lf 61030076833839) (lf 1103496271471706186) (lf 61030076833839) (lf 61030076833839)) (lf 12081004555))) (node (node (node (lf 1335443) (lf 123154363039840) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 918834386253217846) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 1130491477466808342) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 999880487445659668) (lf 3318163) (lf 3318163))) (node (node (lf 647179) (lf 8265096191712208519192) (lf 647179) (lf 647179)) (node (lf 130304007577741) (lf 12483281008) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882133) (lf 134702523777060) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326257) (lf 130854232637528) (lf 3326257) (lf 3326257))) (node (node (lf 10268876933) (lf 12483657854) (lf 10268876933) (lf 10268876933)) (node (lf 105015642841239) (lf 1008923972329013334) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287299617) (lf 1103512762401538096) (lf 53332287299617) (lf 53332287299617)) (lf 3441003)) (node (node (lf 1270064574753816586) (lf 1008918478797406284) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 954875284410613892) (lf 1103475376321282056) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 202317723467824) (lf 8781280757807751200776) (lf 202317723467824) (lf 202317723467824)) (lf 12080431115))) (node (node (node (lf 10000343173) (lf 9060728938) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 981884781036519478) (lf 1368103) (lf 1368103)) (node (lf 14027432081) (lf 1103503964563554326) (lf 14027432081) (lf 14027432081)) (node (lf 3326221) (lf 101165136805910) (lf 3326221) (lf 3326221))) (node (node (lf 1695919) (lf 981868288362102808) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 112157300392012) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224209946) (lf 1103478676869480486) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227975)) (node (node (lf 84023517438318590189256710) (lf 117659287715926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 1008926171352268890) (lf 105015911276699) (lf 105015911276699)) (node (lf 1153045214430625952) (lf 138004682702958) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3424633)) (node (node (lf 120957017686156) (lf 981902378591273046) (lf 120957017686156) (lf 120957017686156)) (node (lf 58829979639883) (lf 134699301928968) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 828750301493461000) (lf 2056371) (lf 2056371)) (lf 117660227526742))) (node (node (node (lf 1368199) (lf 94568201404440) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 100063612108854) (lf 11879637129) (lf 11879637129)) (node (lf 14430134419) (lf 137999044771866) (lf 14430134419) (lf 14430134419)) (node (lf 3326231) (lf 999887084515426336) (lf 3326231) (lf 3326231))) (node (node (lf 14026940557) (lf 83571340296216) (lf 14026940557) (lf 14026940557)) (node (lf 1369155862660497424) (lf 963886876006727764) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1810637) (lf 1130525563401519142) (lf 1810637) (lf 1810637)) (lf 3490133)) (node (node (lf 13745439023113) (lf 11543756900) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015844192430) (lf 123153759010912) (lf 105015844192430) (lf 105015844192430)) (node (lf 61030076604459) (lf 1103492972534120516) (lf 61030076604459) (lf 61030076604459)) (lf 819738704125280280)) (node (node (lf 10671579287) (lf 123157382824032) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921869) (lf 134702523580428) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 999873890375893000) (lf 7986667575) (lf 7986667575)) (lf 116555078336523)))) (node (node (node (node (lf 548875) (lf 119855827992666) (lf 548875) (lf 548875)) (node (lf 123705863905425) (lf 963872587053187126) (lf 123705863905425) (lf 123705863905425)) (node (lf 6376005711) (lf 138001058529300) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563509310) (lf 936849886958714892) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 13758505101) (lf 819738701776470040) (lf 13758505101) (lf 13758505101)) (node (lf 10994736874783047434250) (lf 119859250708570) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 103367511432038939215151174) (lf 1130514567882424352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260711) (lf 101166881636400) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 100067101720630) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296204436) (lf 116555749605460) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245099727) (lf 1103486374122078256) (lf 122610245099727) (lf 122610245099727)) (lf 3514795)) (node (node (lf 101715631349909) (lf 112162669756492) (lf 101715631349909) (lf 101715631349909)) (node (lf 15235375299) (lf 1103463281693196296) (lf 15235375299) (lf 15235375299)) (node (lf 110620845065368920025317422) (lf 1130534361910591562) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 11543592971))) (node (node (node (lf 1089541) (lf 9060614244) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 954863183272247350) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62127843434573) (lf 1103478675795738646) (lf 62127843434573) (lf 62127843434573)) (node (lf 3383707) (lf 720658408449245206) (lf 3383707) (lf 3383707))) (node (node (lf 647199) (lf 954846691403137048) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 954875278705459276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426882073) (lf 1103489671851704356) (lf 66526426882073) (lf 66526426882073)) (lf 3244351)) (node (node (lf 117110136316053) (lf 112161729790028) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 117655798054998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401054597152) (lf 134703329247300) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3285391)) (node (node (lf 14698373275) (lf 112162266546252) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 134702523547656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 679987) (lf 8781316786604770230280) (lf 679987) (lf 679987)) (lf 12080701552))) (node (node (node (lf 11074117765) (lf 8456699911) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1008906378935009334) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839167571) (lf 1130493676758532122) (lf 5839167571) (lf 5839167571)) (node (lf 3260687) (lf 999881586957287446) (lf 3260687) (lf 3260687))) (node (node (lf 2214731789) (lf 1008889886931681304) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 112158239932492) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956933029675162) (lf 1103486373450989606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162443)) (node (node (lf 100615582834835) (lf 119858311020634) (lf 100615582834835) (lf 100615582834835)) (node (lf 1126004372998013082) (lf 119854284456026) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181492323) (lf 138001460543550) (lf 7181492323) (lf 7181492323)) (lf 3539321)) (node (node (lf 4228128799) (lf 117659824685142) (lf 4228128799) (lf 4228128799)) (node (lf 99740291233317385788735498) (lf 1103512759717183496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 8781370829800298774536) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12483117063))) (node (node (node (lf 1188959098322862084) (lf 819754098428919832) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368201) (lf 112162669117516) (lf 1368201) (lf 1368201)) (node (lf 1531272257522516036) (lf 1103472079396962336) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195163) (lf 90165859631140) (lf 3195163) (lf 3195163))) (node (node (lf 11879587985) (lf 12483723436) (lf 11879587985) (lf 11879587985)) (node (lf 3691405331) (lf 981901273845153876) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701915) (lf 134702523826218) (lf 69825498701915) (lf 69825498701915)) (lf 3227993)) (node (node (lf 48929945346057) (lf 11543756902) (lf 48929945346057) (lf 48929945346057)) (node (lf 860289795624386718) (lf 8456552548) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15906480301) (lf 1103512763743715396) (lf 15906480301) (lf 15906480301)) (lf 963853892201398296)) (node (node (lf 14966579351) (lf 12080463972) (lf 14966579351) (lf 14966579351)) (node (lf 114912724082885) (lf 1130514566540247052) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161176) (lf 5903624713299868942348) (lf 206716307161176) (lf 206716307161176)) (lf 116557293224020)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855223881739) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 102266796032054) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 1130514567077117972) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 828744804740546580) (lf 3187075) (lf 3187075))) (node (node (lf 918828891648401540) (lf 102264782749720) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95669055742114) (lf 12483166308) (lf 95669055742114) (lf 95669055742114)) (node (lf 135804653068439) (lf 1130525562998865952) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195179) (lf 1071961177267748926) (lf 3195179) (lf 3195179))) (node (node (lf 1243006692703223812) (lf 117660227829846) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11437512784544503578662) (lf 116556689178708) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708973726) (lf 138000521019440) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3457381)) (node (node (lf 828750302635278484) (lf 12483723364) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 55531042086981) (lf 1103466580228128776) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040706222) (lf 1130534362313244752) (lf 16040706222) (lf 16040706222)) (lf 116560312827911))) (node (node (node (lf 4630585349) (lf 9060565094) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 954863184614424630) (lf 11611185315) (lf 11611185315)) (node (lf 12396644407632502292496) (lf 1103486372377247766) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3260681) (lf 8781388851895389683734) (lf 3260681) (lf 3260681))) (node (node (lf 1302673) (lf 8265105198911463276568) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 963882477154910284) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769369) (lf 1103496268921569316) (lf 66526963769369) (lf 66526963769369)) (lf 3522881)) (node (node (lf 117110136283269) (lf 116559776088148) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 117656200724566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345490593) (lf 138002266783818) (lf 141302345490593) (lf 141302345490593)) (lf 3441009)) (node (node (lf 10805797005) (lf 981901279079645268) (lf 10805797005) (lf 10805797005)) (node (lf 1712325) (lf 1103489669972656136) (lf 1712325) (lf 1712325)) (node (lf 2007267) (lf 6493929528659879837704) (lf 2007267) (lf 2007267)) (lf 12080701566))) (node (node (node (lf 13221798021) (lf 819749700382408728) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 100063075139638) (lf 12282290339) (lf 12282290339)) (node (lf 5839151123) (lf 134702523695130) (lf 5839151123) (lf 5839151123)) (node (lf 3195157) (lf 738678305724858400) (lf 3195157) (lf 3195157))) (node (node (lf 3288473609) (lf 83569998069784) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 112158642618444) (lf 16040452267) (lf 16040452267)) (node (lf 15101305051) (lf 134701315047462) (lf 15101305051) (lf 15101305051)) (lf 3178833)) (node (node (lf 118209782210711) (lf 123156845854816) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 119854821408858) (lf 4228309039) (lf 4228309039)) (node (lf 1603336999258325028) (lf 134702925807678) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359103)) (node (node (lf 6375596059) (lf 119858847842394) (lf 6375596059) (lf 6375596059)) (node (lf 981897982156300482) (lf 1130485979237498892) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8523817079) (lf 8781397851398063046664) (lf 8523817079) (lf 8523817079)) (lf 112157031759883))) (node (node (node (lf 10268844169) (lf 963869286505037848) (lf 10268844169) (lf 10268844169)) (node (lf 12416491657) (lf 116560715612244) (lf 12416491657) (lf 12416491657)) (node (lf 117112149942421) (lf 1130496975696117792) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 855785095410728998) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 119858848432218) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 1008922872280514644) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701855) (lf 1130511270018580522) (lf 69825498701855) (lf 69825498701855)) (lf 3440987)) (node (node (lf 48930482233353) (lf 11543707760) (lf 48930482233353) (lf 48930482233353)) (node (lf 401441) (lf 8053981284) (lf 401441) (lf 401441)) (node (lf 69826572574827) (lf 134704133701702) (lf 69826572574827) (lf 69826572574827)) (lf 83571944243224)) (node (node (lf 2214846489) (lf 12080463974) (lf 2214846489) (lf 2214846489)) (node (lf 130305886871693) (lf 1103512759985618956) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105595) (lf 6493920523659648335884) (lf 2105595) (lf 2105595)) (lf 981902375571374166))))) (node (node (node (node (node (lf 90117) (lf 117654589980683) (lf 90117) (lf 90117)) (node (lf 10625756950164884619280) (lf 12080578666) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8117504253868195217548) (lf 1130491477332590612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105565) (lf 7453151215494289850380) (lf 2105565) (lf 2105565))) (node (node (lf 614411) (lf 98966247915544) (lf 614411) (lf 614411)) (node (lf 1450121) (lf 981902378993926230) (lf 1450121) (lf 1450121)) (node (lf 1098999269653250196) (lf 1103486373048336416) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178789) (lf 101166210547750) (lf 3178789) (lf 3178789))) (node (node (lf 3422773267) (lf 12081004664) (lf 3422773267) (lf 3422773267)) (node (lf 12550824099) (lf 116555749556308) (lf 12550824099) (lf 12550824099)) (node (lf 105785658228184424395685918) (lf 138000118513706) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244383)) (node (node (lf 88520954929301) (lf 963870387895713846) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033746499) (lf 8053981286) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574767) (lf 138003608223814) (lf 69826572574767) (lf 69826572574767)) (lf 83571339624459))) (node (node (node (lf 1204359) (lf 123152416636939) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 7822338321638029361206) (lf 11208532131) (lf 11208532131)) (node (lf 14966989007) (lf 1130534358286712852) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 828753600833699860) (lf 3260675) (lf 3260675))) (node (node (lf 647185) (lf 918817893713018904) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 12483231850) (lf 97318390292621) (lf 97318390292621)) (node (lf 135254830145686) (lf 1130496975964553252) (lf 135254830145686) (lf 135254830145686)) (node (lf 3211569) (lf 1071967774337515594) (lf 3211569) (lf 3211569))) (node (node (lf 12147925139) (lf 12483657834) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 981902374967394390) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690018385) (lf 138000521166896) (lf 53332690018385) (lf 53332690018385)) (lf 3457383)) (node (node (lf 1270031589404983306) (lf 954875283268862028) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14295867589) (lf 1130493675550572552) (lf 14295867589) (lf 14295867589)) (node (lf 202317723713616) (lf 1103512765488545886) (lf 202317723713616) (lf 202317723713616)) (lf 117659824472075))) (node (node (node (lf 4630683653) (lf 9060728934) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 963870383869182006) (lf 12148056197) (lf 12148056197)) (node (lf 123709085573325) (lf 1130517865746268182) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244301) (lf 855785094336987158) (lf 3244301) (lf 3244301))) (node (node (lf 1695879) (lf 963853891194765336) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 981896875664425036) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 1103512761596231716) (lf 52232909840411) (lf 52232909840411)) (lf 3342661)) (node (node (lf 47832446984211) (lf 116559776301140) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416622745) (lf 117656200806486) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564941984) (lf 134705074077790) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3252619)) (node (node (lf 120957017735316) (lf 116560313057364) (lf 120957017735316) (lf 120957017735316)) (node (lf 1663051) (lf 1130514566271811592) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 8781325793804024987656) (lf 2023635) (lf 2023635)) (lf 100064618659894))) (node (node (node (lf 581639) (lf 981879286968041496) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 100063075188790) (lf 11208532105) (lf 11208532105)) (node (lf 14295916691) (lf 137999044624410) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 101165807894560) (lf 3227927) (lf 3227927))) (node (node (lf 9731940489) (lf 83570400739352) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 963886875201421396) (lf 1450033) (lf 1450033)) (node (lf 1843421) (lf 134701315194918) (lf 1843421) (lf 1843421)) (lf 3391829)) (node (node (lf 7896026205551422750854) (lf 11543593060) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911309487) (lf 123153356193888) (lf 105015911309487) (lf 105015911309487)) (node (lf 13208400242012121219142) (lf 1130534361105285182) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506559)) (node (node (lf 10805829783) (lf 123157382725728) (lf 10805829783) (lf 10805829783)) (node (lf 119860593516738) (lf 1130496974353940492) (lf 119860593516738) (lf 119860593516738)) (node (lf 8523800663) (lf 74772696842248) (lf 8523800663) (lf 8523800663)) (lf 1008922873824018516)))) (node (node (node (node (lf 155655) (lf 117656804900950) (lf 155655) (lf 155655)) (node (lf 10805780625) (lf 12080627832) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 1103478675661520916) (lf 1695823) (lf 1695823)) (node (lf 69826438225983) (lf 8781316788803793485836) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 9887797105876965343236) (lf 7527091320773662916632) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1342097980609806346) (lf 119859250511962) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 48934106488855) (lf 134700912394272) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162407) (lf 91265371258918) (lf 3162407) (lf 3162407))) (node (node (lf 14161191059) (lf 954863188104085558) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 116555749572692) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025195679) (lf 1130534359763107882) (lf 123710025195679) (lf 123710025195679)) (lf 3408225)) (node (node (lf 101715631349911) (lf 100067638591542) (lf 101715631349911) (lf 101715631349911)) (node (lf 14161584323) (lf 8456700016) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324303) (lf 1130517869235929162) (lf 69826438324303) (lf 69826438324303)) (lf 117659288002646))) (node (node (node (lf 1597587) (lf 9060532324) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 918834386655871030) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 1130493676490096662) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 1071938082557329428) (lf 3350935) (lf 3350935))) (node (node (lf 253959) (lf 954846690597830680) (lf 253959) (lf 253959)) (node (lf 130303739076749) (lf 12483281016) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603545) (lf 138001058660388) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309875) (lf 122052099637318) (lf 3309875) (lf 3309875))) (node (node (lf 12147957909) (lf 112161729626188) (lf 12147957909) (lf 12147957909)) (node (lf 105015642742935) (lf 1008923972731666518) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457315920) (lf 1130534360165761072) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457387)) (node (node (lf 10404368998033136959498) (lf 112162266447948) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 56630687883331) (lf 1130496974085505032) (lf 56630687883331) (lf 56630687883331)) (node (lf 974947) (lf 6124985639985762959368) (lf 974947) (lf 974947)) (lf 12080463879))) (node (node (node (lf 11074084997) (lf 8456585227) (lf 11074084997) (lf 11074084997)) (node (lf 56628540137507) (lf 981884781841825846) (lf 56628540137507) (lf 56628540137507)) (node (lf 15101206673) (lf 1130525562327777302) (lf 15101206673) (lf 15101206673)) (node (lf 3162383) (lf 855766397270605846) (lf 3162383) (lf 3162383))) (node (node (lf 927837191354318982) (lf 981868290106933272) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449600047) (lf 112158642569292) (lf 7449600047) (lf 7449600047)) (node (lf 1558295504352788506) (lf 1130500274633703462) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260743)) (node (node (lf 84023517546404981246148614) (lf 117659287879766) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 119854284439642) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 1103489673596534846) (lf 1859683) (lf 1859683)) (lf 3449251)) (node (node (lf 1302559) (lf 1008923976355545174) (lf 1302559) (lf 1302559)) (node (lf 58829979607107) (lf 137997836812296) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 720650711867850760) (lf 1859795) (lf 1859795)) (lf 119859250782298))) (node (node (node (lf 1122313) (lf 94568201453592) (lf 1122313) (lf 1122313)) (node (lf 1450151) (lf 100064014827574) (lf 1450151) (lf 1450151)) (node (lf 1744981) (lf 1103503964831989786) (lf 1744981) (lf 1744981)) (node (lf 3408153) (lf 1071944679627096096) (lf 3408153) (lf 3408153))) (node (node (lf 10805715081) (lf 83570937692184) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 963886876543598676) (lf 11879702701) (lf 11879702701)) (node (lf 1826911) (lf 1103512761730449446) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 48929945346069) (lf 11543593062) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015844192414) (lf 7114375268) (lf 105015844192414) (lf 105015844192414)) (node (lf 1630363545429098570) (lf 1130517868833275972) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 102264783036440)) (node (node (lf 12819095707) (lf 123157382889568) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 138001058463756) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577650871) (lf 1071931485487562760) (lf 16577650871) (lf 16577650871)) (lf 116555346771979)))) (node (node (node (node (lf 286739) (lf 119853881704459) (lf 286739) (lf 286739)) (node (lf 1008894837821472912) (lf 981886985562701878) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449747535) (lf 1103486372243030036) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884026638398) (lf 101164465717260) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 11610988677) (lf 819738702179123224) (lf 11610988677) (lf 11610988677)) (node (lf 102815948431523) (lf 123157785428064) (lf 102815948431523) (lf 102815948431523)) (node (lf 103367511432038939215151126) (lf 1130517866417356832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309863) (lf 8781505959779352690736) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 100067101835318) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 116556286476372) (lf 1499191) (lf 1499191)) (node (lf 122610245099679) (lf 1130507971886301232) (lf 122610245099679) (lf 122610245099679)) (lf 3375461)) (node (node (lf 101715631349897) (lf 116560716267604) (lf 101715631349897) (lf 101715631349897)) (node (lf 1613893) (lf 1130484879457419272) (lf 1613893) (lf 1613893)) (node (lf 110621361578709332567638062) (lf 134704133767248) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 11543830648))) (node (node (node (lf 872488965) (lf 9060679780) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 954863183406465078) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 1130500273559961622) (lf 62128917192783) (lf 62128917192783)) (node (lf 3178761) (lf 720658409657204758) (lf 3178761) (lf 3178761))) (node (node (lf 647215) (lf 954846691940007960) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 954875279644983372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769429) (lf 134701180829732) (lf 66526963769429) (lf 66526963769429)) (lf 3277119)) (node (node (lf 12147925125) (lf 963886880033259604) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 117656200708182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025212113) (lf 16443179078) (lf 123710025212113) (lf 123710025212113)) (lf 3309935)) (node (node (lf 120409073868947) (lf 112162266611788) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736550504384708614) (lf 138001058430984) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1666396739890462770) (lf 5682272789415183171592) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12080578567))) (node (node (node (lf 13221601413) (lf 9060728952) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 1008906379203444790) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6107603027) (lf 1130494776270176282) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 1071939182068957206) (lf 3293455) (lf 3293455))) (node (node (lf 3288473613) (lf 1008889887468552216) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 112158642585676) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956933029609626) (lf 1130507971215212582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195211)) (node (node (lf 118207768879251) (lf 119858311069786) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126002723126591642) (lf 119855223980122) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15235301538) (lf 1103492972131467326) (lf 15235301538) (lf 15235301538)) (lf 3187075)) (node (node (lf 6375612447) (lf 117659824750678) (lf 6375612447) (lf 6375612447)) (node (lf 120410416455883) (lf 1130534357481406472) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007253) (lf 8781388844198808289288) (lf 2007253) (lf 2007253)) (lf 12483117067))) (node (node (node (lf 1188963496369373188) (lf 102266662223896) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416589989) (lf 112162669150284) (lf 12416589989) (lf 12416589989)) (node (lf 1531272257522515988) (lf 1130493677161185312) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244315) (lf 1071946878650351652) (lf 3244315) (lf 3244315))) (node (node (lf 14027071633) (lf 112162267037772) (lf 14027071633) (lf 14027071633)) (node (lf 1378131176212152338) (lf 1008922871475208276) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 53332690034719) (lf 138001058709546) (lf 53332690034719) (lf 53332690034719)) (lf 3277145)) (node (node (lf 18143619751945) (lf 11543642218) (lf 18143619751945) (lf 18143619751945)) (node (lf 516145) (lf 7517061220) (lf 516145) (lf 516145)) (node (lf 15906472108) (lf 1130534361507938372) (lf 15906472108) (lf 15906472108)) (lf 981868290710913048)) (node (node (lf 14966841503) (lf 12080513124) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082829) (lf 1130517865075179532) (lf 114912724082829) (lf 114912724082829)) (node (lf 25233924184) (lf 6051198665889813790732) (lf 25233924184) (lf 25233924184)) (lf 116556688949255)))) (node (node (node (node (lf 1106053) (lf 123154362826848) (lf 1106053) (lf 1106053)) (node (lf 3422855203) (lf 102266796064822) (lf 3422855203) (lf 3422855203)) (node (lf 6375989319) (lf 1103496267847827476) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 675621313871790100) (lf 3195139) (lf 3195139))) (node (node (lf 139275) (lf 102264782766104) (lf 139275) (lf 139275)) (node (lf 102266259734699) (lf 12483117158) (lf 102266259734699) (lf 102266259734699)) (node (lf 135254830145746) (lf 1130534359092019232) (lf 135254830145746) (lf 135254830145746)) (node (lf 3244331) (lf 107764488273988) (lf 3244331) (lf 3244331))) (node (node (lf 10182981044251920580612) (lf 119859251085402) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512784544503578646) (lf 116556689244244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008928926708908190) (lf 1130514568956166192) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506533)) (node (node (lf 828746454143238280) (lf 12483723370) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042021381) (lf 1130488177992351752) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040706222) (lf 134705073340504) (lf 16040706222) (lf 16040706222)) (lf 116560313245780))) (node (node (node (lf 1409392645) (lf 7114375179) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 954863185017077814) (lf 12148056227) (lf 12148056227)) (node (lf 12396716465226540220432) (lf 1130507970141470742) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3293449) (lf 828753600967917590) (lf 3293449) (lf 3293449))) (node (node (lf 1433745) (lf 963853889852588056) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 963882477289128012) (lf 3288719399) (lf 3288719399)) (node (lf 12691900407449987498068) (lf 1130517866685792292) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3547567)) (node (node (lf 7822230218758660702340) (lf 116559776104532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 117655261233238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890896033) (lf 134704134553680) (lf 123709890896033) (lf 123709890896033)) (lf 3457393)) (node (node (lf 10403094669) (lf 1008922876843917396) (lf 10403094669) (lf 10403094669)) (node (lf 14027366537) (lf 1130511267736879112) (lf 14027366537) (lf 14027366537)) (node (lf 2007251) (lf 828744803935240200) (lf 2007251) (lf 2007251)) (lf 954863185621057590))) (node (node (node (lf 7231862348606289805445) (lf 102266125352984) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282355879) (lf 100063612010550) (lf 12282355879) (lf 12282355879)) (node (lf 6107586579) (lf 138001058578458) (lf 6107586579) (lf 6107586579)) (node (lf 3227925) (lf 828753601639006240) (lf 3227925) (lf 3227925))) (node (node (lf 5435957257) (lf 83570400722968) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 112158240014412) (lf 12819226791) (lf 12819226791)) (node (lf 14832853205) (lf 137999849930790) (lf 14832853205) (lf 14832853205)) (lf 3211601)) (node (node (lf 6715326495144419672198) (lf 123156845903968) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309023) (lf 119855224062042) (lf 4228309023) (lf 4228309023)) (node (lf 195719848296484) (lf 138001460691006) (lf 195719848296484) (lf 195719848296484)) (lf 3383707)) (node (node (lf 4228112407) (lf 119858847891546) (lf 4228112407) (lf 4228112407)) (node (lf 981897982156300482) (lf 1130488178260787212) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8121147495) (lf 792708307113869320) (lf 8121147495) (lf 8121147495)) (lf 112157300195335))) (node (node (node (lf 1253513) (lf 981883685014552600) (lf 1253513) (lf 1253513)) (node (lf 1515685) (lf 116560715628628) (lf 1515685) (lf 1515685)) (node (lf 1098999269653364932) (lf 1103478676466827296) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3211553) (lf 882806693175001126) (lf 3211553) (lf 3211553))) (node (node (lf 1543675923) (lf 123157383315552) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1008922872817385556) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451415) (lf 134701583482922) (lf 69825364451415) (lf 69825364451415)) (lf 3473755)) (node (node (lf 10330573015638421454868) (lf 11543756912) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 175926021586976) (lf 8456634468) (lf 175926021586976) (lf 175926021586976)) (node (lf 69826572574823) (lf 138002668585030) (lf 69826572574823) (lf 69826572574823)) (lf 83569729011723)) (node (node (lf 6509830175) (lf 12080513126) (lf 6509830175) (lf 6509830175)) (node (lf 114912724033677) (lf 1130534357749841932) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056429) (lf 828743704692031500) (lf 2056429) (lf 2056429)) (lf 1008923973335646294))))) (node (node (node (node (node (lf 155653) (lf 117654858416139) (lf 155653) (lf 155653)) (node (lf 10805829785) (lf 12080627818) (lf 10805829785) (lf 10805829785)) (node (lf 8707854109071898132620) (lf 1103473178103300116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007277) (lf 7674512144379207122956) (lf 2007277) (lf 2007277))) (node (node (lf 1155085) (lf 98966247964696) (lf 1155085) (lf 1155085)) (node (lf 1515657) (lf 117660227289174) (lf 1515657) (lf 1515657)) (node (lf 1761367) (lf 1130507970812559392) (lf 1761367) (lf 1761367)) (node (lf 3195173) (lf 999900283486847014) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 12081004670) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 116556286427220) (lf 12550824083) (lf 12550824083)) (node (lf 105785658223678075989245982) (lf 1103503965905731626) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277151)) (node (node (lf 84122774184073) (lf 1008906384169500726) (lf 84122774184073) (lf 84122774184073)) (node (lf 5570617411) (lf 8456700006) (lf 5570617411) (lf 5570617411)) (node (lf 69826438324327) (lf 134706147213382) (lf 69826438324327) (lf 69826438324327)) (lf 12081004551))) (node (node (node (lf 1335431) (lf 123154362925152) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 7896125297933001785398) (lf 11476967587) (lf 11476967587)) (node (lf 16040730831) (lf 1130488178931875862) (lf 16040730831) (lf 16040730831)) (node (lf 3285391) (lf 101165002588180) (lf 3285391) (lf 3285391))) (node (node (lf 253963) (lf 918817893981454360) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 12483281002) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568553951382) (lf 1103478676735262756) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244337) (lf 114361558040656) (lf 3244337) (lf 3244337))) (node (node (lf 14295408787) (lf 12483657840) (lf 14295408787) (lf 14295408787)) (node (lf 135802505339063) (lf 1008923970986836054) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690018337) (lf 1103503966308384816) (lf 53332690018337) (lf 53332690018337)) (lf 3359083)) (node (node (lf 10404368998033136959498) (lf 963882482523619404) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13758931077) (lf 1103473177297993736) (lf 13758931077) (lf 13758931077)) (node (lf 202317723713584) (lf 1130534363252768862) (lf 202317723713584) (lf 202317723713584)) (lf 123157383012448))) (node (node (node (lf 4630814725) (lf 8456552459) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 963870384271835190) (lf 99517413499013) (lf 99517413499013)) (node (lf 15101206735) (lf 134700241453078) (lf 15101206735) (lf 15101206735)) (node (lf 3260685) (lf 101165136658454) (lf 3260685) (lf 3260685))) (node (node (lf 1433759) (lf 963853891597418520) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1008918473831350348) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275530) (lf 1130534359360454692) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162439)) (node (node (lf 47832447049751) (lf 981902378054402134) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717040857240) (lf 117656200872022) (lf 101717040857240) (lf 101717040857240)) (node (lf 9445746397716005126304) (lf 138003608961118) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375481)) (node (node (lf 120957017735308) (lf 116560313122900) (lf 120957017735308) (lf 120957017735308)) (node (lf 50032947060803) (lf 1103496267042521096) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 5903651732698609958920) (lf 2023603) (lf 2023603)) (lf 100064618741814))) (node (node (node (lf 1122439) (lf 1008900884732313624) (lf 1122439) (lf 1122439)) (node (lf 1368229) (lf 100063612059702) (lf 1368229) (lf 1368229)) (node (lf 14698602707) (lf 1130514567479771162) (lf 14698602707) (lf 14698602707)) (node (lf 3277079) (lf 882793493800976416) (lf 3277079) (lf 3277079))) (node (node (lf 10805715085) (lf 83570937610264) (lf 10805715085) (lf 10805715085)) (node (lf 7583703087) (lf 963886875335639124) (lf 7583703087) (lf 7583703087)) (node (lf 14832804045) (lf 137999850078246) (lf 14832804045) (lf 14832804045)) (lf 3424597)) (node (node (lf 1253401) (lf 11543642212) (lf 1253401) (lf 1253401)) (node (lf 105015911309471) (lf 123153758847072) (lf 105015911309471) (lf 105015911309471)) (node (lf 13208400242012121219110) (lf 134703328313412) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 83571943604235)) (node (node (lf 12819112095) (lf 123157382742112) (lf 12819112095) (lf 12819112095)) (node (lf 1679437) (lf 1103478675124649996) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 999873890375745544) (lf 8523800631) (lf 8523800631)) (lf 116557293060180)))) (node (node (node (node (lf 155659) (lf 117656200593419) (lf 155659) (lf 155659)) (node (lf 15100813465) (lf 918836590779400246) (lf 15100813465) (lf 15100813465)) (node (lf 5436465227) (lf 1130500273425743892) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640414) (lf 8781325796003048243212) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1207006482650996746) (lf 7822239225953552613400) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 10994736874783047434250) (lf 119859250544730) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 47834326425623) (lf 137999447277600) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211559) (lf 999890383050309670) (lf 3211559) (lf 3211559))) (node (node (lf 10403111059) (lf 981884785868357686) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 116556286443604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025162959) (lf 134702523875376) (lf 123710025162959) (lf 123710025162959)) (lf 3440993)) (node (node (lf 101715094462601) (lf 100067638640694) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235326147) (lf 1103458883646619656) (lf 15235326147) (lf 15235326147)) (node (lf 69826438291535) (lf 138002265997386) (lf 69826438291535) (lf 69826438291535)) (lf 119858310889479))) (node (node (node (lf 1597603) (lf 6845923339) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 918834387998048310) (lf 12013887651) (lf 12013887651)) (node (lf 1071978771065200842) (lf 1130494776001740822) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3482023) (lf 6125039690877872898070) (lf 3482023) (lf 3482023))) (node (node (lf 385031) (lf 954846690732048408) (lf 385031) (lf 385031)) (node (lf 792728653582860428) (lf 7896161338824648720460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769431) (lf 1103486373316771876) (lf 66526963769431) (lf 66526963769431)) (node (lf 3359031) (lf 130849266401350) (lf 3359031) (lf 3359031))) (node (node (lf 14295441557) (lf 112161729675340) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322647) (lf 117654590095446) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401457315872) (lf 134702926594110) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506539)) (node (node (lf 12550660251) (lf 112162266464332) (lf 12550660251) (lf 12550660251)) (node (lf 56630687948871) (lf 1103478674856214536) (lf 56630687948871) (lf 56630687948871)) (node (lf 974931) (lf 828743704423596040) (lf 974931) (lf 974931)) (lf 12080701546))) (node (node (node (lf 13221568645) (lf 9060679792) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 981884782781349942) (lf 56628540203047) (lf 56628540203047)) (node (lf 1008921229322190992) (lf 1130534358420930582) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211535) (lf 82469278236694) (lf 3211535) (lf 3211535))) (node (node (lf 1187857) (lf 1008889886126374936) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 112157300408396) (lf 11879702699) (lf 11879702699)) (node (lf 122610245001371) (lf 134702523793446) (lf 122610245001371) (lf 122610245001371)) (lf 3293511)) (node (node (lf 84023517546408279848181766) (lf 117659287928918) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1126004372998078634) (lf 119855223963738) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6913040483) (lf 1130511271360757822) (lf 6913040483) (lf 6913040483)) (lf 3473785)) (node (node (lf 2214846491) (lf 117659824586838) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 1103503963624030216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 7674566185375712411656) (lf 1859763) (lf 1859763)) (lf 123157785665632))) (node (node (node (lf 9739988966106397196292) (lf 94568201519128) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 954875283671515212) (lf 12416508041) (lf 12416508041)) (node (lf 48933972369477) (lf 1130525562596212762) (lf 48933972369477) (lf 48933972369477)) (node (lf 3490073) (lf 828753601907441700) (lf 3490073) (lf 3490073))) (node (node (lf 11879456905) (lf 83571340410904) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 963886876946251860) (lf 1466419) (lf 1466419)) (node (lf 53332690034775) (lf 1130534359494672422) (lf 53332690034775) (lf 53332690034775)) (lf 3424599)) (node (node (lf 18143619768329) (lf 11543642214) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015844126878) (lf 7517028452) (lf 105015844126878) (lf 105015844126878)) (node (lf 1630363545429098538) (lf 134703328460868) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 918817891967762439)) (node (node (lf 14966579355) (lf 123157382938720) (lf 14966579355) (lf 14966579355)) (node (lf 44535388872717) (lf 1130507969470382092) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161176) (lf 5534689831825006821388) (lf 206716307161176) (lf 206716307161176)) (lf 116557293158484)))) (node (node (node (node (lf 548883) (lf 119855828107354) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1008908583326974006) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 1130507970007253012) (lf 5302214727) (lf 5302214727)) (node (lf 2105568) (lf 1071933684510818316) (lf 2105568) (lf 2105568))) (node (node (lf 13758472325) (lf 819738703118647320) (lf 13758472325) (lf 13758472325)) (node (lf 102816082649251) (lf 123157785591904) (lf 102816082649251) (lf 102816082649251)) (node (lf 103367511405016791359471638) (lf 134700912541728) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326247) (lf 104465953243198) (lf 3326247) (lf 3326247))) (node (node (lf 7748434236364146507923) (lf 100067101884470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 116556689129556) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708973774) (lf 1103489672657010736) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3391845)) (node (node (lf 6789122479188201341064) (lf 117660227895382) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55530505150531) (lf 1103464381204840456) (lf 55530505150531) (lf 55530505150531)) (node (lf 1958094) (lf 138002668650576) (lf 1958094) (lf 1958094)) (lf 100067638829110))) (node (node (node (lf 1409359877) (lf 9060728932) (lf 1409359877) (lf 1409359877)) (node (lf 160531180961796) (lf 954863183674900534) (lf 160531180961796) (lf 160531180961796)) (node (lf 62128917192781) (lf 134702523662358) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 8781370837496880168982) (lf 3211529) (lf 3211529))) (node (node (lf 81605370723245044590002182) (lf 954846692342661144) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 8043744298613848326220) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287332377) (lf 137999715713060) (lf 53332287332377) (lf 53332287332377)) (lf 3350935)) (node (node (lf 14295408773) (lf 981901278542774356) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 117654858547286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345490641) (lf 16845832262) (lf 141302345490641) (lf 141302345490641)) (lf 3375473)) (node (node (lf 981886983952621714) (lf 112162266660940) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12027736550504854511622) (lf 1103486371437723656) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2023669) (lf 5903633718300100444168) (lf 2023669) (lf 2023669)) (lf 12080701560))) (node (node (node (lf 11074183301) (lf 8456699915) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 100062404050998) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107619411) (lf 1130496975293464602) (lf 6107619411) (lf 6107619411)) (node (lf 3326223) (lf 828753601236353050) (lf 3326223) (lf 3326223))) (node (node (lf 5435957261) (lf 1008889887871205400) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 112157703094348) (lf 11745452199) (lf 11745452199)) (node (lf 9224362949183415074970) (lf 1103489671985922086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391821)) (node (node (lf 100615985504407) (lf 119858311135322) (lf 100615985504407) (lf 100615985504407)) (node (lf 9224227823600260169882) (lf 119854284488794) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 195719848542276) (lf 1130514569895690302) (lf 195719848542276) (lf 195719848542276)) (lf 3219847)) (node (node (lf 2080595991) (lf 117659824799830) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 1103463281961631756) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007221) (lf 828753600028393480) (lf 2007221) (lf 2007221)) (lf 12483354744))) (node (node (node (lf 1188963496839159814) (lf 918833290231250968) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11879620745) (lf 112162669199436) (lf 11879620745) (lf 11879620745)) (node (lf 1531270608053633044) (lf 1103473178908606496) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083))) (node (node (lf 14027202705) (lf 116560313548884) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 1008922871609426004) (lf 12282405043) (lf 12282405043)) (node (lf 69825498701911) (lf 1130507971483648042) (lf 69825498701911) (lf 69825498701911)) (lf 3359067)) (node (node (lf 48930482233365) (lf 11543707754) (lf 48930482233365) (lf 48930482233365)) (node (lf 516129) (lf 8053932132) (lf 516129) (lf 516129)) (node (lf 1957999) (lf 134703730999366) (lf 1957999) (lf 1957999)) (lf 1008889888475185176)) (node (node (lf 8191210140627843104918) (lf 12080578660) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 130305886871749) (lf 134699570364428) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056411) (lf 6124985642184786214924) (lf 2056411) (lf 2056411)) (lf 116557293273172)))) (node (node (node (node (lf 1204357) (lf 123154362843232) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 102266796113974) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 1130517865612050452) (lf 7449731143) (lf 7449731143)) (node (lf 3219847) (lf 8191029990041315360788) (lf 3219847) (lf 3219847))) (node (node (lf 139271) (lf 102264782798872) (lf 139271) (lf 139271)) (node (lf 102266125508770) (lf 12483166310) (lf 102266125508770) (lf 102266125508770)) (node (lf 122060220809366) (lf 1103473179177041956) (lf 122060220809366) (lf 122060220809366)) (node (lf 3309867) (lf 12348751942) (lf 3309867) (lf 3309867))) (node (node (lf 1243039678052057092) (lf 123157785968736) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11437512780695877238806) (lf 981902373356781654) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926440472734) (lf 1103496269726875696) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3359079)) (node (node (lf 828750302635278472) (lf 12483723376) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11953868503918561476612) (lf 1103469878763061256) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040706222) (lf 138003608223832) (lf 16040706222) (lf 16040706222)) (lf 116560312827915))) (node (node (node (lf 2483134469) (lf 9060614246) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 8265105215404137693238) (lf 99517413499043) (lf 99517413499043)) (node (lf 101553901350691461298487312) (lf 1130511268676403222) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326217) (lf 747680007421476886) (lf 3326217) (lf 3326217))) (node (node (lf 1695889) (lf 963853889986805784) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 963882477557563468) (lf 4228259887) (lf 4228259887)) (node (lf 12691792317210438565912) (lf 134701180977188) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3178821)) (node (node (lf 1237015) (lf 116559776137300) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 117655798104150) (lf 12416639157) (lf 12416639157)) (node (lf 141302345375905) (lf 138002669437008) (lf 141302345375905) (lf 141302345375905)) (lf 3482023)) (node (node (lf 10805747853) (lf 116560312959060) (lf 10805747853) (lf 10805747853)) (node (lf 1613961) (lf 134699301781512) (lf 1613961) (lf 1613961)) (node (lf 2007219) (lf 675614715594063880) (lf 2007219) (lf 2007219)) (lf 963870384875814966))) (node (node (node (lf 73735) (lf 918828892184739864) (lf 73735) (lf 73735)) (node (lf 819750800901554310) (lf 100062672502838) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430150867) (lf 1103486372645683226) (lf 14430150867) (lf 14430150867)) (node (lf 3277077) (lf 747685504979615776) (lf 3277077) (lf 3277077))) (node (node (lf 3288604689) (lf 83570937593880) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 112158642667596) (lf 16040452263) (lf 16040452263)) (node (lf 1810651) (lf 1130514568285077542) (lf 1810651) (lf 1810651)) (lf 3244369)) (node (node (lf 7895918115861830975622) (lf 123156846018656) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341879) (lf 119855224127578) (lf 8523341879) (lf 8523341879)) (node (lf 65428391780423) (lf 1103503967247908926) (lf 65428391780423) (lf 65428391780423)) (lf 3408255)) (node (node (lf 6375596055) (lf 119858847940698) (lf 6375596055) (lf 6375596055)) (node (lf 113263389532354) (lf 1130491476795719692) (lf 113263389532354) (lf 113263389532354)) (node (lf 8121147479) (lf 855785093397463048) (lf 8121147479) (lf 8121147479)) (lf 112157300195339))) (node (node (node (lf 106507) (lf 1008905282778824728) (lf 106507) (lf 106507)) (node (lf 1351817) (lf 116560715661396) (lf 1351817) (lf 1351817)) (node (lf 1098999269653364884) (lf 1130500274231050272) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244321) (lf 101166210400294) (lf 3244321) (lf 3244321))) (node (node (lf 1812111379) (lf 12081004644) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 1008922873220038740) (lf 12550856883) (lf 12550856883)) (node (lf 105785658228184424664186958) (lf 138000118366250) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3490139)) (node (node (lf 10330573011789929414664) (lf 11543756920) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1597507) (lf 8456700004) (lf 1597507) (lf 1597507)) (node (lf 62129856897103) (lf 16442392646) (lf 62129856897103) (lf 62129856897103)) (lf 83571944325144)) (node (node (lf 2214797329) (lf 12080578662) (lf 2214797329) (lf 2214797329)) (node (lf 130306155323533) (lf 1103464382010146836) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056413) (lf 7010429357724455305228) (lf 2056413) (lf 2056413)) (lf 1008923970718318603))))) (node (node (node (node (node (lf 286725) (lf 117656804786262) (lf 286725) (lf 286725)) (node (lf 15100813471) (lf 12080578672) (lf 15100813471) (lf 15100813471)) (node (lf 8707854107422429315212) (lf 1130494775867523092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007261) (lf 666609716570521612) (lf 2007261) (lf 2007261))) (node (node (lf 1206973497100812292) (lf 98966248030232) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 828759099600830600) (lf 117660227453014) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 52232775721031) (lf 1103489671583268896) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227941) (lf 1071957877524906022) (lf 3227941) (lf 3227941))) (node (node (lf 10403094675) (lf 102266796605494) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 116556689080404) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025195735) (lf 1130525563669954602) (lf 123710025195735) (lf 123710025195735)) (lf 3318163)) (node (node (lf 101715094462613) (lf 100067638542390) (lf 101715094462613) (lf 101715094462613)) (node (lf 6644359235) (lf 8053981290) (lf 6644359235) (lf 6644359235)) (node (lf 61030076833871) (lf 138004682096710) (lf 61030076833871) (lf 61030076833871)) (lf 12081004679))) (node (node (node (lf 1597575) (lf 123154362990688) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 8043699250522946633782) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 1103469879702585366) (lf 14966972619) (lf 14966972619)) (node (lf 3293443) (lf 999880487445512212) (lf 3293443) (lf 3293443))) (node (node (lf 385035) (lf 7896161310237346398232) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 12483231856) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 1130500274499485732) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309873) (lf 122058139484248) (lf 3309873) (lf 3309873))) (node (node (lf 117110136283283) (lf 12483657848) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 1008923971389489238) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332689952801) (lf 1130525564072607792) (lf 53332689952801) (lf 53332689952801)) (lf 3391851)) (node (node (lf 1270064574955216906) (lf 981896881033134156) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 14295801989) (lf 1130494775062216712) (lf 14295801989) (lf 14295801989)) (node (lf 1657386792661942320) (lf 5460866824533992112136) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 12080701542))) (node (node (node (lf 9463472261) (lf 9060679786) (lf 9463472261) (lf 9463472261)) (node (lf 810742502000967812) (lf 8265123229802647207990) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15101206733) (lf 137998776336406) (lf 15101206733) (lf 15101206733)) (node (lf 3293453) (lf 909828289865531414) (lf 3293453) (lf 3293453))) (node (node (lf 1695903) (lf 8265123213309972791320) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 112157031956556) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275482) (lf 1130496976098770982) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211591)) (node (node (lf 84022336846697872777953286) (lf 1008923975818674262) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 1008926170144309338) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214564843680) (lf 134706147819630) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408249)) (node (node (lf 120956615032972) (lf 116560313172052) (lf 120956615032972) (lf 120956615032972)) (node (lf 58829979623499) (lf 1130517864806744072) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 6125039683181291503624) (lf 2056403) (lf 2056403)) (lf 100064618807350))) (node (node (node (lf 1237127) (lf 94568201355288) (lf 1237127) (lf 1237127)) (node (lf 12416589991) (lf 100064014712886) (lf 12416589991) (lf 12416589991)) (node (lf 14430134467) (lf 1130517866014703642) (lf 14430134467) (lf 14430134467)) (node (lf 3293463) (lf 87966836375584) (lf 3293463) (lf 3293463))) (node (node (lf 11879456909) (lf 83570400772120) (lf 11879456909) (lf 11879456909)) (node (lf 7583703057) (lf 963886875604074580) (lf 7583703057) (lf 7583703057)) (node (lf 1810645) (lf 1103503965637296166) (lf 1810645) (lf 1810645)) (lf 3473749)) (node (node (lf 18143619768341) (lf 11543707748) (lf 18143619768341) (lf 18143619768341)) (node (lf 860289795624386718) (lf 123153356292192) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208400238163494748198) (lf 138001863196740) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 98966248153112)) (node (node (lf 14966595743) (lf 123157382774880) (lf 14966595743) (lf 14966595743)) (node (lf 44535388921925) (lf 1130500272888872972) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798647) (lf 1071931485487415304) (lf 7986798647) (lf 7986798647)) (lf 116557293076564)))) (node (node (node (node (lf 286731) (lf 119853613269003) (lf 286731) (lf 286731)) (node (lf 15100813457) (lf 954865387798429750) (lf 15100813457) (lf 15100813457)) (node (lf 5436465223) (lf 134702523645972) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640382) (lf 828753600296828940) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11611021453) (lf 7896026202248525037592) (lf 11611021453) (lf 11611021453)) (node (lf 1342130966160039946) (lf 119859250593882) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 52232641372183) (lf 1103492970118201376) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227943) (lf 1071947978161979430) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 100067101671478) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 116556689096788) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025162911) (lf 138001058758704) (lf 123710025162911) (lf 123710025162911)) (lf 3490145)) (node (node (lf 88520954912905) (lf 100067638755382) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161633475) (lf 1130480481410842632) (lf 14161633475) (lf 14161633475)) (node (lf 69826438291503) (lf 1130525565817438282) (lf 69826438291503) (lf 69826438291503)) (lf 119858310889483))) (node (node (node (lf 873787397950718084) (lf 7114358795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235113123) (lf 7896161326730020814902) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 1130496975025029142) (lf 1712209) (lf 1712209)) (node (lf 3514795) (lf 828750302432985110) (lf 3514795) (lf 3514795))) (node (node (lf 385055) (lf 954846691000483864) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 954875278302806092) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287348761) (lf 1130507971080994852) (lf 53332287348761) (lf 53332287348761)) (lf 3424567)) (node (node (lf 117108257235077) (lf 112161729740876) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968320663) (lf 117655261184086) (lf 135801968320663) (lf 135801968320663)) (node (lf 12986944728738332016672) (lf 138001461477438) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244399)) (node (node (lf 12550627475) (lf 112162266497100) (lf 12550627475) (lf 12550627475)) (node (lf 12027664488512300269574) (lf 1130500272620437512) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 811091) (lf 666607517547266056) (lf 811091) (lf 811091)) (lf 12080463883))) (node (node (node (lf 10000375941) (lf 9060728944) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 1008906378800791606) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 1130491477735243802) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 1071939182068809750) (lf 3244303) (lf 3244303))) (node (node (lf 1140957193) (lf 1008889886260592664) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 112157703061580) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956933029675210) (lf 138001058676774) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3342663)) (node (node (lf 84023517546408279781031942) (lf 119858310971482) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998078618) (lf 119853881802842) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 134702925660222) (lf 7181475939) (lf 7181475939)) (lf 3506553)) (node (node (lf 2214846487) (lf 117659824635990) (lf 2214846487) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 1130525561388253192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 720650713075810312) (lf 1728691) (lf 1728691)) (lf 12483354726))) (node (node (node (lf 9739988966106397196292) (lf 94568201568280) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515687) (lf 981896881435787340) (lf 1515687) (lf 1515687)) (node (lf 48933972254741) (lf 1130534358689366042) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162395) (lf 8781505953182282924068) (lf 3162395) (lf 3162395))) (node (node (lf 14026940553) (lf 100067639132214) (lf 14026940553) (lf 14026940553)) (node (lf 3691405347) (lf 8265123246295321624660) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034767) (lf 1130500274902138922) (lf 53332690034767) (lf 53332690034767)) (lf 3178841)) (node (node (lf 48930482233367) (lf 11543707750) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015575691422) (lf 8053899364) (lf 105015575691422) (lf 105015575691422)) (node (lf 1630361895557480490) (lf 138001863344196) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 954846692946640920)) (node (node (lf 12819095703) (lf 12080431204) (lf 12819095703) (lf 12819095703)) (node (lf 1495237412451287052) (lf 137998105100300) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 25233924214) (lf 5682263784414951669772) (lf 25233924214) (lf 25233924214)) (lf 116555749425163)))) (node (node (node (node (lf 548899) (lf 119855828156506) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 102266796015670) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 137998641971220) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 6124994653782087483412) (lf 3162371) (lf 3162371))) (node (node (lf 13758734477) (lf 819738703521300504) (lf 13758734477) (lf 13758734477)) (node (lf 837765199746654370) (lf 12483117156) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 122609976631447) (lf 137999447425056) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162411) (lf 104465953390654) (lf 3162411) (lf 3162411))) (node (node (lf 1220629) (lf 116560716202068) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 116556286525524) (lf 65424633159703) (lf 65424633159703)) (node (lf 8265145767599913156766) (lf 134701986136112) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424613)) (node (node (lf 720660063086346376) (lf 123157786034272) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55531042021443) (lf 1130485978969063432) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958062) (lf 1130525566220091472) (lf 1958062) (lf 1958062)) (lf 112162266251271))) (node (node (node (lf 2483101701) (lf 8456536075) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069256880132) (lf 954863184077553718) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62127843418129) (lf 138001058545686) (lf 62127843418129) (lf 62127843418129)) (node (lf 3227913) (lf 738672808166719510) (lf 3227913) (lf 3227913))) (node (node (lf 1187975) (lf 8043744270026546003992) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 8265105227498765598796) (lf 1433647) (lf 1433647)) (node (lf 66526426865689) (lf 1130514568150859812) (lf 66526426865689) (lf 66526426865689)) (lf 3440961)) (node (node (lf 14295670933) (lf 1008922876307046484) (lf 14295670933) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 117655798071382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025113761) (lf 134703731900490) (lf 123710025113761) (lf 123710025113761)) (lf 3408241)) (node (node (lf 10805797013) (lf 963886880570130516) (lf 10805797013) (lf 10805797013)) (node (lf 98531217821735768159698950) (lf 1130507969201946632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056437) (lf 6124994647185017716744) (lf 2056437) (lf 2056437)) (lf 12080578571))) (node (node (node (lf 13221666949) (lf 98967590469656) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 100062672486454) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839151171) (lf 1130500273828397082) (lf 5839151171) (lf 5839151171)) (node (lf 3178773) (lf 101165405241370) (lf 3178773) (lf 3178773))) (node (node (lf 2214731785) (lf 83569729634328) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 112158239965260) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956382669815962) (lf 1130511269750145062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457357)) (node (node (lf 118209782161559) (lf 119858311184474) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 119855224012890) (lf 1564735) (lf 1564735)) (node (lf 195719848542244) (lf 1130517868430622782) (lf 195719848542244) (lf 195719848542244)) (lf 3416479)) (node (node (lf 4228112411) (lf 1008926175378800730) (lf 4228112411) (lf 4228112411)) (node (lf 120410416439491) (lf 1130484879725854732) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023543) (lf 747672310840082440) (lf 2023543) (lf 2023543)) (lf 12483354750))) (node (node (node (lf 1122437) (lf 954862087250280472) (lf 1122437) (lf 1122437)) (node (lf 1450149) (lf 112162669314124) (lf 1450149) (lf 1450149)) (node (lf 1531272257522401300) (lf 1130494776672829472) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293467) (lf 828759099599880230) (lf 3293467) (lf 3293467))) (node (node (lf 7674638256168252833928) (lf 117659825176662) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550840499) (lf 1008922871877861460) (lf 12550840499) (lf 12550840499)) (node (lf 69825498701903) (lf 1103489672254357546) (lf 69825498701903) (lf 69825498701903)) (lf 3391835)) (node (node (lf 48929945329673) (lf 11543756906) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228259873) (lf 8456585316) (lf 4228259873) (lf 4228259873)) (node (lf 62129856929895) (lf 138002265882694) (lf 62129856929895) (lf 62129856929895)) (lf 83571944226840)) (node (node (lf 1318945) (lf 12080627812) (lf 1318945) (lf 1318945)) (node (lf 112713566560397) (lf 1130525561656688652) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056379) (lf 6272559594774731063308) (lf 2056379) (lf 2056379)) (lf 116556688949259)))) (node (node (node (node (lf 1335429) (lf 123152148201483) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 102266796179510) (lf 3422871587) (lf 3422871587)) (node (lf 7449862223) (lf 1130525562193559572) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 8781325800401094754324) (lf 3227907) (lf 3227907))) (node (node (lf 253969) (lf 102264782962712) (lf 253969) (lf 253969)) (node (lf 102266259726498) (lf 12483280998) (lf 102266259726498) (lf 102266259726498)) (node (lf 1108007568553951382) (lf 1130494776941264932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326251) (lf 130854232637510) (lf 3326251) (lf 3326251))) (node (node (lf 1243039678253408260) (lf 12483657828) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 101717107957911) (lf 981902373625217110) (lf 101717107957911) (lf 101717107957911)) (node (lf 1004422578034032798) (lf 1130517867491098672) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408231)) (node (node (lf 828750302635262088) (lf 12483723384) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 13758931139) (lf 1130491476527284232) (lf 13758931139) (lf 13758931139)) (node (lf 16040706222) (lf 134706147213400) (lf 16040706222) (lf 16040706222)) (lf 117659824472071))) (node (node (node (lf 4630618117) (lf 9060679782) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 963870382527004726) (lf 12148121765) (lf 12148121765)) (node (lf 12396716473473078771728) (lf 137998776188950) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3178765) (lf 8781397859094644441110) (lf 3178765) (lf 3178765))) (node (node (lf 1302663) (lf 963853890255241240) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 963882477960216652) (lf 7449485359) (lf 7449485359)) (node (lf 12691900407449987498008) (lf 1103503965503078436) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3195205)) (node (node (lf 30238650343447) (lf 116559776186452) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107974297) (lf 117656200757334) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564942032) (lf 16443179096) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359091)) (node (node (lf 14832377997) (lf 116560312975444) (lf 14832377997) (lf 14832377997)) (node (lf 1712265) (lf 137997836664840) (lf 1712265) (lf 1712265)) (node (lf 2056439) (lf 675614716802023432) (lf 2056439) (lf 2056439)) (lf 981884783385329718))) (node (node (node (lf 188423) (lf 954857689203769368) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 100063612026934) (lf 11879637157) (lf 11879637157)) (node (lf 14698586323) (lf 1130507970409906202) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 8191147090228696973344) (lf 3162391) (lf 3162391))) (node (node (lf 5436088337) (lf 83571340247064) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 112158642733132) (lf 16040583343) (lf 16040583343)) (node (lf 15101305045) (lf 1103496269055787046) (lf 15101305045) (lf 15101305045)) (lf 3342673)) (node (node (lf 7896026202252887867526) (lf 123156846067808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341855) (lf 123152148234336) (lf 8523341855) (lf 8523341855)) (node (lf 61029808136231) (lf 1130525565012131902) (lf 61029808136231) (lf 61029808136231)) (lf 3441023)) (node (node (lf 6375858207) (lf 119858848006234) (lf 6375858207) (lf 6375858207)) (node (lf 119860593524939) (lf 1130493675819008012) (lf 119860593524939) (lf 119860593524939)) (node (lf 8121147447) (lf 101164197281800) (lf 8121147447) (lf 8121147447)) (lf 112159246647372))) (node (node (node (lf 221195) (lf 98966247866392) (lf 221195) (lf 221195)) (node (lf 12416589961) (lf 116560715710548) (lf 12416589961) (lf 12416589961)) (node (lf 1098995421161226388) (lf 134702523744288) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277089) (lf 909828290939273254) (lf 3277089) (lf 3277089))) (node (node (lf 1812127763) (lf 12081004650) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 116555078467668) (lf 12282388643) (lf 12282388643)) (node (lf 105784551419033653416149022) (lf 1130514568553513002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162463)) (node (node (lf 10330573015638421454856) (lf 918834391621926966) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4765294659) (lf 8053932134) (lf 4765294659) (lf 4765294659)) (node (lf 62129856897071) (lf 16845045830) (lf 62129856897071) (lf 62129856897071)) (lf 83571944390680)) (node (node (lf 6509830169) (lf 12080627814) (lf 6509830169) (lf 6509830169)) (node (lf 130305886822541) (lf 1130485979774369812) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105589) (lf 7231790286609372577804) (lf 2105589) (lf 2105589)) (lf 117656804687958))))))
set_option maxRecDepth 524288 in
private def p34369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x324c79c8c909f07123c0a74f7f858a02047bf86a10c32192c7c0cc371a8a017c20f80b49eff0b142fa82e90b4230dc69e805f1ef63ce469c4f7d9e5633ca33ac7310ce93dee16280810bea10642b48951051a1a6430e864d016a037462784c319313d362fb822b053d3c6e78d80aa9e5717dc1b5c32106d102ae1b580ab0bf617dc7a681cb1e56326c7ad82af1ed30b5c1b64f4d99da17dc7b48d2b05a23dec1b680ab1e9a0a8c68582c1010201842fb81f31b4a3c8c05a864f0c421a3c7ba4f7b9ed234ac7ad8c9b0bee035c5e98f5903de0da42e485bf04fe0cda7b4c36b198a33b410b80ab0bf617dc17182af05ae0a7c0148f4918de01fc7b48f7701ba3d4c64d4f79893605727b4c5f705ae0a7c0128f6908163c8c06581f31b493dde15d80610bee02d4327862106d21a3c189824e86d73d3405585f7054a0a9c6858d2b01020ae41b581cb03e607bc0f28da5189a326c791805f01ba02d432786210d1e3c6c6768f75815e3dce18983689e3717dc78d83689e8b0b6c1b64f179e2e1a2a797c1d5028d0dae1b583131e9a02ac1538d2b1ee62f4c06c805d1e5e326c1528d0b057217dc1b682db037a33b461180af006a1a2c30c863300da35240b4832318993cbe7978f7317a53cbe7a582db19da17dc1b48f4d01560a9c69582a51a16087415c83131e8a3cba7b9c2791a913dbe3a9868a9e9b2fec0558f6b1eb6326c068807d0bf63dbc68582b31eea07cc0f781eb1b4a31346378f4d02da3dca7a6c05f1e463cac7a680b50582097c6764f7581563d647b54f7384ea2f4a7b8c7550ce13dbe5fd80ab1ed63d6c64d80d11e560b4403e85f70bea0a8414f8cc5005200b401e8f4918de021c31f86190cde0db406381f303de0f8c6d28c4d1b2203fc7b6c4c303493dae2fd85f705620ad416b8f649ed317dc7b3c0b901760db27b2c225053d3cee0f285f70bea3cec28f4ed187ca17d41fb83f31b0e35cc6cc8063081e0dfc7b08da5084e146c28f8521090a3b427b1c7530d893d86207806303b202d4325864f0c32188436c86c9087213b41d74f5f834a02d47aec6710eaa19327adc1e51eb317dc7abc2d106d93d5633c82029e9b03fc02f8f4c9e833d043294f538bee3d460f2836c9e9f03fc05a8f4d8c96193432786190c3a188433c86710cc6080c0d284ed02913d2e2fb836c9e9307ac78e4f47820a056a7a2c061049e1a2c30c863301b23cac7a2816d000a01b27a2c06102da051c1278f3d8cca1cc43484f1f828e01b478cc65f1e2f1d4c31949458eaa1962055c5f706d23c5c2fa8f1912ae25142fb836d05b60da40558f311a1617242df8357189a0cdc78f83410bc62554431860f1d763ada4a2c5f50b8e16fc0f981ef1b4a31346c384a5091e251278cc5f71e3224a279cc3f307bd3c6678c8f39015617dc2fa8c4d1e7a36941b680c905ae147c68584851e3f3d1407c80ff1e3d3d1602f85f706d20db418982b705b6053c6768f438cce08747a0c24f1e7f18a43494f3d89f613ac2fb85c70b7e129448c4f3b81920db279cc5fd0bf217d42e385bf018e07cc0f781eb03ca369463784fb09e2130c6c883df094a251c0e283f30a893cde3ae87278eae1c9a79ac693016a18a43294f338bee17d47944f318bee0b5c14d4f2d8bee0c8c1b440ab839617dc055836c9e57072c2fb85f5039a073c79540af843a093a055c1cb015e02ac2fb85f501920b6c16b8f2d19da342c6d2821d0a3e12141b48313049e1a4431286651e6231bc0da80f9021a041c6268c23029605ac6d04f3183aa3cbe78b8c4c9e5b17dc2fa81dd03b23cae6268c6f1e5304340da4f27816a1a84792c7530c953c8e20d8d868e7702e405d83708c5b18b439d4f218bb218c43074f1f98de3c762fb85f503693af62ec8ebc9e370c846a44f1986d63c5e1918d4886d717dc1b4c36b018a0da278ac5f705be167c063836c9e27174c1d184e508f53c4623986e90be218be317874e8c6318c43ac4f0f82ae0cda786c5d90c213c2e2ea8f0a8c6318c43a285f09e170bd41854f098bb217c2783c227005d3c162f286108d5b1d6c3564f0383ee3c0609681c29dff174c22e84e7025a11f277ec14106351b963a586e48cdb18bc33646e18dc21bd63ad86f49df71bd43ad87448dd71d6c3754ef98bee0d3c1a883030531154e014802b0aa53bde2748091041e071277ac5e9095e05042494ef385aa0a62778c60d0b463bbe3ac875b0e693bb63a4874b0e193bae2f2835d06313ba622884709dcf0d3c1a982251dcb0b5c14c4ee385d21a2c3a986a086a717dc1a9400180120014000840f09160ebc0a48ee18d963b7e39886649dbb0bdc1844229818600ba113c2270452174276dc42707c53b6621580ca9c5313842024e2788463b6270ece291c3a122c7134ed983ce145a76bc4c11d9a3b2a37fc7530dfd3b5627084089da717dc5524ed1875e3b3e21c8a858d8a14f63a986d88a7716fc24f8a848947128c2e1849c8a6b14f429d86088a6714d429986089d972f0c2618bce950b17dc542451987123b2a28ac519018e1452766c1e70a6e108c28d4ecb87e23b2621083da9d8f13a43044ec58bde155c761c7470e2b1d5c38a4ec1878e132a75fc4450896032a75ec5ef0c1e3aee3a28eb98eb61d6275bc5dd096217c275ac5df0be13ace2308463005d3ac611582d504b93abe27684550989) (ReplayFast.packedGroup 6 0x25c42bc896c813b0dac0f78f3301363c6c04e8f3b0c523e2c31246298c523b5e2108fac8c530afc2fa8f910c52037406c8b9f17362f0c76b8569169d3e4620c841d1aed18a67bc85f70c523e446bb46299f8a348c34985b70c522f0c3668fb09f8b17dc66e8f918ad22a6a315c6cf016a18ac32a45b78d161a4c30c86290c661b342db4f3b86d63e447bc8f1b01360afc6638cfd1756107406c8f3b01d23f140648fad19fe0e0c1d886c50d9a186431486330d2601c400382509f8b07bc7998c551f1a019c2fb837101960c4c21182551a0e1a3c0ec8fc38c423ef632780b49f2307bc2fb82d705360dc41528323050d3cee2fb8f3b1a0135be05a864b0c9e186431086330d9216de7c88070813b0dac0f78f331e36026c071807b013a3ef41df8d6f0b6d3f0605a83b10c9e35063a186c891c70a9414d45b780f6238c2fe85c70b6e0a141de847b17062c2c25b8d409adf3de40f78067057e17dc2e385bf0b4235ec680841d05ae35bc14f849b005205727dec3bf0c493ed634987070d9918960408f79057e18947da8d230d1e18843278fbd0b4235ec6338d97083a076405a4fbd8bee2a727dac5f71e7633827bcc06100c6336a312c2bf0bee189479dc5a1153918962fa8ce11af6348c20e8f78813b038c1b581ef1e36026c15f85f5013a028c06e80e10c4a3cec1df8ce11af6348c7bcc6930c521b341d883b5070612146c584270a3d3cee0f780670bea35bc2118ecd01960b5c63c4d6f83de019c2fb8d0119c235ec16b837101960c4c21382551b161a4c1c186290d9a0ec2312c0e1013a0afc2fb8d6f1e7618941df8d0119c20b5c1288f51842a0a7a79dc3bf1b2d35be6b78d959e5a35126b7c09d057e18946918f2d199d348e10e82508c4b0384051809d0d2618a436686251e5a34d2312c3b1076a0dfc2438d95077635ba04dc36b1e36332c03082c91f663cec7bc862503de3da4677821d01360efc68f8f511a4e3f0412886930c521b3468c83b5090e348a7a8c1ef059201847a886cd0c521a4c7e14f519f6601847a884271a32346c2af8fb187060ec204dcccb03de3da4677821d1e66315c04d82c900c217d45d780d701b631f468f8ecd1a4e3ec430e868d1f853ec634c86d31f623eb468d856905193eb62fa8f388c4b3de404f8f3b1e360dac66582c900c230cc7d68f6919de08747de8baf01ae31f40dc8fb518ae093c07f86910c4a19940a38169037a30327dec2851a1d3eb67bc809f01363c6c7d9836b19960b240f28fad1f7317dc2e485bf066e0da27c4c383091e0eda7bccf1b1f660dac66582c91ef2072c0f781eb03ca315c03f8fad1a1d3de679d836b19963c6c7de8f6919de3d2c0648f791f123ee27bcc21d059201847bc8fc384a23f062af8d189ef33ccc62b8fb3059201842fa868f0d261884314864f0d9a02d47bc81d918fa349c7668f511a3d3da62fb8f689f7f157c1d84fbd8bee01fc0408c5719de3c7416b8fbb80520a7a7dccfb30592018405a864f0c421a3c7da8fb69f5b09ec1428fac9f6f01842fb824f015e085467782d7053d3ed62fb8f729f133de47c48f81837231f279dc5f71e760da27bcc1cd039e315c7998c329e770dac6658f6b1e6233bc10e8be71e363ecc16480610626093c34786210c9e3cec03e81cb03ca02d40688c7c9e773e0468f8ccb1ed63cc4677821d05920184189824f0d221894332868f0c42193c5f3807d1f6617242df8f3b016a03440678c7d175e3de414283369f67107468c4f7997ce01f42fa8ecd1a4e107c05a80cf175e06242fa8ecd1e66019c2fe85c70b7e071c0828f789f63107c2108d1b1a323ebe2b4838309860f4279dc5f51e763ccc62b81d9039a349c7668c7c9f03332c7b58f3119de087416480610626093c34886250cca1a3c310864f17ce01f406a8413016a072c79d8f3318ae0764693806100fa104c164868f0c42193c06a80b503961a4c31486cd0d1a18743698f51084e346c68c856907d20e0c1e74f51882601842fa851f090a34642af83b49e77072c1898ccb00c230cc7c481cf03ba3c7463e8d2701f2041c79d8c0d090a052c0b58d2286d717dc16d836b03960db21b5cf1b06d60b6c2fb8f5105b617dc795836906da0c4c19581f303d6343c0408c3704e23e027d6cc7d194e2ebc7c28c3286d70dac7b58f311ef93eae33181469f5303e407f8f4918a93e9e07f8f989f4b01b400281469f4319047cac7550d450dae1b5826106d60b6c7a68f1b0bee3e540e581f303de07ac0f283690626098c61b8fa11a1d3e8e7ce80b49f433e347c04f999f3202d27cfc7430cc53e763318f9b8e86193a7c0cbb300be0afc06c8c8118b63e040b680ff1f3319447cbcedf028d3e5616d8f4a8d4f18a43534f9383aa07646254f9180120ec27c7c56918813e3603f808118a93e2e07080d9178d0dae16d85f706d60db27c4cc5703aa30ca7c3cc5503aa30ba7a7c7530cbd0dae16d8f4d1e36072c0f981ef03d607947be8081058a0dac6538c2b18a231cc66080dd083e3d3c0b68cab04da2e8a1b5cf1b05b63d347be82c5010207940f781f303960dac63e8c331a4e107c7c28f87175d3d3e02f8f4e9f0f09b46874f8580be00dc06b816d1eff01b47bdc0b51e4b3c94319436b9e360b6c7a68f7d043207940f581ef03e6072c06385fb055e17dc1b58f7f0bea027406e80e11ef6)) (q (ReplayFast.packedGroup 6 0xac0838bed182a01f4069803b010e190431f87550ea6193435186971ffe0a7c06482b705b20f8c1748d631aaa168420c8d57016a3b340ee8d5e9fff2fb403e8d1319ea0ae4146821d0432334c65782611a5d3fd614f8cf49fe73ccc2e485bf0bf63ffc769833b066a096c7a68ff29da717dc7fa8ed2a00316845504fff8bee248a7fecf1518be17dc769835d1436316c19e899a9ff701842fb80af049e3d4462a4f158c3a3c527fcc68f049d3fce13082ae8c3b17242df85f71da6248c175861d1fee3ccc14083351fe53fde1408c5a8c3b17dc1b681eb0c393fc60f5836c8c3b316c7ad8c4f1fc617dc30e827f1f723fc444e4ff586ba286a7f9ca1b06ba34ba7f8cc2502da2e6a7f7c5e309ea18427f6cd550832358a7f4c5f71fd13fae0f583709fd30a7414d8029018a3c727f3c03900e13cce0f48f329fcb00cc01a8bed037630527f1c2df1fc30b4404d4fdf85be0db27eec3fb01311d663ad87591e19196632c87550c693f6e62a856918c93b2e7658b9a9faf17d44bb8957129a24c424783c71aed3f4619b81ef06d93f3621280ca9f53001c0384f159e2a026a7c1c05f1a0e33f47d481dd1f053f2e20d8cda9f7317dc0f78f9786460dc27c5c06703de0c8c0ad4f879fc630940e68c289eef072c63c81cd039e31547998c2e8b1b3e5c03086510d2202d42c682569ed71d4c34b4f4982da01b2798c5f507be3e541f28d7f8066022265dc7430d1d2eee6178c09175625ae0b481468e5f03640698b8e8c431d0c31b459180c23f6a18bc56919b9064e02f80b51f3a053a04ec5f512d5026e1b58f1b0bee17d404d82bf013a064c18b8cdd185a3f7c02f8cdb083a3ee42c88cc701020da4189872f18ee07947a980c907c600ac7a48c5303aa03fc05a864f0c42198c0a7896b890a123c28f8ce88e5f020420e82bf1fad0c5e04e836b062e3ee230cc0e101690c5e13d83168b2317dc2fa8fd0862f0a140308193013a3c6c04d82bf12d6164465b8cb517463cc420e855f0c3232ec2d085b704a209545b68b8304420c5c7624619974632d40308ed70c4a2f7a2c8cf1b0136064c03082bf06d6085c2c88bc31f9e3e446bb80d90e5d164678d809b013a25ac2c88fdd01363cc410b80611e360afc128868b0c3218cc5dd8bbf006e01b40b88d7e9e6303640698f8b1dae2e3a5ddcf1b083a1a2c30c86a10c7e17d42db8f6b1dae108428c8b8f07be2eec03e803f1e613dae78d809b057e2f1c2d082e89e630f94045496b80c20afc6158b97187e085c06c841d0abe1cbe2db82508b23064c04e8f1b01360afc1b585910e5e30b461f855f1f991cbe1b5809b013a064c2c88289010216fc2e485f706d20cdc1898f1b0bf6017c798872f04f60abc7b5896a8e5f0dac78d809b032617dc1b48313013a164402f8081057e1cba798c081057e3374397c21d1e61164678d85f71fc2164467f8cdd05ae0a7c7a9836d042a32440e581f303d603746c78c65083e01fc7bb459180be17dc1b483131e360afc2fa8fcb01920b5c1f18cc719fa00ac20e855f1e9220ec12a8f870d1e1884327872f016a0b9c2c84fcb8bea17dc2e385bf06da031c0f983e3094a00b414f8fcb198d3f862fb85f5188230bc7e8c2d7053e0db401680c707c53f2e67e8d070abe123c59a4f958bea0f7c5f783f31af53dd606e80d9173d3cc67e580ae83273c6c0c985691eea020c04d82bf043a01847e8461d8bee0d041b441939e36026c04e808308323dd47f08f951fca187479880cd01ba038406c80d318f234045d58be303ca064c0238099088e084a30ecf311fce073c7c3861d18f13f9e7bb821704f6328a30ecf3103d63c740838c0900c20afc2fb81b906d22f8c189803b010e18fc32086190c3a1a2c351825505d215dc2bd89769fcb3f842fd8fe504f60aba7f2cf951fc23dd478d84190106026c2fb82d7053e3d4c01482151e923f8c7bb80dd01b20a145cf4fe3839e07546274f959fc23dd478d84190106027404d85f71f2a30bc16b829f1ea600a410a8c291e92037461281cd1eed3e5604182bf0bf60a242b4821d050a09ec5cb82af01b23f3414689770af61a647ca82e89fc30dac04e8fb89eeb0dac7ba8cce9fb700d40364f759e360dac04d809d1eea331c2b485fb0bee09ec15789229faf073c142827b174e3e1464f4f75985a106404182bf0bee0b5c14d829f005208e47a48c9f18a607547a98fb918ee3e141428ba6813b0dac78d85f703de02747ba82d706e20c8c69a855f199d3f3e66e855f1aed3dd604e81ef1e663c6c1b58f8d1f9e3f5c7ba8cdd1fb63daa7d0cfa101153f563aa86409e4f3c9c1744f6b86d6026c7ef8f1b1ed63f527efc0e101a6338476b8be09fab3c6c04d82bf05d21a8430c8fd49ed716842bd8ce11dae3dac4bb4f7583de3ccc04e8fcf1f1a3c6c10e806101360afc2fb8f751fbb3c6c7edc5770b0a17dc5544fd998a6157c6314fd79e363f3c2b485fb0bee248c157823f13353f5634b828e9fa73ae43894fd18bee3dd614686990c3a1a347ba4fcf813a3c6c1b58cc70abe33f25abc57b0aee2d5a7e6c08100c208746918fcb851a1a347e4c7550d313e6e7cd868e9f8f01846914fc58af22d4a7d6c1cd1e7702d4044864b0ea618fa4b8c053013118a62fb8a9f0af22a6a312c0330b6e01c41288633002e186436283b0813b02747b58f1b12d6) (ReplayFast.packedGroup 6 0x7840f681eb1abe32641bb8d4504ce349a054d011049207840f681eb0396031c06280bf0bea0c4c0548ce91abe32648098d071a8a0204161826119823e14821904b1b1d410e20a8d82815309240f081eb0396031c062805d0bea17dc054902519a631dc7e58f492066331c14f802d07c6337404190430eaa19040438be1205641461bb8ccaa08719341ac80b4a06709247a48fcb2022078463b816d03d6334c81281cb00ba02041618f7e9e9300cc01a8be10376301a651c05d007201ba054d01103c2031c65180a9082e104420d8d77191a3e540b680332045328e80881e103d6017481986c50ea618cc651803720863d246425043994600dc81986c50ea618cc809901103c201748218c791e93035c7a4504f8596342a821d0330d921d0c32781e10396017403580810586410c05a80d71eea099c63e50398ad2411a651d0330d921d0c32781e103d6072c02e904f04c2328c6578c7301020b0c81c504fa0661b243a1864f202607840f581cb19e6413c0409043195d413e18980c5017e413a821c05d0586320481cc0d7016940ce1899011018a02fc81990432072413e111825ca073031c02e85f5196e0f8c81c8cb49947404c67982611945410e808805d03d60c4c819904d2026031c2fa904319fe33f481c83e2a09b031c06280bf0bea3554825c3e3005a0972821c081206640440f081cb018e01742fa82c31f0a32441f18c8d20730df424783aea067404c80881a1051a07840f581cb010640cc2b48cf518f20b2c67982611f0a328a819c3132066031c06280bf04ba167c1118cc4a067020c809901103c207ac0e580c7018a167c6b18c9b1a160b0c7c250119e6607ac61d8249185a07846148377186e099c6194f518a4e10fa124c1e103da07ac79981cb018a01748198249185230ec62580d7058e40d48089039016a193c3a1868f018a17dc057824f1ea230ba808cf3303d6092461d81e118520ddc619424983c201ac124901101ae3dd463e5011a06607840f68f330396031c02e9043058e3c7c623816d180632640dd8bdd00fa3e94349870720213e9606285f7015e093c7a88c789e3f01747d287070d26093c00980071e3d092681981e103da072c062805d0bee410c163904b049232640b68fa50e0e1a4c057824f1ea2341a7d2c05d0c76199c7d2504ba0860b1c81981e10396031402e80d7019e2f740dd902b180631e40b480fb015e3cf40a34249a0860b1c81981cb018e031402e82490e621944348824f001e02d4824c59f208b107c7914249a08640cc79981eb0b9216fc124833b208a40fc824904a9f373e6c12a504b8bee2882824c1e1018e031430590478b3e326a822d0331e6607ac2e485bf04920cec8205043a0663ccc0f585c90b7e092419d81e103da072c02e85f51fca32146af80d702da01b431986370c721d4c3a187310cbe19f481f814d149a13d410150418bea17dc509503f8cfe19940e5805d02da05342768202a07731e48068c72a06740cc0f081eb1e6630a461d903b06ee40c281dcf3303da312c81a81eb18760b1c0f08c2901ae072c062805d207202d432587530c7e40ec5ec903d8066021a81dcf3303da312c81a81eb18760b1c0f08c2901ae072c02e80c5207202d432587530c6606ec5ff803502e601b281cc08100fa30bc81bd02b17b140d620d8c3ea06707840f580c500ba0c547f28c8501ae05b403686330c6a1d4c3aa864b0cbe190481980a705760b046898cf52056021c5f6503383d60784642816d03da357c0e5805d2066305407d8149091e3542819c1eb03c2321406b81ed1abe072c063805d03762fb403e80b5082e104420d8f311aa940c66898315186540be7cf86729ecb194c145869d8e0e1a72653c5f7194e3d94677500d844a4032816c6c9075d1b063a186c09f1704147c546cf8d6a1b3a815c5f705460a6a814c64d01693d7605a8f5d0345409e05a843f0a7a192a812c0d7019e31dc0dc8be0a01b17dc150829c988f05a48064bcb988e2f2a811c05d019e021c03790218c42190a80fc0ff028d407622a84ed098d406e2fb81eb1ead4066040828aa02f17ec2fb82b505664056166829ea02717dc80150118ca6191c05a8411082e106c7988c90a01f3e7c33e500d82e630a2805c6df0d6a1922801c22b05aa0a7a7fec69d00321c1c3134f259896182c6264c979e4a01ba623cc47185205e45cb4c4782e205bc5cf4bcb988e325c0b68bca9fe7114c25b8f108c5f18bc3744f4d9dda14b278ac5d90bdd2c9e3ae86f78eae1bda3a4c74b0e911b8e32980b48d47317c7998c3a8c3b1d5c371428d8bea17dc30e8f151ffa3ccc7f98d131876017c3518c85039e2c9c06280c703da357c1468cf5053e3d34016822519a60f8c65782bb1aaa020c20b9002851b0a34804c59b1ac5401620d8d50851b107c1464b279e663fcc61d86a3190a073c02f8d130bfa17d42fb81b5005200ac08381c9200a33d48048b271ac60a34205841907c63552146c2b90102037405a864d1a5e1d5434c826f051a08746694b27990a30ec2fe85bf0bf2171c2cd84250856355c6af85451aa21294293848f164d4026064859505c2401e1378d2ea00b3ccc61d81cf0bea17dc7f4829f054a025c06482b705b232bc1ef8d631aaa020c20c90039f0a3ffe6978285176d1a8e7f98f331876017c68985f50bee07840da81b90052))) (q (q (ReplayFast.packedGroup 6 0x1742fa85f7053e00b411283e31982363c01b84192071329e81a824903c607bc0e5805d083e3e9466b902300fe02d432787430d923cc46538c7720a2334a653d03b03de078c06285f7042a085c7fa829f194e0ddc63c503b883e072c02e807f016a193c3a1868f03de078c79a824f0abe0c4c6a8903b192241562619010a0770ddc80884c31a35408e12481ef03c602a48114cd7849207bc0f18fa50152335c811cc5f189e0ddc62b4fa5883e40d405481cb018e01742fa8fa5051a408c7c68fdb016a0f8c3278fd918c60df43a186c90761408e05481cb018a01748158bdb00fa408a81cc0b5206f192c3a9863300e13e9620f90350492078c0f781cb018a02fc02e85f700fe02d4325864f0ca21d4c3a187310c661b24347870519ae3cc481b8c77190a324463c903b0c16130c14f8c030a0a00a47d28165090a0c4c0af5037883e40d40e5805d00fe02d432787430d92335c79886510e621c1432587530c7e09240f780c52072182c81b84c319fe40ac81e8bf0a07301fc0628cf5205640f45f650378492078c0e585010a4a340c05480c50bfa40ac0e24f31818e031402e85f50bee0f8c016837d053e331c7df8cfc99af107c81a81cb00ba01fc05a864f0e861a3c32587530c7e09240f181ef018e17d481b83df07c60f9481c8389085e3b5c66b90551e61335e03f8cd717c200e4044505580ba41062af8d22a073031c2fa824903de078c20f81cb00ba01fc05a903707c60df432787430d9240e463b8fbf191940e682b824903c617e42fe85450bea031c0f7841f0396017403f80b5206e0f7c1f2864b0ea61b6431f85f72072182c54f8a950a4e3cc42af8ce0a073355c2938438a06f17d42fb8bff06ea416c6aa4bff8bea17dc5ff50358492078c82b80a9018a17d42fb80d701b2033c06d8c4f1932326c63e8bdd192640ac76b8c7917ff416c6484249a0ae092405481cb018a01746128c2d189601fc820903517fe30bc3488c4d0592415479a80d9019e40dc6194f359e6a09425ffc249018e031481c8249185a0b0482b8c4b206a02a461285f50bee2ffc620905b898641662b48a8c97ff41040548c2500fe072c063805d0bea0f8c61f837d0712157c61e803907621b1c36487550e86186c3278019016a03f406b80cf17fe30a40de8bd8a0af09240f881f31876079c6148c3706ee0a0461950558abe30fa820c0c50bee085410e829f185d40e62cf8c4ca01300dc0384bcb883a3232348c0c7018a166a124c249015203145e58ed30d22317c7a98c4e9da7079c0f98c848d2303141248bcb1da640e4063869120124102823c00900e141067fa80ff00ba411c12886930e0e1b3482a8d550986410282ac0c70bea0f8c6a8837d091e106c1db5047818e03142cf8d630abe3542820c07f039619dc0d247418eae1d042d9500985924022348d0390492031c06285f71ea60da418986910592411a348c05d027a072c03586909da7357c7a98c98979740e4124813d015217242df835706763b4c820904317960c5416381cb018e031402e85f714424154383869304aa16142cf8da4a0ab0174333901f02e236725e5c315058e04f40e5805d00d6079c348cbcb0d22407a824c21d05151a4633287310d223e92821cc6d03ce313a820c31520813fe63a18ff8a0834104275813d0b7e17dc2e38a2109f6127c5085039849204f406285c90b7e17dc2e38c771ea6079c19d8cd319d2336c252848f14220d7454350118bea17dc820835d1521300e02e8c0299cb03fc03f901103450926124903919c940fe7bd80749feb03142fb8215043a3fd281cc16d01ae072c81f82030cfa1d0c31b9038a07f07dc05485f706260da418a8c5f01fe04f40fa816d039601742fa85210a2a12140a4865f0ea618cc81cc16d2067035c812c05d00e940462fa86730ce21d0c3aa86630cf605241018fab890a148428a4ce58bee0924189836902da035c0fb80a9039601742fe8c5319a601fc07f835d113e070c0d1812d0ce619c45408ce50e861d54331867b0292129c1014fa3888e1522601c03700d919160b680d705763c7a124c2490bfa07dc05481c500ba05b40e58645203e197c3a9863302da035c0e580c7018a017478f806d05760b041648037194e40ac7d1464582da035c05481cb018a3c7c15d82c118ae40ac62a4249815205b40e5805d18a601fc07f901f0cc61d0c33981a28153031c06285f50b9216fc2fb8f3303d607b40f08249202202a4601833b204a334c6748c771e9240cc663829f005a0f8c66e808306ee4104665903f20561cc45f08645010d311e0438be0980740440f081ed1e66031c062901320861ff48248c028ffb17f42df85f90b8e020403e808318f22f8c67f8cfd1dae123c25285451a02149c3fe4c03a02602a480881e103d6072c02e8c0319ea31e406b816d207202d43278c470e8600147d55039a026031c06282cb1f47166c6854c47a02207848098c7902da035c64b4c03a02207840f58f330396017481c8fa3188e05b46428c030586408e01980b50c961d4c31f80869f4740e4054901103d6072c02e9023000a3f940a382c31f4540e60679038a0a701747bf504b85860ae4689502383d6072c06380c500ba408c81c8c97016a0b0c1629008992f017464b4c0397ba06ec601503983420a340f080c7018a035c06d8c9317ba3b5c81c8c90a087) (ReplayFast.packedGroup 6 0x165a7d8c40d00ba3ec2838c05d076107d602e85f720260a7c6748225058e07d46604be781b2033c5f3506f83b201fc02e8bff19fa033c019841b20711a5e03886330ea61a5c145506d81921652830cf5b1a352c8e2fb829f004a2c8a82ec4250b35416e68d80f320b30ddc6484b238bf617dc14d829f01960894591503b8852166a81bc3af00de40d6242816502b93ea602e8fa89f5f009c0654f618bee3d061b68d5498533d0405a4b2381d20ad258fc5f705b20a7c01685f508520f8a12fc05d0bee33fc6c5901305b2036c12f4aa3856e166a543c4250d4b0b642cd453b85b20a7a1e2c07f01b63d8212fc29f19ba08941638249996e07d605a8037206d02a606280c7015207d406780db04922f6c6338ed70b36416a124c1f501b6033c06380c50bea17dc1e281e704be3e5429d859b04921a946c790591b491a96124853b03ea033c06d80c704be3e541e281e50bea17dc5468a91150e182c3524a878a7617dc2fa80c5018e166c1e281e3189a2a1c54184891b41092606280c70492166c29d83c503ce07940f190130bea33d46178d071a16182c5438b230912340a543c3c503ce078c2df85c7093d14ee0fa80cf01b6031c12f8f95078a079c0f281e3018a16fc2fb85c71aa230a42cd8d870a76363c305849f1b1a1224543453b84be0f140f380c5018e09240fa80cf01b6166c6c3901319fa078c61485f70b8e130c2b48d9d0a7605c444e8209152612b4551425f878a079c0f281e303ea036c0678249202617d42df85f70b8e1294348825f1ffa2c7c5468a831522407c2b4860b19123ebc625501f9b4a123c6264b1f8b8e16fc25285f51abe30ec6b18d5717da123c76b86a5163d3ff62e385bf094a17d467a8c2f1a0e342c247860b1645097e34885c7078a079c2df81e3094a07940fa80db019e03646148c731f5e3224261825f1a4d3ebe7918f6d1f5b2fdc76b8d969edb17dc7d64f2397f63b5c6cc4c899b22363c305905c84bf092480981f5019e036c1e281e717fe078c61480ff0d2202840548f8d0706130c6d285691eda097c6604c739abe355c5f684c31e4530a67b98bd91dae310a5ffcd0717c634042618ed719fd0f160fa80d7019e2f7406d8c931dae3244124901318f21a4464d85690bea17dc5ff8381151a32241e283fb14e52ffe0fa80d7019e2f7406d8c931dae3244124901318f21a4464d856901b231f405080a91f1a2ffc64c81f1185203fc7b6825f18e53db602e803704323ff41484d3580ba002403746558caa02d20fac1f51eda34d41244f739896130c6204d3584ce34d2769c7430c3d35368278fae987b017481c41f5815209248098f8d03960174348903b03ea31bc62a906d058a02d20fad0610d22092480985f50bee30f454681f503e633d46b18d4d0d4b15a46aa41f58bea407c2fb8c3d151a2a443528691015207d478d8ce58b0a2a2a61ec6a520c2072c02e8c3d03e63b4c6728c3a987b407c352903b0d2202a412490131f1a072c02e81f51e3630f405a82c51ee603fc6174c3d987a407e35290610d22092480985f50b7e171c0fb81e503ce40d467a8d631a9a30ec252848f1aaa15a42618b1e9f5f33d41628d629ee7092480980a90396031c02e85f503ea3c6c1628c79185e341c24784c320c633fc33283e30e620df436583ae987b193c3a186630d4a092405481cb00ba17dc0fa8f2b190230f40b68f73203d30f635280c70bea312c2618c4107c641341c48c3c8d4b418481d8691015209248098f8d0396017409e81ef0d4a33d46b182c5016a19343aa86d31a9a3ebc6aa4d4d815209248098f8d2076072c02e90610d22358c67a82c5016a031c2fa83e3209a0e246a65061a0761a44054824920263e340e5805d209e02d4830906c9e4b3e342fa85f7152206ac07f8f24a0db1a4405480c70bea416c1f1904d07123182835c3e507bd41a60b4806ea0cf0f9421c506582d20522831c05d02da0522830c0a90492404c7c6903b03960174348904f016a19343aa86710c961d4c3198071000a068a82fc0f9034541762e384eb0b7e12942fa85f715222a1c261848f1881416e12490130152415e1468fdb18dd41462b483d0a09f0b0c827504d8c961d4c319805d1fcd40ee34880a90396017420e841b18de36940f381f119363134672c16d19c9409e2939026a06b3b4c6af81e51931408e7958d44a00b188436e4ff58ad20a4400981a287970b0c00a801703560f2c1484f6d9eda09241378d0e9f5b123c3058a869edb031c062859b1ed935be02e8d6e9edb017405482491f5a0dac8098ca706e6404c7c681cb1da6321462f8d5f03c6401461d80b501fe19343aa86711eda072c802904d0626354424781929f5b092406380c50b360dac1bb90069f4b05b480f4f919f22361c20a8d908d4b357c0f88c3a8c6f18dc3a186a505d13cc632580b49e473b5c6aa4ca7a0960af467a4249818e03142cd824903de329c66bccd705920b2c6694cd799da0b1c6b14ca7a06a09240f19057194e326c6d280a918de01fc0e5805d1e4602d432687550ce2031c2fa81a3034e005400284c31b220f7c6c383e51f5a2fec76b8f611b31329e81a9057194e33a466b841d1b05335e66b8d07043a02a4636807f0396031c02e85f5016a193432787550e861a6436482910ad2363c1f18d8306fa3efa66bc0a918da01fc0e580c7018a)) (q (ReplayFast.packedGroup 6 0xb846a4859301ae033c06d8c7305b63c6c1b54593853641b412482e11a921ac4162904503b201fc02e85f5016a192c32786530ea61d0c383863f0db21b243998a9506d6344c6a883611aae358c639436186c216847dc8592952b41b4822807f03b20a6c12482e11a921ac4162805d016a193c3a186c90c961d4c36c80a9059e33e47df80a919f217f42fc85f71f5e2a9454a8fb980ba17d47d285771f713e9602e85f51f493efe6ab8f2b1a793ee621f843b09da0f941d7837d07c135260ec807f1f860b3c7f38fc3059e0b0c144904500ba17ec2fb80b51a92192c327860b0ea61d0c36c86c91f723efc76b82b112513f0e7e180db015201a406680cb084203641358d1e9f870b0c03485f5208a02a402e80b50c96193c3a987430db21b241358d490c163ee47df842107be112622480ca9f7f09bc69e4fb98bee2a942fa904500ba2aa42bb85a11a323e9683883b506fa13b46c6d06707c135261378d489ac7108454fd06b1afd0b8614d824920da2a7c1708d6301b2033c06d8c7305a23e926b1d06d04920a6c54f82e10bea03241f1837d056e41140ec807f00ba02d432787430d923f8483686b100ba35447df8cd285c30a241ab82e10bee36341e24a9f849202a46b18a9f01ae036406780db18e63e9478dccf91eb6324a54fc29b20da358c54f8f1b208a01fc0ec86b1058a017405a864f0e861a3c820809b19a53c6e04d8d50953f41b4822807f03b20a6c6b186b1058a017405a864f0e861a3c364864b0ea61b6412480a90bfa17e42fb8cf91e363ebc54f8aa50aee3ee454acd511eb632342a28a949f73157c7a88cd31eb631da7d7c0a90bee0d847c1c36d1aa13c6e78d8d7a9ecb0db46694f4586260dc267cc5f519f13c6e16280a900ba17dc6708d57043a157c1b8831304ad358e83682490536076403f85f71b1a358a768c38901ce10226b1cd63019e036c7914d6399da0874161904500ba3d9405a4cf9884203d47d783e286c301741b043c5850235221b0c5f509f613c41d7843906fa0f941f0429b815217dc1b0829b20263d1467a429ba0da0d84358904503b201fc1e2829b056e0b5c1668d5119a6344c2af80d91add0a6e1e2906d06c21ac412480a90bee227c14d86b386da335a14dc5f50bee0a7c01683e107ca0a6c82281d900fe1aca358cf1b1ac50f161b0824920da41140ec807f00ba342c6638cf505920f1444f8fc30d610f168368d0b198e0b2467e82490bea03241ef83e307ca0df41e2906e8d63198c05485f706e20c4c7c18c2f1f7233ca1b0c24920da41140ec807f00ba17d41b080c9056e0f8c1c486b120260b3c67c8cef0072036481c46b184920d8406482b70d620b347688fe781b2036c7d2cbe71dae347a768d06d0bea09241f18389208a076403f805d0bee02d432587530c662ffc6c6c60b154a2a7c2bb8aa89913025c2044bff80ba3f9c6b946b1a0da1ac46854361849241b482281d900fe01742fa889f06c2404c82780b517fe14648268cf897ff404c6808d0b0c1617dc135907d19dd227e05485f7019a036406780db17fe0a7c01280cb0842347c8158bf286c341b41ab8cd70bea092482281d900fe01742fb80b50c961d4c31f83610d620a6c14f802d07c20f94359c05d016a192c3a9863f011a025c5f08bef0abe35ba358c60b0bee33f4663855f153d0d8603f80a90bea17dc685829f005a08941f08cc507ca3b4401b808b17f50926261824920fe130c1248361059e0dcc68d4361a0da130c6c8860b0d6633fc12482b7018241140ec807f015201742fb8cdd043a322405a80d719220d8418983151ee634e40c5889f02b604146c6817718310d8602e83611ff21ac2644c4c319ba087403f8f648d67092415b80c120da130c6c8904503b201fc054805d05ae404c1668d5519ba346c30580d9016a193432887550e6219c4359836106260c541bb8f731a7232440c5905f02b50926839906d0986364482281d900fe02a402e85f7049233fc1628c8920b635541b8831320c202d4326864f0eaa1d0c34c86631f4a41e2830c0d701b24184648505b8bee182c3eb80cb01ea416a644d06d098636441248cff058a41140ec807f00ba322405a80d701b2324468d8f5b1aaa182c83d4c89a0da130c6c8824919fe0b140ec80a900ba17dc32787430cc61a3c6448d5506e20c4c83a8cdd1f4b3e941b54c898ca21cc43598d770186364416281d90b7e171c305836119120c4c83d8d1b06ee324469c818b0936058283dc26b20ef36442fb9080849341b42618d91208a076403f824901b2033c68d902b17e141ce83684c3208a076403f80a900ba362c06d9077056e02d432887310d6641ec67f907320ff3f8c6aa50738176130c6c58d910bee182c83982cf20fd41ce26190731b2142067e78a9ea0f7362c6c885f705ae0b346aa8d1b0c1641f283bc4c31b16036c8368d91208a076403f80a900ba17dc83b824919fe0b1405a864d0c9e1d543a186990cc641e4034907b1aaa0dc41b583131f4b0cac7ad8f731f4a324283dcd8b1b2217dc30580cb20f603c483fcd1b20fb1684554507b9b1617f42fc85f70a8a324454ac527152941e666e821d058a01fc145424980ba17dc809829f19ba08941648248a0ef41b4216507580ba02ba839c1d9058a182c1b084c30bfa17e466e8375062a32447b98d39031614fc109506da0da) (q (ReplayFast.packedGroup 6 0x2a82662c06d049229c421380c9015217dc7a08249085601b435880c9015217dc2b48a9b0abe3d92538c249085601b45388cc520260dac67a4cc5849210ac538806d0d622f7c623c55f1552332a5efc5f70c522a725eec2bf0592332a538c06d14e2404c7be8cf494e301b4124842b0d62109c211840b019201fc054805d1ec229c45ee8d4919ea331c7ad82c9198a3ddc3154bdd80da2fb45ef8f5b039a2f72538c5fd0bf602141f484050bee29cc53b858514e12f7e036824908561ac42058be317c20b245ef489f80660e0c1f480890c8619043a187550d921b6c12f406d849217d403680d701b6311c44f4ff5862a15a450d4c47849201b406b80cf01b63fd406c8fa11a7a0334054806b0bea311c7fc8fab1dae0f7c1fb83c09ff301a416780ca988f09242138c469feb17d45f98ecd17b93eae2fa85f7153e3eac7668c91193631dc2b48d629f57362c6cc856905153e862fa8c7d1d9a347a69ec5f51a7a3b3463c8d4917b934f65f98d491a01311e03680db019e0364124842317fe362c68f8bf31a9234042b4826b05151a5e3388699188d0a2e2fb8d6319c101b612480a90bea01b41618fab084e146c1458d3d0d2e3f847d08d6788263efc6c346978bea092421383e30712359c03f8cdb043a00e402e86969ad73b340e24d3d851609247d5842700da10742078ff51f7e1a2e2fa842707c60e241be802b004e02a428d83df088e0b0c03f80a900ba33846b5821d007201c431987530c2e1a2c00c80af01fa03fc1898c1d1886056c0c38d3c9feb17d412484270152146c7f3c3df088e36627f0c5f507c60e2401383df0bf60b3c67c80cb01ce3b527d5c24905163e546bb824905163e54206840b1f423ea654f8f909f4317d46bd8d19191b3b341bb8c8c9f2b17d420a840f1f22362c766905d19220b4c1bb8d1a9e470b3c2cd42e183ae01fc1704d738856361a145c06d058601fc0eb805d016a19343aa86990c961d4c3198fa90515327e02e9046988f0b0c0eb807f1fe92ffe211842b1b31097e02e85f5075e3eac21c406d83ae092403f85f50bee01b421383df07c60f94016838904be238c58f829f059a2ffc6c38d191ace104c01c8f951f42311a5ffc41d081e35cc7918bff0072408404548e38bea109c054851b07be33f420784471a01097e2fa80a9084e147c24283e307120df4016835700ba17dc12f9013163e0a7c66b82cd016a192c32787530e8618cc3648bff193e01741d7425f8bea109c1f1837d00ba33f47e186c90e86193c05a82b72076413a036c24904be3e4447182cb03ae092403f805d016a192c32787530e861b64364806d202633fc67e901300ba17d41c18fc3084609ac6808cef0b4210fc7d583ae9f8702a402e85f51fc101b647182cb03ae09247e18bdf00da09240eb807f0596017405a8c9f8c961d4c3508d19188f0b2c2fa82e906ee168444fcc8d1d9a35ea036c2cb00fe075c02e80b50c9e1d0c34786c90c961d4c31980a90bee311c66e8fcf04a2095410a8017000e0c4c18a829f076e01b462080c1090a227a623c07f00ba02d432787430d9202a42fa8383188e327c0648fe18a3e12141d74c9f8c961d4c319805d0bee0a7c1129009193d311e1c1805d016a193c3a186c9015217d42fb855f076e121428f80c9053e085479a4bdf80fe017405a85f7059a40346a4829f042a2f7c6234cb581e21522623c64b0ea618fc03f8cb517de00dc0434bdf80fe017405a864b0ea618fc5ef8037188e3da602e8f6897bf192c3a9863f00fe40f45ef4fc3859601fc0eb805d016a193c3a186c919fe331c67e8cc5815201742fa83830abe0edc7d884851a02108c28f48e38492097c6c88f911a16404c1ab8cd703ae01fc02e80b50c96193c3a987430c661b246c38383015201742fa85f7075e01c42428033006e147c5fd8cc50192238a12fc42b04be3efe16e859a84bf31cc6b78fad04bd3ebe18a8f1e9f5b36546bb8cfd081a2a1c6bd4d95882a103c67f8a871b1535be15e82c71995097e21581d700fe017405a864f0e861b2412f86a519f9097e2fa80a90856147c242805d04be0e0c1d7425f99fe2a1c12f4c7388562a7e169859e85c303fc14dc3150325092683682490536360c1708d6f153e357c6398d951f2531ce6d28c73058a107403f805d043a3da62af8f34953f35bc03f81d7153d35be06780db1f592a7e6d282c50bea360c20e805d016a192c3a9863f1ed2349c6b78aa91b2e3b5c2108a9f17ed2aa62fb85a1155216145504f699b4a360c20e82c500ba02d432587530c66193c3a186c90d1e09ac6d282c51b061074054805d0bee33a410e855f04ae1f3c1d883b506260c540048485189601bc44fc16502c10b8683682491b4a360c20e807f1a0e404c67482c90abe227c1708d5f03ae3da244fc2491a0e0a6c06c889f059a349a7b4cd6f1b050a6e124829b01b2349c1408d449ac7157c54d4d49859a40aa14dc2491b1e0a6c54a8d5e98e7408c6744a95a0da026c2c9c0a91eb10b860548f68853741b41248da5083201fc02e81d7059602d432687550ce21a6414d90131fea341a14dd06d0492369420c807f03ae017416580b50c9a1d5434c8ce90536341c2b4821d05210a6e124906d1b4a106403f81d700ba0b2c05a829b06e6349a14dc64b0ea618fc124807f059a40ac81e8bf6849341b405482490536) (ReplayFast.packedGroup 6 0x1b145a98b4f0ea615e436c843e97c301b403f842b084e35443588d550abe0e0c7d88d8d0da71b1c34cc7550da5092612483ab8816103c2098a9f1b0d09260428249153e335c2fa80a90a3e121454f807f03ae017405a864f0e861b2412f864d0eaa1b4c32587530db218cc28d85211b0e10e41f283ab07be35da1d5c06d00fe327c1f4905117de352467e425f80ba32d2124c1d7010a01b403f805d0856109c66b80b50c96193432787530eaa1d0c36c86d30d92092466d8cdd19da0e0c5f0825e849301fc0eb805d016a19343aa86d30d32192c3a986330856109c061806d075635dc1248c9f07990eae03f81d700ba02d432787430d9219343aa86710c961d4c319806d015217d42fb81ab151603e400a800501fe157c1d7806f206a3132042c08507563542792c4111b050eae1d5808500da2a7c63b4f2380ba02d432587530c6601c40038f34875702141d58d509b1b41441e68cf507d235245f643ab810a01b402e83ab1b19368632687550ce2075c036807f034d141630585049b1b01b463bc5f50bee360c6c383cb8c162a421d5c1d7081601fc2148d7719b60b1c05a864b0c9a1d4c3aa863f0ce21a643698249079a00241e58cfd1a92022c5f74249858e01fc1f48bef1a92412467e408580da01fc02e85f5081e021454f8cd70492357c66986b103b2157c05a8b53169e192c32785790ea61d0c36c86c9087e13d465a4249810a2a7c66b840f00da01fc0d080a900ba17d42e485bf03ae02d4326864f0eaa1d0c33886c9196a121412480f107560f8c013802b01960b34792816302ba062c19943ab8c9e1d0c364864d0eaa1b4c207806d00fe0eac8388c771f9e157c1e68be1a0a20fa46638d4917c131de6d284871b410eae2fa83830756363c6c88b578c162d4a124c40f153e193c3a186c90c9a1d5436986710c961d4c36c81d700da17d46c6824907be0f8c1f2837d08762d5c8384249881e01b403f824920e23f3c2af83d119d231dc2bb8f509b1b10bc2fc85fd0a8a01b42fa85f71b4a326c6adc527151132d61d783b506fa0e0c7a08fcf1b210216207806d00fe01742fa80851abe334c0ec8d3d0d62335c2af80b516a62d3c325864f0af21d4c3a186d90d9210fc27a83b483eb2fb46a48cf4810b103c217807f015201740eb8d3d19ae10b405a864b0c9a193c3a987550e8618cc36c86710d92021424281f5196a356c0b2818300de002401a90711846157c6034d5b818617d40ae8d5b005614846c64cb5818601b40d080a90bfa17242df8cb502c605741998187038507d603f81d700ba02d432687550ce2032403681a10bee3c9480f81f5053e123c10a8f691859021632787430d9219343aa867103ae103c036807f00ba02141d74d5b817a084a145c05d0c9a193c3aa87430ce21b2414583ae9a7b03242cb4cb583ae01fc07c81a48517075c124c06d00fe021600a81aa80db02a42fb824900da021406b80d901b60f647ab8fa0810b02a4042828b1eb2026a538c0b51f3a0522042c06d010a3544359c0a90bee3f7a145c08500da3542042c2490bea02a4538851f090a01b403f805d010a0a2c3598fbf0d620dac20e8d131ab60f6415f81cd02f2311e05a864b0c9e1d4c3a186330d9201bc00483ae8d670a2c0428a7100da092403f805d0d661ac420e8f2b17ba1b243a1864f016a073404d83d98bea0f62359ca7105162a8c3598415049217d4054851b00da166c16f8d571aaa2aa622383de8d670a2c12485f5015229c428f848500fe01743598a85816a192c32787530e8618cc3649047075d1ace03682490bea07342cf82df07b3355c7668c84851702142fa8249015229c428d85210a3e1214036805d081e0a2c7df86b106d6344c2d0843f0dba1d0c3648aa907690a2e04285f5049202a4538851b0a42147c242806d00ba16543588c47150902162fa8249015229c428d851f00da01fc02e85bf0bee171c0428fe1059e0f641458f230d623e4465a82c51ec202d469e86b31aa93d860d085f7039a3e1c6428f1b86560dc269ec383090a01743278743205932d680985f50a3e16fc2fb85c719ea1ace1b8832b09410f6653882490bea02a428d8085085e17f42fc8cb51ff10216538806d049201fc054805d153e1ac420e83d90d663cac36487430c9e02d40e680850516324464282d11e350a2e2fa8ecd1eb6355a042c06d14e22a7c358841d00fe02a41ec86b300ba092479586c90e86193c05a81cd0d8a1d4c31f81a10bfa17d41e18fab1a7a02140198089078e35ac1454f2b883a17d4054851f090a0174795837d07063d047e783b49e8317d41f146b38bee0adc3594f2b883a3f0a1ecc06d14e22a7c358841d0bea0924054851b0a42147c242807f00ba3cac1ec8f610abe3d0466982c51eb602d40e68c769ec3017453882490bea02a428f84850a3614840368a9f150a1ac27a0c5f50bee3f3c2af83e3198e00b480a4a85883a18a41da8a85087d0f6620e85f50c96193c3a987430db21b2421c83af076a0f941be83d91f9d3cae0368a71153e1ac420e85f5049202a428d85210a3e121402e8383075e1b143a986d9087e10e41e385f7154a15ec5ef4a71815203242fb806d1f0602a406485f700da09242118a7106da355a662c569200129c60368249084e33145388d551e5634e2538c06d049210ac3588a710bee15a45528a9b0af6))))) (q (q (q (ReplayFast.packedGroup 6 0x1896135806d18de0b2c06d840b051a17d4629855f0c4a3f6c2138c6d17e62d5a312c06d00ba35243128bda97e701b46378c530abe0b2c06d842f0816017404d842d18da182c4228bdd816a192c32787530e861b643648fa496a33ccc554c1b500522a2a547c48f20c92a2e2e485bf04ba099c19a4a87858e331a315c1b50046041c31580ca8f9701b406b80cf01b6324c5f981b918cd1ace247906518391a2e01a90688c57039c07881c88b2f0ebc2c9cf630c65162e2128a9e814301b405485f50bee317c0508cf4878b01b405485f50bee318c0508cfc849301b405485f50bee319467f80a19f7606d204dc1db03be312c7998c6c810b0174041862b1f6101b604280d701b201b40508c7d01360b7c7a940a18b2601b604280db01b2035c03680a104923e847928d26849301b4050824886d7062c19d42498bee17d45488a8d151616141e240a18492109454f808501b201b468980a120210a2e7b886c6814302a41248425153e021406d80d9051617dc03685f5019a1f2c06582dd1996027c0508aa88493021406d80d91a3e02ae1698596810b0214055809b0d6602ae124808500da17d42fb836b208a238c54780ab151a2a442c58b50815709241b5904501561ac45438d5e86d709241b582dd0816166a1b5c68b1aa21a2c6728bdd0bea32346c6806d06d60924808806d1a7a33a26c6c36b00da09247e5901100da34f605880b3155301fc02e8313015e1a4c3838677034d1a2e672836b0492102c05485f5082a106c3458d5f1aaa2aa428d468b8492106c20a80ab010a01b469e868b1f2934f614485f50bf617dc6c78ed70562246a672c36b0156355c6bd824908163efc05584150836362c3458d9697bb09242058fbf010a344c1b58d19049202ac04284150836346c3458d2686d70924055808506d641144718a8f16b610747d44b5b8bea1ac45a8cda516473b341bb8c9a963f0d041994a8f849241140558d991b2e2a1e20e8d8c91c73ecc695436b84920dac67e841b1b2a238c683436b963e3eb2145cd1f19de0b645914249810a092404d86b3049302ac543807f00ba0dac042828b2026329c1244317862e33b2145c0ab150e0a2c0558bdd150f075c0e683d919690dae042836b01361acc1b5c0851a32021468981d700fe01745438d2b059602d432787430d9202ac0368a8f20260daa547cd2b1a3e3e6c2118f2a950f021468c80851a26075c0558d1f150e0dae69e8cee81570dac05543ab862a284a1b5c40f0826361c20585948517335c1d540ab86d60a2c055806d0bea17dc6c385a1151d2d3e2fa85a10c162d6a1b5c08501563462145c6b301563d640558d5101560a2c15e83aa8517021468c40ab810a01b42fa8da105160dac0558fb716a2332c2af8fc5169d0a2e0428da100da339414581d71f6e1ac2145cda10516404c7b0428b810a3684145806d00fe017466b8fab016a075c3588fb71a253eae66b80a90bea192c32787530e8618cc364868f04be121428f8f9b1f6e407c0338faa9f6f16845a84fab890a02a402e8ced203e01c403a800702ca093c18981609f3717d46898ccb1a56349c7c9c60b0abe2d4a78dc2df0b353686145859497bb021403f805d17ba412c1244d3d80fe0174042904b016a193c3a186c90c9a1d54338864b0ea618cc03680a90bea17dc3e581ab01f2005400280ff075e01bc81a8c3297bb02145ee83ab1ade0aec6694bdd810a33bc16c85968517021403685f517ba404c145836b19ca34f40eb8cb50d6233d421385a11aaa15a45aa4d3d810a2f74809828b06d63d82672c5f50bee34ac5468ce515210a2e5ee80c9015217dc215828b196a3c6c7c9428b819202a42fb836d0515340e693848f18650a2e042806d00fe0174145904b1b410a2e2158bdd2026021403f805d19ea341c1458cee97bb02140368d3d17ba3e6c0eb86b116a216846818d1296a317d45ad8b550b0a2d42681c05d1996340c2af85b69f37021469e8bdd07553c9668983cb1a552f7666b8bdd0155340e05480c90bee0dc41898fb719950a2e15e80b5051631de2438d02810b02a404282cf18ee102c7928f9b0b3641147d4cd8d1b053e6e792840b059e105420d8f9b19f23ea27cdc5f51b2e362c7f0851a9e4b102c2fa840f081a3c9428d8fe11aed3e0e6c384251af53df621584251b2d3dde250851e9e9715a46bb4c7798ee021405482cf1e953d961c19050950717d42fb8a91151213d45414f5983ae35421e5c5f50bee0f2a63bc08518ee075c7ac4c77810a404c63b8f619a9a0eaa7acc2671a5d368605a864d0eaa19c40d34cb583ae07646af4c77810a0b3c2cb4085815217dc7ab808497df3e6c05a4be1858202ba042c06d17c202142058bee810b02145f08d5700da31dc6af842317dd31de5f0806d03b231dc5f7ca9f1aa21ac466985f50bee2fba63bc08517c2355c669807f00ba10842128d551aa2335c35883830abe3f025f0c08500da2f842058c77153e32d46c6c5f5081602a428d8f91155235ea65ac5f5081602a428d841d1fce3e4263bccb5208a369420e8c76996b102c54f4c9f82f2080a5f0c1d700fe01745f08a9f19ae368405a4be19a7a335c5f04bef8abe2a2a5f0c1d7075701fc02e8249816a19343aa867100da069a042c3ab0492334c042806d015217d45f0851f0a362a7c24285210d6235442fa825f0abe) (ReplayFast.packedGroup 6 0x19947a48c2d20d2301a332c08300ba02d432787430d1e192c3a986a10c7e01b414682e90aee404479a8255078e001c10b8315011630ac1528bd88c5301746198c0d12d6332a1e2c5f50bee02a40da810701f23ccc3328aa8813b41b412f806d051a0274809842d1e661f2c1248bdd085a17d42fb80a9036a041c799904f1f22017431483c5151633fa1e2c5f501523ccc2df85c71eee413c02e8083016a192c3a9863300da0a3479985f50bee02a40da810708462ffc1e2889f0ad20ddc5fd4629885a17d42fb80a9036a041c07c8f331f2201b4146805d0c52020c05a864f0e86198c2c68a8f0ad2407c8328c22951f01746048a8f1a0d16362c68c4c8c53017467f8c411832363c0408169091e29c2124cd1b19de15a4695409da0da01b45ef8f33013a026c5a8831717fd027612f906d19ae2f7c2fa85f7015206d408380f9005216fc79987cb0b8e09247bb906d19ae097c5ef8f330f9617d42fb80a9036a00a407c810704923e4402e8c1d016a193c3a18663013a41b412f8cd717be3ccc60e85f50bee02a40da80f90f963e443148c16983b171c2df84a5010636446208d8f1f9e123c401462980ba3074793855f0c51305e68d90311866340c0418192849317dc064829f04912f7e0368c6f18a6157c5ef4b57987e2d5c60b4be799ba310460c8b57862a05a478f4b5180da02a42fa85bf0b8e3ddc04d47cb81ae03647c08be6813b30b4603809d20c918ae8258ca719dd0f163e5805d18121a2c617425f80da0a34054805d0bea17dc055825f18be1a8c35881b51fca00ac0838c1502d20f1404082c50ad235541f1840b0842109c3e58d5f03ba3dfa1e2c25f01420b3467a425f815602a42fe85f50bf60f1412f9013059e18ac625842d085e0f7c1f18ed11ff1097e1e2806d015217d42fb825f16a20f8c631802b03692d4612f80ab19ae0f14036828d015217d42fb8c1f1e6606d431580f9020e0b345548f4b1e6633fc61781db0cc92aa602e8c4d1a1633b40ed83151e862eea332c5f50bee02a40da810701f23ccc036828d00ba020c20c8569198e30246178169062a051c33287310ca202d406b80cf18f206e45f1425f8156335c1e2806d015201742fa85f704be147c2428aa907c600b4015837d1e3a31bc6298fd9083a0edc36687070d264054036805d1a463152554c3c50bea02a412f851f090a02ac66b85bf0b8e2aa479984a095533e44036805d18de314c632842d0abe0e0c80683b718a21b3410b87070d26094212fc0ab19ae0f1403680a900ba17d404d825f07c600ac1be8f1d18de31b47ec841d0c160ec442286c90e86193c05a80cf0f963b5c5ed425f8b7e02ac66b83c500da0a3405485c90b8e3e4412f8aa91e6618ac19d84a5059a2d440408c1d0ad23f3c6c78c410c162d5a60ec5f50bee02a40da80f91e6601b404d8c4d203e33b418a819301ae033c5fd4aa980da02a46338c6f18a631b421680f50c16157c16688430195097e0558f9100da026c66b83c5051a02a402e85f50b9216fc2fb80db15523ccc0da862b067603e408382cd16a2307404080b50c9e1d0c364866304be2eec2478f8e9553036c7c8806d18de314c632855f010918ae2fe85f50bee18aa216c06d20ad0f161e2842d0192030c055901318963ccc2fa85f701522aa263ec0810325312e036828d0152319c6378cf91fb510b603683c517fe032414680a90bea17dc2168f8318c606d4014829f19fa15a46bb8cf91af52ffe064806d051a02a42fa85f708462ffc2138c671b1606d42b48029053e3402216c5bf01560f14064806d0152171c2168cf91b32319c6708d970abe3ccc3058c43094a2d5e2478b38885b01b404d80ab19ae032414680a90bea17242df85f7085a3ccc0da833b005203e4083829f0492035c0678b5117f615a464881b917e12d466838bf316ad10b620580c900da0a342fb8c6f18a631947ed80831a920a7c5ed8215019e3da21e2c0c9018602a42fa85f7085a0f145a88c1e878b01b421683c5013602ac66b8c4a878b0324036828d1ae6109c7a583c49897036c20580c9015201742fa85f7183e3ccc0da802901f2041c14f8cfd19b630fc60b8081062a05a47cc4249881601b4146805d0492020405a864f0e86198c5dd856919ba31044b58c18977701746268c2312d633b2124c40b019201740358249198e30bc0418315016a3e745dd4c1f80da318a545cc4118321896040803502d23dfa216c0ab0c4a3ccc18b80c30bea17dc05481b50052032454543178bee03242fa80a9036a00a414f810701f23ccc036828d0b9216fc19d842d084e0c5c5eec1db189a31042c6c569185d0c5e82780db081601b4146805d0b1a2fcc04080b50c9e1d0c331831700ba157c6268c2312d70c544b5458d81b6102c064805d010a364466e82491882306410e80810b1910b679985c90b7e0cec2fb80c90bea02a40da8029053e413c08380f90056036c217840b00da01742e3809b085a12941f083e5183a2f747fe8081016a192c3a986d9087214845414bfb993606e45fd4c1d80da026c827805d1b4a341c6748c4b183e02042af821d0b1b0c540b4858d14c12f7682780db00da0a3402e8bdd17e6020405a864b0c9e1d4c3a186d90d9210e47dc84ed189a0a6c6764bf39a16157c6634bdda09e036c02e8b5701022f725abcd0b198e30bc305831514c1)) (q (ReplayFast.packedGroup 6 0x1fc6a4858b0bee0b3414f8215201a164407f90551b2e360c6608bf7070600f41f480d50116006476986428b2317ec2fe84050bea17dc7b98c4317b20fa4537453d80da09245e1443d805200942e485bf0b8e09fc199849b02c509260368ba7178e2e8c5c782c7007a0fa406a8f3a814317dc05081a720ae075c6aa8cd319ea1ac42b48d631aa1069e0d38c5f18e6026a0d3cc7319690286036825f0b7e069c2e480a1067617dc1248cdd188236447e7842d862a2862124c249034e17242df80a106760a0c1d5c06d0bee2e9c5cb8ff517a509260d385c90b7e028419d8cf5198e30bc18a85f719fa2fcc50c41a78b9216fc050833b034e317c6298c25062a16fc2fb85c718e6318c25283ab18d9069e05085c90b7e0cec63981a7049209fc69742498b8e16fc63984a50bee40447b9824919ba35dc6c783150757123c50842498b8e16fc25285f71ee6130c6748d83062a28442458d9c834f17242df833b00da17d42fb8ba7172e2edc76583aa814302841248283034d0c5e3059076834f01b42fb8ba717862f4c2b48d63177d028603382d3014203c406580a100da16fc2e3842b034e0c5c5cd41a78856028403685bf0b8e10b40d38317179d10b603685bf0b8e2f0c18bc49b0859069e20580a101e23e3426181a70eaa1b1c3808317031210b424284ff0a42084a216c18900ce17242df816104fe0cca18bc4c31ef210ac205858b00da17f42fa85f90bee2efc1c18a91062e14fc544431789ea0eba0d3c6710986069a050c58b05a6019c054806d062e2e6c6338c4f01da037c05080ca862f0c5c54f43c581da032a18bc58b015210ac05083c5062e326406f8f7c878b362c06f8c90862f17e42fe85450b7e171c261849b150509260368bab04fe33ca054c0a905860b0466940a9950e33d2050cf790856102c2c58f8d00da02d405080a904922e6c13f8c5a849310ac036824904bf0a0c5db4249862601b48088ecb04fe34e4057c4c31a8902a62058f79016a193c3a1868f05a602a47fd8c528153102c7bc80b50c9e1d0c347842b0b9216fc0548333015e334c66e905519d102a62058f79016a193c3a1868f0c9a1d54338842b00da02a413f824f174d02a6009821d035633742618ce8814319443988705081633fc62a8cfd1a02341c63c84c30a4e31dc27f409d8e621972036ca9500da02a402e85f50bee097c04e8c5f1a261a8c79981b50f9600a401580f9020e09246aa83e307c23544064840b0852108421383e501420a7c6a686b11abe02040ee862501690926036809d0d46317c2fa85f7015206d40838c1502d2097c3e58fe5051a020c1248cd3202633d431585690d620c5c82981dd1abe0d862158fbe862f10546a84249810601b404e86a318be17d42fb80a9036a041c60a816904be1f2c7f285910c6a1d54320824903ba073c6af8c8507b206e45f683e90111092612f809d1a2601b43518c5f0bea17dc05481b5020e30540b487cb0b2218cc3a9865f0c960aec04180f900ba02d40a4840b082e121428f8d5e813b097c03680a900ba17d404e824900d2404c315831706c2027c05881d10136109c28f851b1e820f7c5a8848506fa0f947998c5718c631bc6278537075e319c362853d0b2d0d862fa806d015201742df85f70b8e0d846c38d1918c633f406c8f33036a020401583e307c2102c210842707ca02d46bd8d83094a192c2d08b4f0c161d4c5a186d909da10f21b0c5f5015201742df85f70b8e0f141b081b50f9600ac07c810707c60f842058421084e0f94252842d0b2a189405a808100fa30bc6838be303721ff2312c05d0c96193c3a987430db2198c2cb8c430d66365a2cbc5a10875165602e8d0b189a1894611442d9a4e30cc7b68d2a86c301b4054805d0bea315c6128f8d18de036420e80b50c96193c32987530e861c1c36c86c90e660d847a0837d075e1214247851f18d90f1603680a900ba3ccc62b8f8d18de036420e80b50c96193c32987530e861c1c31986d90d921ccc1b08f4100560df41c48c61007240da1b0c06d18de107462b80d90842109c6338c6d06c22d3a18bc4291f7d09262fa809d00da02a402e8249013e02c404d84270a3e3d045a8848506fa0e247998c6118c600e42cb80708493097c6b785f500da02a42fb82491a32318c66d80d91e6606d40838b568493097c04e82490bea02a42e485bf0bee171c1e28f33036a0cec01583e3062e10842138c4319c236646cb84a5062a182c2478a44878b35bc124806d00ba31bc62b8c531fb2107406c8f230b6e003c12842498852165204ec06d051a41b41e29013085a3ccc5ee906d078a404c21685f50bee02a40da810704be1f2c799806d051a0924827809d00ba18a46c38c41183233fc01a81690102325c05a840b1ace41146c58d8f1d9a0ddc5e54629a0da0f14809842d0bea17dc05481b5020e097c3e58f3300da0a34124904f00ba020c31480b5082e10642068da516463662314c06d051a404c2c6805d0c961d4c31986290ad21a2c60446298c961d4c319805d0d16308a1e2c09d183e3ccc1e281db187d0f1612f906d013a335c60f85f50bee02a40da81070f963ccc5f3906d19ae097c04e8c1f1e6617242df833b078a18a44718417083210345ad8d988c533fa404185f50bee02a40da810701f21f2c799805d016a192c32787530e8618cc3318bbb0c52) (q (ReplayFast.packedGroup 6 0x1754187425d80d209721a7c5f7069d11f62e9847c89a317d426844d38bea134a26ac5f509a9133e2fa84ce82b7019c0ad416180ce05820b1c06702c5057e033815e82bb019c0ae44838ba6120a23fc5d308fd11ee2e9847a8903174c240430b8baa0c2a188c5d506210c262ea830886ab17dc1aa43518bee0d421a6c5f70699135e2fa84d681370f0c04d458b830e3e2a2a2c5d51db910b60348eb0879701b45e743c980da2f0a1d5c06d177d0d860368bae851b01b45d3427580da2e5a134c06d1735098e16f8fcc84bf019c0f1818b02b509260f1806703063d1a050c07f014107d630a8608834b019c0f1818902b502d62b882ae815714dc713407581b201d204dc08b2036022c2fb836901160b442e485bf0bee3f4413f809b011617dc168836d03e601b42fa8ecb1519026e04d808b0bee0b441b681f31eb63cb47c38083015640346a4827f00da2e6c5cf8ecb17462e3c07f803d01a2021c0d280af8c7e1d4c33740ab84fe01b45d5856901562f4a04dc08b1e5a01b413f8b968117092469c808b049234ba045c269011606dc0dc8083034217242df8f3304920cd4146809b016a40441e483c7015e404c3158c3700be076c0fa8263195630445f5804101a63cea0fac09b0492343a057c08b0b9216fc7998249066a026c13480b5037217f42fd81f504be02ba134c2491a5e092404d8d0f06ee320212fc42d0809092604d808b1e6601b412f8bc31aaa346c620826d04f235bc02f8cdd196e0c5410b824f0d261c1c323826903722fc403e80d3049109a6045809b04be16546aa425f850a01b45db83cb016b020c0db81b91e6601b42fa8baf172e1cbc5c78b93057a017c0ed803b010e19043aa864d075602d45e384171d9a2f3a0d3c0fb02ce051a04dc06d0136099c1348bb2815307b429e409b81163ccc03685f50b9216fc2fb833b034e07840da80290b1602a412f85f50bee07840da80290b1603c40dc81a1051a3ccc2fe85bf0bf6171c2c6859f03ea09d480b809b0a8a3b3424f83bb080e0d846c88c411b1e182c7eb45458bfa17ec20285448b1b09fc2c6458b8bee405204dc5f50bee06d407c802303423ccc2fe85fb05a6162c0658405081610ac04d80af19fe31046c58bf11b1e35dc040859083eb07d461b459f80da2eca2c6c06d0bfa17ec5d38bc3172e2eac18a8569015e2f4c2c58404834f01b40d3825e8a8b34e41b0c58d015e0c54663856919d9069e0458f330b9216fc19d8283034d07d618a8cce834f06841468f3300da17d42fb8ba717862e7c5cb8061058e020c0e8831501562f4c20c8569175640346a482cd053e2e8c5c7802901a200f479d8f1d078e07b4526860b179d022e036808b034e2e6c1368c5a834f022c036859f011609c42fc81a70116404c03681f506c215141308bb28a8b17d42fd85f70a89186603481e3064e056a1b0c06d06c23b2a0fac06d175e2f0c2fa8bd303ea3b3430c45f9811609a42fc462583c6032a2fcc06d04ce2eca0d3c1a7200e022a2cfcbb704da34ba0d3c08b034e09c41e54249807a021a0d3c08b00da17e4045806d0492069c0458269202601b45e98bab0ad21a5c3aa86c7177e10641c185f70fa22a94550857b0761069e04582cf034e10ac2cf41a7811601b40d385f984d22eda124c2691785069e04581a704d209220d3c08b0b1609a40d3408b811601b47ff408b81160dcc2fc8d0e8c3301b42fb8bab198a2f1a0fac06d03e917e60368285175d094603082508b2b416468d4545855e246a216c3bb080d0f6632880b4879701b45d78377173d0eae2068618862f1b6421c40a181fa068a045c5c90b7e171c04581cb0142317c6328c5301060184163869120ae31bc8068d49083231445ed803d062e3cec0689043189e13ac30581e306763094634849f062a1224522431780da2e6c1f583e918c20eec633424980da2f4c0facecb07962f3a0d3c5f90bfa151403685f50bee3b2c5e78bc71ab62e7a057c5f50bee286c50983c714190286050806d04bd02862df808b018e2a7c2e485f7014233746c88fcf03ea031c54f8d9103e20c5c6c740a18116031c54f85bf0bfa1724057833b034e079c1248283014109266a481c4834f022c0638a9f0506069a057c5bf0116031c54f85c903e2069c13f8333015e40420fac33b085a3102050c06d07562eaa045cff701420a2412481f5201a32bc01e8cd300c2022c7f686b11aaa01fc66b85f7059a0a7c10a8d510706157c2ca8c3b01fe075400c861b0eaa193436380b51f12035406883d91abd16562df806d176e02842fb82cd053e00a40128d490bfa17242ca42498bee0284166829f004a40346a4808b00fe075c1418f911ef201b45e182490a7a069a2cac27f0666056c0c281c68a7b03d421ec4230195069e03685f5174e2f4c5df8ecb1f262f3a045c5f701420b3414f8d4900da17f42e485bf0bf6171c2c58405034e10ac0458c6d18c6317c6328b9b18a6319c5ed843d07d20cec61284a5062a123c512408b8142069c21585fb0bfa35242c584050bee0b3414f828900da17d42df85c701162edc6aa8d5703ea357c6a8843d07d2130c61d84a5091e2ad20d3c2cd0b35022e03f81a70b16028416685f7053e352480682891ef231cc7d6853d087a022c66e8c411aee362c5f88d8f058e0c5407f8591891e03540c9408b98e616fc2e4833b1ef2) (ReplayFast.packedGroup 6 0xf9c6ff4cb5868a32d40f2836904f60c3c0db882d06a5331e5f5856c998b1694660c62d0e9932de3728728996b0bdc1b44caf975e0eba655ce0702e237b2653cb27098d326e07980e51c09326601983e90111325e2af83b49927130c1e64c9180aa04ea646c1d501fe068a397c0430e5d321616b80ca990300d463cc0db00dd1966237865900dd31de1a4836898e703ec07f8dee8cb3196408d4a8f951e01ba637c59f0c6931b60f280ca94e3017c5384c6980b200ba633c1e9021a058a632c56d18c70d5c144834c98c3039c04c4c5f85fa0d3262dc4e9012e072262bc54d0aad314e2288c5298ab13d47f7852d0cc61d8a629c4a71fde11cc372875e98a30d747824c4f82560c2a626c23f0611312e095834306153106273847c9833137c23d4c178bb23fca5ffc46509a121162bc860e9083117c78943ef87de2102416c2d706dd207e28483dc901f117c23d480381d211323f4c5550fb31a24394477b812e0ad2327c0e901310fbe1f78c170ef61fa441687a9101e211403f808309ca137c3ec881f095a306440186fb08ba193c62043ef982e1dec3f4808300fa120c23e839307462ffc3ec86fb0c9e0fba3d4c4db08be11f23bdc82d096612dc40f87a90ef520b6422882d18871d1c7844c41810601f423f883b87260fba416c82d0e4e2fb441d4c3f8c3a1c542aa85af08e130ee1cc83ee986f114430e847098670bdc1874c2f8bd60cd23d4cc17041a01ec0cf83430f5130b622e847c985717ac0ab8334982f21142ec87a9026e04ac3f4877b096e305a614c4a91e21309626e8c238362134260fceed0be13076273847a983313c42644bff80fe020c227845f17fd305e2f88117010602043a3861d0e4e11cc2d7856f1075305630b86da8e1b1c2c386861d0e9211cc2d685f0981b07fc2984c0987261552603c4b308e611c408b8393039210240fb842f0a612ffe265880e97f7083c10380ca97ef04dc1874bf3825a11f25f8c2f706992fbe112829897db020c0408bde97d71d243944be7a03a2f8e37c8be18e9217c25efc54f0add2f7609b847c97b7114c2654bd985ae0d2c7f54bd380c21b346a08f3f1f7a003c1284bcf81ca032a5e5c3df07c60e2476a4bc787622f0e2c98070887b079c079843c977f017c24786a31dc2053a5ddc0d900e12ede27181c8976700e41d88baf8b2601ba0d2c10d03492eae2b884068a8f02f405d859a8a83151c3018540913f021c44f8202974f0d040b14ba383b60c540a34b9f88ca136428384ce9737067c0ad4b9781aa00fc3e54b9380fe018416381d718512e3e0f1821296b71b3c1d74b5781020b0c7ae4b518c4e00621fec45d08f50aa615483fc969f085c6018f17049d2c8e17a8308956b10443384aa980ce07bc0654aa58a6e084a54fc03307da2a560378a91a0420222547c63d0c5610fa546c1f102b5189603386249517033c019806f151318d47ea8086950f033c019806e95070b147de4a6f86da0dbc17e8352944b0b440f9853c8fa307cc3e84a1388ba3c4a4b5c5290871246e1bf83ae91c704140b1426383de019c131489f9faa19ea3fec42b1e351f4616f8ed88f970fb4044475b8c6601c23abc52904051d5679e82568ea7052476f85fa8e9702ec05c836e8e8714a4812873f8c72186c101473d8a4a1224101900f02911cae06f872a8e67123c0a747318052091a397c46f02351cae29486711ea91c960f986d48e4702742fd47218626064a38ec033010d1c660388f170b211c5e01b80708e233cfc31d90248e1f17541a2470986fe0ec21fec3fd01311c1e0f78705820a056a37ec03b010d1bce37a84c48de318cc81246ed81d23f721c6c38d005d1ba678c806e8dbf0e341c585d08daf076433846d585be0dba368c33902b91b2679f863b00e11b160b29024867317ac19943318662171419c46c39f6a0ec235fc62100e101d602e80748d77018479a46b980c22fba2cbc0e10b2d021620a80848b6f018c2db46b5839e3e12359c0db08711ac62088f508d5f020c82846ab81063d92282c41f0a090b8616382e08d47105c7c446a18bee3b9a0d3c1cf034d1a5e0e790628c8b073c322469380fa35fa036c06d1d9501c602e807080e70174039406f80ba01ba0d1c07f0345093e030824e835701fc0d543b380c60eca1d8c0630761021e03e8086879f020c1e743af80c60eba1dbc063076d0ed603183b484a70184129425780c2095a12ac06104a9053e02f814e8293017c0a4414b80be052a0a6c05f0299051e02f8146879b020c1e6408980fa0222046c07d01190a46040829087a3020c1e8428f81020a3a0d4c07f035118660c586188d231d2c390468f8e961bb2345c74b0d5d1a263a587168d0f1d5c36a45f98e8617e2342c7430de119fe3a186868cb71d0c32d46718ea63cc22cac7530b2919be3a986d08ccb1aec35c46638e221c3a32fc7110df9197638886e88ca71cf439546518e7a1c8a327c73d0dad193639e87188b671d6c2d9464b8eb61c92323c75b0e39190635a87088c571ad436f46298d6a1b0a179c70705e5189e38386888c471cc4382461f8e621bca30dc7310cfd167e3aa859e8c2f1d5435f45fd8eaa1a122d9c73f0b650bce35582f28033189c00c45fb8c4600622fcc61f0031167e30d80188b2b185c00c459180c22f822c6c0ff00be3cba050c1cd01410c362ea830c861f)))) (q (q (ReplayFast.packedGroup 6 0x3acc23d847d071204940174fe787c610842044fe5818e0dba7f0cc1f0a593bee77d84ca8fb31f642ac4fdf8bb22f827eec7290d1235da7edc02b004204ea7ecc0970966301c2f94beb8a9e2fac2b74fd7885e0aa27e8c5e506ba183a102c20501953f3e105813a980f13a43a3874f0c3a198c6034fcd87260aa27bcc5510bb63de27e5c65d0e353f1e2ed8beb1ab53f167da8f539ea61d7a7e1c35d13153f063a385f2996f32dc239446788ce0f8a7ddc35703420d3a7dcc7271f6f1cdc2d14fb58bc215ec3064fb386ca0cd27d5c5790b0a2c2a370c5790b0a27ea238c45317b61b842384c2988a230a27cec8e303393bb62988eed0be53e361b78191066d1d663ac85f09f0b3ae47a54f758af23c82614c5dd18513d9632987610c1d3d6675d8eb49ea71d2478a4f4b8af633ba78ec7470bd93bce03d8196914f12b44534ed98966129c4e946bf81b61afa44fc0d1113d2e6e0f88b9a8e7b074c39e4b5783ae2d5a3a1c0db0e8536662f08f4a9b2b036c76c4cf980c233e264fc0d7193d2efe0ee8bbe8b2f104c2cb408581b602126bfc0f1171d33d601e80888b3f01842cf4cd383b2366264bc5d31afd322601b8cf498db107464b47cb81aa1f2a54fc2d118d91ac606a8a9e8d5f037c358441988321aba355c4150d5514160ef85048d47018c351472189ba3eaa349c4db1f390f2e2068ef2879307b47c243ab9a5e3d921b8c03b1eb10aa62748c88851b078c6ca427589ba334a134c0e90551069e02f81a68137033c349406d8bee0094060829f004602fc78e8f8d00ce019413a826901fe0eac01385f501860f8c1e48415013601a414682bb00da0f2c28f848503aa022c7a98f750e420dc27d2c12b1ae5308e7d28fb101310a761ef83dd005a0e3c611829c9f63007c0108faf853203241ee4fad8abe16da7d5c1b109a53ea60d884d10b9e0d4a7d2c0bb017a0a6401683dc9f4310ac16c80ca900b020c4028eaf10253e760d88f889f370bf4199449d893a359c1244f978e6e1692623cc47000600446574beb97d617c27cac5cf066d3e4e17b834e9f230dfc1d948e382c2238c0cf4bc788521a922dbcbc70b6d146e21581f30a35364610e8d909f1f137c23e42a186a60a843504f8b842e0b1c1274f8988be1342318c5d90c613bce1c083e7079908ae1158ef29f0f07ac1a582d71f2d3e1621384cd0a35389e010838908ce0bd47134f83844609727c0d02f035530561f6803f01aa103c1bf8c1512361b1c6a086170dba0e7425a8438982b0fb401f80d5095612bc1ce8c1508712bee25584af09622bea6c5c5db0a9a362c2f74f7d9efa1f8c25687e09efb12cc25487fa9ef33ccc2f74eb18abe3ac27bbc4e903913dce22984708c6318c43064f6d8982145a369c1cf01ba29c234ed0190d3a1b4a7b4c31317b13d9603384a3018602fc3d4851a9ec307747aec48f029119fe04386430cfe33d27adc1db1e5d167e040821d0b3d3d660688088867717ac19d4f5589ce30b27a0c11b0b7f196c33944a587d60222036c4eb018602fc0338065004e008c2e385bf0bea09d47a08f1d094a123c03687f88c8b0c54322473f8e7e01ba7a8c217049d3d2e2bd85629e9315ec1ae8cee9e8f17742f84f4381b20aec3388a710c6600140374f3b843a1aea79ac2c11f8d0d863ac8f14813701941b080c300d201940138f4101360f22773c5eb1dcd087e110821f0b653cce2d987449e6317547634f2f858e3eba796c5d90c1932262b88c889daf085c76b4cff83aa33fa5e3c017000e2f1a795c6170c693c962a685549cbb157c6e14e178c663d8c1d74bb386fe2eca6f5c0651bd6157c6f14db780d2019c0328dd71c7a05b472e4dab80d2019c0328dab1b6e05dc70b4dab80d201940b8816b1b553c8e0338de588ba12826e0c06700ca37a46e0848b1bc93c666ef816f1b753c5e12b8f3d029d3c461ae88429dfb13740d881c29dcf0bf419d4edd80d2019c17a833686330d6418c4ed98c721b2c69acd35075d3b5e15d86ba8b6f16dc1284ed3853e3b4617e834e9d97085c758c2c904a1389e60e813a9b4b0ec405982508d7f10e435f86dc9b430fdc6cec38907b5366626181aa9b2f075407f814e88cf119c1c885d09b2b060c0ae4d918582095a6c7c53f19ae3afa37dc6530df5363603380ca9b171d1c38a85549b0f153c2a88ac69b07176c2f64d7f88ba35ee2f585d09aef153c2aa4d73867e3c2a6b7c1e51909359e2f5849a9ac715e43f4c54f0fd215aa6afc2fb024e0c3a6adc5770aa215aa158c571012e0ac26abce751cfe15a474347398d121ce26aac23f0559354637584929a9b045c2394d499d72183a6a2c65d08e134f61e38eae9a7313a4202470d8e1a14b2697c4df185934ae2a785569a4f12d4691c45308e517a62f48efc9a3f114425584729a370f1c2b74d1988be1352689c4f1098d343e0198a949a1708b411785d09a0f174411783528da7020415c86e287a310541c183b70da60f42681c061042e1652680c4190706157c1db4cff81fe29c267ec083082e19c267cc2c703be3ef267ac217046933ce07382a3013133be2f0860e98db03c463643f589c20fd43044ced81e2079c0654ce9859a0a8411282968eb31d643a24ce58a9e3b12670c453098d33762ad8cdb9d8617ba66bc0670945334e2328c2297bb138c22e8bdc8ab3153c2ac4ccb87d2) (ReplayFast.packedGroup 6 0x204245bc4ad17cd20466168243047620445f3878b1219204625684b908fa1dc4759455998962fac09b830f0d4206c418584e7116e0cf409b830f0d4206c427390410476090c67085df0ab220444864559826e17c43a38715061e1a840d6823309ce41042ac83930902118482148b7985a22da670c7bf121922de25684b9116d2fae09b830f09ce41043c9890d848608ec3c68eb3074212023c7c39320691e3611d8243005d13e6259878920ee254425985d919c212cc3c490770f1e1e34486835d1d6a312c3a2874f0ea2218c75c86630cca07fc6288fd106f614c427c84f71e4d1e262ec81b1069e1a841ab830f022e17c43a387450c3a3ae423987891e1924d635081b70615245648a870b0dce2fac7d289350972217a670d0bf0466338249acfa50bb224d4807885e97d72fac25c8c4b10bd2fae49a84f112163d6462849158e161b9c49e81b10d420c3c095854506a60a242ec891520460cf4416491589ba06c413a84d321720f0c5f546e78e161b9c4828943122a25dc4a184b319c208cc761491592ee12cc4ab8453122a177c75a87470c3a11cc08b8d13861e08cc85f46e7920a1c2c4a184b30dce06c478246e783620d4c144834f09ba1c2c416902303ca309426981c3089e0f0c08b84730dce1974329874f17be3e9a385c9670e16240a593c4dd0362173c2e282fd060a426c61284d50a22144c83580c1017642bc84c83dd0042419404c909d03891c2e4ae894105ee2c9c7d2897d12ea21b425a81ff210e255427890a90a5a24bc38584e90c3a1bdc69390b31a25421e7d282f70baa17dc0d884dd1f260d4c3508ee51df20d5c2a2822f022e0c942e88465210d3c163508ce1867a1512593c2f7128233844be8955122613c41ae8c51164e1d740d0861d0d420c3c08b812b1a4e21b2593c4f11a262c9c7824ce185ee06c47c986a1105a0d5c1879023022e09d4843478989d6113c6124785a01610e2279cc4b118d13be25988f911fe1e243c288ef08a6153c2ef8eb50e8e1d3c3a8861d0e82198c3328f7308e60bbc1788399072e0e6c2fc85fb0dba027408c81ff06f614b429884f309de038421d82e51f792f8e5f18ce0996f0bdc3508353061e0a2408b8cb69fbb3f748504ec39d8617ca34ec2b90d393c9e07085a1057e3c9a799cf331d6942fe2f68ec39d8634aa85ec4b7095222e285dc5ed0e8e42ae38a861d1a5642ac23950b98972229a379c6f30e2535266a48734a16f0f6431184fea01b0bf48068f9a8c23178c22a84fb194e184285ac61d1a3d41060149040a167045c0d08ef8a1630bdc47d509989ba06c41ea9099207942be1099088a15b116c17887408e6301543984613a1423cdc30950ab822e08cc18750a9896a11c2853c7370eba16941b98612996f32dc85050a585ee23f2851c4f109ea22da77cc1c31fce03140f28ef89ecb3d94850c54f0ad9427e2bb89fea13b060c2504d078bee341c772422989ba06c411484d2a13713740d88c2509aa408c82a5099825202540e35097920a314c47b5095830e062c0e15093874640d2848c4270a2d11262208448a11f2f6c7f6c6fb0ad5346627381b11a3111c61e383991ee611c437381a10ca63fb41a9508d89da14b2845cfcb0ab542260e181c5009f013c09d508792fa314c4a54c0d886a30325f3c5dd17cd42162158516a10703cc10980c7089942061ab828917e141fe17b8c4aa0fb109c1ef507b88420f7a83cc1bb061d41de27885d909662f8437c875f1a263c340d083571f2541d64a286c6a08700bc82180c106de2fc2839d06520e3014c0e3506f8af23f42416c353105a0d3a835c36f1df141a621383dc8e470bc417787230231419e10c85f90d364062832c1c3038e039404c433b82ae0cea831c4531d81418621a85790b45344e2298d12998f331c2f7505f8bbe176c519505b95fa12e445a50598af23af282bc5db13fd4156213851ca0a740f41a6504d804a08c414a80caa08741348214a618bb2177c2ed8a60a0a315442bb856ca09f413c4f084ed13a9413e27a84f1139141360608298a097412c43e84b11395412e25c84ad10f141262738482a08f40f41a7504590da12bc4a55043a07a00bc820c1af1dc940f61818305005d3f9e0e181c701ca084a203cfe7080d40ee1c483dca07315e4796503788ba30727d3d0170be133be02f8fa698cb15442c28c6519dd40d62739014a0630684760502d998a3c52815c57b0b45408e06281f31df13ea67d480caa03f045c0fb81c2a03b182c2d3501b87120f8280bc5d90bbe299a80ac12d090540262fb9008a0270d747f7435183760d42808c4fb09e22ca2807c4f103fe3f82806c22b06993b961a98ee5069d3fa62738fe8a0130bf464b50079d8617b2800c2fd06c60d327ddcfbb1e190f5e2c283d71e6e33ba7ffc36f0699336e66d8d769a8b35dc38dcd450e353ff62fb8ec69ff7138c29f4c5f86ae317a7fbc399187d3fb61448bde9f9f3fb438d46478c8e1d127d8c54d0bb63b127d7c4651acd3ea604881c51f9e071a7c6c5db0bdd308e26e8fa8964b12a42598b2487af15442c2856a84533ebc7d88c2304560a740d88275038a032406383d7045213440e38ef9045a170c09d828d1f193ebe014802b1f5d3fd62aa8ec31e113fb632e8476988730fc6214b6388420f72598cb63094e2cc27f5c3991dd13f0e7e18a049fd3)) (q (ReplayFast.packedGroup 6 0x114c2ef8f32812b0a742de810309c617dc05781030f1202521eac1411c9102be2b980af0c1108a6114829d853a240400f829d07aa23fa1ebcc6321410f561ea8904853b007c14e83d709a6142c4b9895308e224b2285c50b12ee144c495450b8a16114c23890bb0bb224c2289c39918850f5e1eb84d28a131e3418441f58af23c8478483570e8e07d41a643d787ae25cc1eb897b0bb22f84394875f18ca25b21ebc10307ae2544284897687af040c2858453217635142eb8393088e17cc3a3861d0dee0f5c289450b87aa255a284cf0908a61d1c30e86f7187e11cc1c98117061e111c1eb86a089a724f449f894307ab15e47ba837320590c161c98d8a853b007c0d886a1069e0d4c18482d7060a0a7419e906a860b06c41a7835305ae040c181850b184a170c18285f30e8e18742894305927a134c4a1401f8dce007a057c10305fa173c27181b1184a135428585090a720f740e2906b004202ec04c409585fa0bdc18285bd0b9e040c27185f70362309426a850b07aa058c83580c1213240f41a290890062025429c85371c260fd47528e491cae3a6c3e580af191908a617b88f4803f25d4114801f1282040c3c4895508e224ba3c4c50704e9007e00f82288df70a247ee46538e2a3eda00fc01f12e90f5e22984e30342131c5ed84eb078615040dc8402803f250400f83d71205184e2a085490a1a18042ff84671c510f5e2a790410206138c2fb85d50f2625544be897908a615e465b81a1088e423c1e183250bd60cf4185830903760f5c3c643258342244c2f2835d1fa23d943ae82890dee0d34263832509d615021ebc6df080508be1a78ee506a60c84117904c864b08340db8cb5061508a61eb894104522554497847112e908a64ba81b106a60a744168289069e0d5c4a08325045213ac4be86530c250c961a786a10baa0c241928d07089e25f465b86538b0a1e2214ec10309c6031c285829d0e4115660d6902287af25d44be83d712aa25e42bc894b0bc615621ebc97d020606c41a7835306ae0a2416b83030a160d9439083c307ae2f7c32987610df6183c3c4c57917051bee2f185e51485156627d85590c1a06843ae81f506a515662f184fb08aa329c30643d3817a147a181c10303623b9477b802501960f4c28487208207040c18189588a2717543508d07061e113c6a643038206429408188fd060604dc7aa85128607144c18181030df6007e2fb81b108ca0fe400f8ee506a617ac2ea8d0a8a27040c47e85130606040c2ac86fb91fa253c49c907712d1156608186fb11f9144e2ac8303020604dc18786a10342144a3acc4ad15c51bee1818103129212b449c878912d1144e4a788b7129113be09b8f548607259c081c3032162040a181c6fb020613bc18283030b8a173c2738f2308fa11ec09a83a1005d13be08186fb0a2613bc3ac451385ee144c59346fb82060bdc17e87590df623ec47c88f7095a315247dc6fb0eb2040c277c2fd05ee23d427789048df7040c2e7909a899315ac37d84c88a273bfc27382fd060a0c0c2e78693036213542898ef920d604d406080bb005e084c1ea809903891d6608186e785ee240a279c4a91655040e279810311f515662e9845f0362156468385eb07f113ce2798243826e0c2c18786a1035a139c820847d08c2090a279c10309e6256a347c1b1069d13ce08184f311f5007e00f83f889e71a3c373854f0bb2040c2798759061e08cc76244f3922a1a3c08184f30612313c35081b115dd13ce48a85d50d1e040c4af816502560c3c35081b109e5257e4af8b4715df2bbc25b88c6968f17dc0d8846507f20d3c7728353064a342a4afd0bd15c212c44544915922a1a3c37385d90206344c3acc11702561d6248ac68f0dce134c2ec81030be21d1c3a287271d7231945a3490d89f613e23acc865182e24da269c5d9036213741a7835306ae0a24269470b89622352373c10312bd1a3e08189eb02061c2c09b830f09ce209c820890c8cef3d4c81c46119dfe270227cc7470e8a1bdc75c8fbb098d07d614487272141040e48a84f9020612b425c84b311ee23d477f8856820713e447f81f5122a13e408186111dfe215c0ff89050bb213c47f0461183ea245427c86e70bb213c447a82f306ae0d3c0d08be285e717643ac410383ea245427c8c2d0626153c260904f120a176447b8ce108aa18447f781a10eba1d7c77287410d1e0854081849305e619dc6464c2d83ea245427c8c55185933861ab834f034222da62ac4e711ee23bc27684551d6a22dc3a2874f03421bac3318ef50a5a3c0c42b4c2d83ea130448a84f90dce23d4277c4ef06ba23ba408cfef1fbe1d7a269c5f10e8e1d143938eb917be3c341e184eb09a507d627c81f5102230b422e85eb0ba6341c0d888f8985b20440fa84f911f2007e82081b108ca09d426e834f1dca1354289851106c6007c012802d1f520f725f3c4ad096624ca408c4f917ce20425f5cd510e8920465f584f911f2245427c81b109ba0d3c1ab88f711ea12b462a901f212d07d627c81f511f20fe60d8881104e907d627c8be709f223e42fb81b109ba426c1a78353105a16ec81181e509a608a40e283f903e92fae37384f917cf156447c491589f2240a408c5131059156622f909a89f3156438586e709f22452121c23b04860cf48214559989604dc18786a103422fac2ac84e72082) (q (ReplayFast.packedGroup 6 0x206e03480671d1a0c5472848179b161ffa3fdc55f0c611f36179831517d63d1a3e0c775102e13d427887f88f4b12cc7f047758f4a1dd43fd87cd0f82209c40e88250bb617bc3a28eb91e9220a23e6c5eb0f991f8e66085ee8eeb1dd440e47cd867a3b722e0c06900ce17342e083368eeb1dd43e088270bba209440d88270bde1d1c3938827105215ec3e647758fc605043ba8d271a26209c2ee806900ca0a1c171882700ca17bc3a6862d104a206c6c585a91a9b0e4c6a2c42f0781344e41385dd046617bc3a3871518ae206a3adc0371a061d6a5a0c2ed0b651f8e41380670fc63934258877500ce349c72247e39a8a349c6a28d13104e177403380650eea12c46df8d4d168238cc5a380d70f4a0cf418387c11c6e3adc0fc8217006e1d140388eb90dd604dc31987e31ede1bfc2288ff31d62124c7e8841b0a01353605f80b70425351641380671a8a1dd42588e489a8b209c24280671a723df47244d3980ce0194096819a9a2701a40338e3b1a26349e1a187a49a27019c03488270eea12c471e482198de01c23e6cebd06ae1f3417e834d051242844104c37986e1d1a683c4851efa1fc4253882699ff0b646858ed2867f0cfc1854cf5881e365237dc0970df51f2e26e87ca97e7139c5f94bff81a633d237ec0d10df9136626c8bfe901f136c407428d820a0a321c7c38f1c4d19fe067867e99c3017c7cc46c38abe1b0c7584caf82da365476f8697002a0014657404b80963c1a65bc2d319d9329e03d81570335318e7128ddf02d2392208ac5c30b8a045262ac0e30131311e0f081b49693015c09d4955a02225545a44bff8a0e2ffa621d04512b930b609687a8983f07cc1a74be38bea2f8a60bc35d120d2f8e4ad8be297e3108c28e4be388ca35ea5f0c1e902b92cf617b830a964307a4086815a84532c841148b3c97970e240174bab8bb2307a5a3cb411c4236bc0b68e1a968703ec0a44b41968236fc0b98e329683059c0b48dce967315a41484b27871e0f6a577c337066607bc0ae43d381720f4a560d05509a9287e0dc81bb033d25ee2478cfe92ef0bd46bd46d18da20cc24b9d06909a9184e22f861292db0cdc17dc1110ba10be617c82fb005d256e17f895a8c0301a406086008ddb014c376495f83e206724adc301005d25660308f4292af139c22f84d503761ea23a1c1790e85255627a8b20810b3a947508e831d2e3a746ef8ea91cae0b242af81d70109254e6af830f05f200ba40bc829102e13b440549518bd611a418085d09297139c759802f024a11f249fc5eb1e1d24f604b8d38862304ac18849359ace17ac496c5cf0665232e1068540918f3a5c74883771cc522fe85188c709f622e2435c8cb09da2312434c063188d1e1e1ae8a1e8417079c28e42058416081237dc4e91755184e26e84ce8c03019c05f836d066115ce2f78f150bba176c59c45598bde3c5482b44679ea63cb2221c93506110f5e00d802700ca0ea41e040918206100c048435189f619da057c3d71089024600f80af012224f44ba84b710d23e9447f4091815e007c081809106a212dc221890108022412221cfa510d621bc200c579205a0dcc75e435192861e1c47a85d90a9e0bf427184471e2a3b1466d8ebd0e8e08cc1c983570e4e0d441874091803e02bc0488902860724b425484b7117d08be25888b081230bf408184e30bee17547d2822f12fa25d43c98979128207d42bc85eb088e0c0c7d186130a82180404885590a1a119c065840106c60e4c37d8bf0860708bc081895508a625f44ba85790a9e0bf41078207060613ac28685730342131c37b90a68607040c22384e30a7e18042518303034206e484783c31c510c0e17e8f930d420c8c184422f85fa040c0d883031f263bdc350844306ca08bc184492b962e23ac2558b4086070bf40d88f9312560d8c18140af8206100c057491593aa3bfc44440af815e245447f8905120223bc1ae9058922b0bdc62580af003e245449e84b710d1245617b80af003e040c2718447122a15042a485590c0220b44a584b7127e21ba4a5c943127f17642a78ec519b608cc1c9830f03763b52498c931095212dc4304931926612c442f492d95ce12c445740af815e240a495c1032046081c2a044039082100a2b9c34f1dca15cc1a94787928615e449f432598ce065a057c0af05ee040c2238787122a15044a08559105a25d43c482f712aa25f44bc84530af20c9248ac10305ee144c185827b061d1e1e17b810309c624542a485410c02156441681b10a3e0324213878720f238a248ac2f70206138c1038513105a0c3c0d881b90f0e032428f853f0c022f2c202478786de090e5f78bf083eb25044a584ab10d9007e12181f50f0e007a47dc4a1151a126a3c3c10309c6173c23d847d026a0e843c3903c903f23fc1c98d768dcf17642ee8b428807138c1d184471e26120c23084030c02102420081bd103d07d612188ff0dce090c48281f51201207e76d85408807138c2a4853f037a3b6c20144d38512134a3e5c1b109a91b9e12189028a17040c22f81b11dca00b42854573804a3212289c207036e20b2285c4e30d26207c26a44d3878615ba238c20d0a910d4614e90a107860a241a88402853b153c2b54243815e007a114c3c7158102be17b8242812b29842f6401f853a0bdc47f8229053a0bf417b82ed003e02542a788f911de) (ReplayFast.packedGroup 6 0x1e341864ba7833e2e9c0cb4fa3886a14c27ccc451095211ca7c4c33d1e153df61c983fc9eeb0f1c7f684c49d8f15c476346a386ba3772145c6a30516334a6b1c23f062110268038d76880b102420283930786358a795cf2b0526414a795c02f0366411a6c4c3991aed35e64e283991365323e06d80d91a39052e07d814a84a7085c12946c39ec61bba020c041191e11bc3614ca380e61dce2c987fa8d8716d42ea85bb0d86274c4fa8a0713fa282c2a685550e263ae43b946c38baa12dc361887e991f174c2ea89b7138a271c4e189bf1e2a1d1475c85b50b761dce7da84eb09351b0e2ea88871b162202286c21704c70aec128411f84f62ec2020c11700f614340cf827b023e00d40208ba0823f01ec0b2850d022e065c0cf8ca304de09ec140811f0782174c0298d890752323c13185291af22f147be859300e5098e03d81650a1a045c0cb819f194609bc13d8281023e098c30385ff0a9217544f585d513c617546c589e484c70e4c1e0411f81d20ee41318043023d098e5dc8c8719aa34546b280d705763be41bb8d7104c6352a08fc46f0d862ef40398635128a047a361c46f01d20dfc36183e507e60e743b986bd00e63d8c3fd8bc08d873cac0398b9d174a2e845d682170d862f441318f5986ee2ed2795c6330c723d8c30f891b097a102c6bac521089935a67b186bc8ee718cc31a8f630c2e1dcc6b287fb1ad11dce2378773073a0e046ba4dcd8ee63cac0394d89991e0f941fb8d89175a2f145e08bbd1b9a14a42078ecf0ff5362601a80730c663d8c6c487fb1af214a420686be9b1335d46c48529081e1afa647c0530ba6322c5ce803500e618cc7b187fb1efa323c7a9c3f70751328e28681171ea5143603d8165022e16d42dd820d19461434250818b1a662ec401a80730c663d8c3fd8d371eea109c4018f5907813dd63038f749efb1fec1be8389075e103c6c44f598c663d8c3fd81171eb234dc30385d3071236741d484cd20e13d663038f5907ee3dd61e481c69eb33d8c3fd8d369b1f076c5a1450d8a1a328e2e985d5136e083465185d51db1328e2ea89ca97f7036c651450f87d21afa286c5b50b76126a103cf590c0e17fc2878bfb040e14346c7450f9eb2181c2ff85430a92143c75f4af595ea12e445648cf896612dc46748d1896612dc4684ca78682329a7acc5b50b76019c2504f538c0e072245dc4b711753d0e30385ff089608442a448bf80861dca435c8bf10d62352264c3c70991331e2a88577198d349e2bb8d271ab53cce61f8f1c996f10ac65b4c1f83da307a593c465164d373606c80dd01c237326dac1d5039a36d2796c05d01b20ae41ec4f238bd6055c2504d1389ce344a62ac04718a93c66028864e9e27176466d46f388a6153c1cc8555078e1bca787cd2f09be015c23d4f0d8af215b2782c68d1e0717f411a4ef1867a2c8a677c57b0bc23bc259bccef11d92c3659b88e509562c32496c5c312593be620e8fac9def033c0384ef583a2037c32a4ed389ca120a361c41d0d853b0e20e82170d870dfc3614eaf843a10743614e418fc616a26edcf1902f205b47244db99b7205e40b68e409b7336e40b78dda9d4f03fc0a44ea58cfa35043fd4e9b884e13346ce4e91858e19c2734c383082a0ec2728c11102c53916210903a82cf059c6fd4e379cfa0c5474a4e338c521922714c0eb171d1d5e06f87569c4f3f9c0f181c297c304345f04e21809204ea35dc011002e1aea70ec38920d1386e02f80610639384e082815e9b9f07bc0b04dc181b218de31b80709b5f103421d4811895a20426cac1371e150e462e584d109aa0e448344d7b884e0f6a6afc1370f5135466a888650966217a436c94112ba12d44364d51897212dc49b41f5926207d2380c4ff03563dc438047398b461ce42aa4d4d8af2336c14e8d2787ce168a689ceb308f5341e328876088d311a42504cef9e963f4c62b4cc19f7215aa629c0591795200e1f98802986f12a461b8f0897d706fc30446a981c20ba421d862b0d512d1e0ee848916852a5620d891a904f103c245891a90370b5406547fb882a0e0c1d747cd87d62a523e0c52503a6327a32cc0350cb11cce0ee87328ee70dfc237839c8eab136c7c444af9d060c5474b448d80ce38cc2478e66843f1dcc06180bf0a3a1dd40348067095e1ed42ec87c11e121d1475c87a109ea3fbc6e08eab1d1a394470e881b058e12343fd80fb03b605a40a3821f0ea91f063da8775095a1e82257c77300ce0194257819703ee214c405877500ca12b47a387470e9e1874331852d0f821ea445b87f4895f202c3ba80bf016e019c0328781095e084c5a347738f72045c06180bf0a3a1dd403480670046006c3b9813b02ca1e8427a8dc11a0e3a347288ea7032239a406b81cf1e5e13d41798c530fe11dce3d08beb0f82030c05f851d0ee6030c05f851d1b821dd405b8067025a1dfc2578e5102da084c73447738bc61dd425680691d1a019c7288eab091a1f346e0812d198205b406b81cf0ee612b42f182f3058e209a660c775095a178c7f04beb8eea030c05f851d08be136c2688beb0f4237043da84ad00ce39445f981b70ece05b47344beb8eea13d43d048b79dd23534298482980ce128c3de48278be21d3c33187450dd61d1c37b8455116e3abc295849300fe1034677482581f61164249424d849a159240ec2f30f71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x382c21184211c02382426b8e030abe130c7f78da701b2035c6fc8df11c0e121c58e8153088a35fa1ecc40b065e37f405383d91bf60c8c0c643d9881609fc6fa8061021a37bc03f80a707b21b8c7de86751e7e35042828e0b1c02157c807840b0761141607c8622865f04346f780f9065e141433a8aa30c4710ac21486231c11334e0d58415167313041f18e0295471674197462399a6380a282c32f089204346f781d704fe37d4030807f014e0f645d3832f0c7204346f781d700fe029c13f8df500c211241ec802300ea102c83880ca8893008c03a80cd018e032c2128e04865f04346f7827f1bea008c03a8e0b065e033406380cb1c0a108c2108e011c12380c26190431a02188c282432f9c1609fc6fa832f0abe3802197c10d1bde075c1ab827f1bea018408780a700520a846fb821d065e0a442b48e031e7600ac01180750816104c1ee84491c090cbe03f80a71f923d7481442a1869e0a7a13fd03900520972056c34b1bdd029e05380ad1c160afc84b40ad814e0adc07c8029154610ac2148e011c12380c12e8313015a37b424787331dc21fea056c029014e0adc12e8bd717aa0434088832f065637f467f8b38814f0adc6fa82c91c16166c6fa82c71bfa0adc03a836d0592382c2148e031c020e0c2158e0900460b046fb82bb1bf20b1c6fe80ad014e03e4015801d207a0d2c6f78cd30ce60a846f982170bf200dc13f4fb783a6409a7aec41d1c012ce61618df68dd3035c0bc806e83d70b1459c41e19e7e3642063c0db217101d670081eb1c0a103c0f08ded03d237bc03f81cb00ea37d403081e31be2037c0f78dfd058e3ef46a081f11c12031c0628e07090e31b4170c59d1c1507860f08e0682cf0a140b341e183d6381420780751bea122c3748df11fde07840f28da71bde37f406d82e08dd307ac70281cb02de1ba47cf867d0ead1ba60b780751bea3edc7ae90c084ff09fc6d3458d862a3e2a0f5d0b90b1a37f40f281ef03d607cc8628df11bda31cc70480d7077237fc70080390dd23d822c6d087216642c403a8df5062a0b1c864858d1be2035c3228b4f218d43263338f3f00ea37d418a81cb1e5e3e2c06c90c79be609dc6fc50c583ca07bc6f8816d1bd9430e685829ea1830c546fe508f9956369a03ad08f216201d484b50bb81b242e67f78da680eb42e46fe8075216737b40f190a786ee37c203ad0b92166382403a8f4f214e37c40f08c731ec2380285cc0751e9e38047aec1cb03de07ac0f98ded18e63d7470440758c66423c03a90968b1b078c0f08ded0b1a37ba859c1f303ce429c6f846238c461b2a858ce07195605e40f18df0a15f09bc6fa50a9891e0ed2847d08f1b4d429e8518df9214b0ddc6fe50a384ce37ea84ec0db1879426e0f78162a13310341c083cea12f09ac6fc508f84da37ea843cdf91e2f0a046fd425783b6017c18a8f171f7a064c65d801304ad3c5e006800f1e2d3b8e2d080e1056e0b6c16b8df51bee3b8c79a4d97856e0b3c1688df51bfa087418a82571e7a365a17dc10f05f541de15c9018a08f12142479046a0a7414c6d3502f80520b6c817825ca04f10448135071819a381464d80ef1be241ae6d38e0702f2409213cc2791be50f1603283c4a0b338248218e091ec61c440b280cd075e00440048dfb00de0c9c19186211bea33e46fe505781020b0c7de47118e22062c6fd47118e223fb67028ba7881e3802388c15702a2055438880ef174d1c460aa806702ca0c4c7f68da7033e0c9c6fa8e01014602cc205841d1c16032c16c8df7043a1c441274ccb9bf60c9c6fa4c698dbe31a25c9c1f102b9069610b82bb081e018c070842b085238247018083034a37c40e985270ce21b642078439077a332a0d2c083081e018c5c986cd1a823cfc7de824f03ba07641898ded034a37ba829cdf901c200dc03886331ec618dc705842b0852382470190430ff5413601b9040a08f058c6f650459fce157c3668f3f1d952e4e1c184150ff60ec45c98e0b0abe09c46fa4b93890a41146c68ded03c62e4a6c6c48b1c0d2e4e075818917c205846c68def06260b4c16f82d905ba0efc6fc8dfd1bee37d470280e1043a2e4a822c42b1c12410e2438e06a083036c038427f84fe37ea81cc3271bf540be1908dfa9e77020479d50239bee2f646f7501fa0163e1a808c55f083a350465d83b1201f005c758500b81c239161648ef887e30fc47224f879b4e09e613c8dfa9d5f40946d3420f9d5e37f40eb8def041e0f22757c4271e3534d60c68dfa8c6f37e415f80e11df237d431b82611bf518de6fc82bf0b4203846f980370c6d32d66fa8baf84de37ea0c6c18d1be2097c0c5810d1bde075c65a8dfc831b07340e981d11bde38246fe8b2118ce05940c684851b4e38045d78d410c4234d25d7cf871bee1a6c5d78df504c237cc10c9018975f319c7c38df71c022c840c68da7090a05945d787251c152ebe7578c6d00122eba803ceb11c013fbe1428dfa9fdb06346fd4fe78abe0dfc20e83b69fbf0a9c3764fbb9b2e40bc6464fb9896e12e45794c17982e24a2555ce631b9205c471747878f0e2aaa7accf59175921b66a8886c9eeb11547ba443b82da0532043c43b010d3ede0e7848b0299343e0678d0e9ea7014c2e983891ea536be1f38dae951f036c5474fad80822e4221dd00b08753ea600a83ae9f4f0d4c0f5834c861b) (ReplayFast.packedGroup 6 0x382c0d9842b0196059c7028c9b015203bc6f88df91b4e05b43694167813e099c704814f1c1606cc14f83b71c0204446f680a701f2064c6f881cf195e29c40b38da68327027c0a78e0b0366099c704829f076e064c6fa8e01022237b402f80a700463fbc65b8da71bf22a140f086cd0d9e3cfc31e868d027e40920f0ce010046053c70582671c123fbc6d381111bda029c02f83b7013e0a7c0d98a8500ea10ac06587fb041e380a0a7c09f04ce382470081931bea0a7c05384d6813f0edc0c98df51c0204446f680a70516027c14d8e0b0abe095c6fe82d105ae37e46fb8ee31e6a381434a86cf1a023f9c70185191bfd027e06483b7032637d41338e091c0204446f680f9013e031c85d8e051bf2289416982cd029e382c6fb86670abe078214dc3b7032637d40888ded014e03e416f82d91bfa37dc0ed831518f90a2e1db81931bea099c70481151bde04446f680a701f21334701808305160b3c70582df1bfa076c14d42cf851604546f782671c12133470184c1076e064c6fa8e01022237b4053855f04ae0f446fe856905ae37da145c0c9076e099c70481111bda03e404f80c7217638146fc8a2505a60b340a78e0b1bee198434c81151bde380426084cd0d56380a0c9c1111bda38046c68fef1b4e064c1678df9217604446f682db1bfa076c16a8df70102029c145419384ce38240888ded014e03e4014829f076e0cbc70581b304ba0c4c0c981db205e37f2197c32f04e2369c70090a30c6d0ede70081111b1a37b2197c2671c120a7c70081111bda008c03a8e05087a108c6f880cb039e03bc6d3816d1b1a38040538868853f008c03a80cd018e032c2118e0484cf099c197831300520a7c6fa82db04b90cbe14f8df504ce04446f681dd1c02123c08a8def014e03e46698193010209b66fb834b2005099e14f8df519a637f41338e0101f204446f6826d0e663e7c14f8df503ba123c08a8def0226017c05380290326415c6fb82d5036609747058c2f0c162032133c26d1c0203e40888ded0e6619a4367829f1bea077424780a704ce37e41d790bb0022064a136c29f1bea04446f681dd0626428c6fc8dfb217609b41308da71be600dc551429f853e37e4700832f1c16157c1f181111bda01d41e283b7177e0c4c18a83671bf90f8e70081111bda03e416682d11bee37f418a85050e650f1608a81af1bdd0ede700832f1c16157c0888ded03ba123c0538278865f0a7c6fc81111bda0774700848f022a37bc05380f900ea0b4c22481b303260c4c18a8dfd035e0d9a0d9c1151bde00ac0148081010637dc0d98e02853f42e485d81111bda0774700848f022a37bc053802b005209e42af8e0b065e02040418df71c060b640d9c429053e06cc1f1432f822237b405381dd1c02123c145c0f9195629c213ccbd30d760eda08ac11504f2382c5d78df5022237b40ea807f1c02029c07c802300ea0b4c224828b01960f1407880f51b4e37c4702816d081e25ec6708e0906262ce2145c2791c1604446f681d500fe380402f80a7081610a421586551c063824367828a822b09e470581111bda075403f8e0100be029c6fc90bb065e19543678115085210ac7018e0905170e0c24783ae822b01d413c8e0b1bf20454011828a865f37e408a82791c16008c03a840b0517151c0654115a17609e47058baf1bea04440d081151bda075470080a701f201d406482df05b237f46fb8315065e305c0d5841b09823824234851e84f32ebc6fa81111bda075470080a70abe107413c828b1bf242ec67f831516ae37f2145c2791c022ebc6fa855f022237b41668df71b1a365a13cce01175e37d42af81111bda03e4011807504f2033406380cb1c0a108c2108e090516380a13cce01083a2ebc6fa855f022237b40ea807f00be029c37186551e7e1b3c67f8d911bf209e47588da7002e001c1db81411efd36460888ded175e37d46fd8e01083a0754053807f00be1b8c79f855f04e63b2c6f94cff9c0210740888ded03aa029c03f8baf1bea157c35c4bbf9c0204446f680f9004601d406680c70196381421184211c122efc7014cd3a176425a60bce01022237b403f81d501f2029c6c6819296af0b4416b8df91bee42ec79d4b39862a1c946fe4a25822237b40118075144a03d46fe8ff9062a37d258ec34b1bed2a8e053842d1bee020461e46758cea01c2346cbbb0ceb001c12746239fde423a282cf3d1b210d568518df4865f19cc65d821d04ff0c5412741119c0204441978e0b05ba37d413f82d91bee0b4c16f8dfd0b2237ec189810d021e0d5413d82ad182d09fe088832f1c160b746fa8061021a37bc1698df9217609fc064807f014e03e4015868d19763dc46698fbc865f188c34681110a0a37e41678df5059a0cba311c10d1bde04442828df9059a37dc1678df5043a09fc06480a701f200ac7e48f71052206ac2b48b388a0b14146fa8fef1b4e01740868def02220b6c6fe82d51bee42ec07c8f5d16ad09e685d855f1dae09e2282cf5d217609fc030810d1bde01fc0538fbd20223802197cdf7043a401a13fc111017604346f780a70046027c0ec81d71c1237f43e88fef05b6382c6d38df51df23802088ce01065e382c01180750222032c13f8df5014e033426bcfef1df2369a197c111065e0f6678d8dfc82a70c8c6fd411187b209fc6fa810d1bde044406384491c0a)) (q (ReplayFast.packedGroup 6 0x15c449e409f8822077c338407581ba069200bc3f30c9e00845b1400f81be2ad2003ccb51bf6001c15d82811bf1001e00b8e01001e37b40038fef081e107420d8e051936382c0538e08802f005c0078ded014a059c052814d0c761a9c0078ded03aa37bc04f80c71bea01d407a8df9000e326c1368007019a094c2d085471c1502b610c9076814b027c0638df500ea003c6f68007019a3fbc6d3805d1efe001401b8ce11be60c4c0564075801e37b400380cd01763fbc6d38075010201fc0528003001a37dc6f7806f069618cc7a78f45028d031e0078fef1b4e32ac07b8df9013e003c6f6800701763fbc6d380750222031c0ea81dd039e37bc7048df1193605343198f6f1c02402c705872506260db42c88b1c829b001c0668fef1d5d031e06380068223003c6f68007019a3fbc6d3808100fe02946fb8def1ed23c7a07bc09f001e37b400380cd1fde369c0788df1039e3c7c18980f5010201fc81140f5801e37b400380f11be2073c063c0cd1fde369c02e903e813f003c6f68007019a3fbc6d38dfd03b6027c6fc80f11be205b4088809f212d02b611180070176097204fc3731bf9005e311800f800e3fbc6d3801701e237c400781791c0d003e00380bd017603dc6fa800f05920b82007c0f71bea031c7b7809f062616446fb8007002e05340a985eb01ea03c46f880cd1fde369c02e8b4f049e37cc00782730ce23e6c0e680ac81eb001c00b80f51fd9053607b8df5018e3dbc04f83130b2237dc003801719d237cc7c58f671bf90456293850281ef40e404fc01706aa38040638f63000e005c0788df101ea38140a98485019a3fbc6d3809f081e31b43fd8e0b1c062f1c6fb82c110d2074c0c6814c818f18cc003801701e237c40668fef20d5005e7008df9022a37d415d8153090a053c3198f631ede03dc0638251002e0eca07bc153090a053c3198f631bf204546fa82bb1fde001c7b7809f1c0a03dc20783af002e093c189825f1bf5053e7f78da7000e033404f8075029e1b140ad414f9fde369c6fc81151bea054c2428007019a02dc04f8bd717aa0c4c2f582111c12125c0d98071204a37cc01c814f044e31a46ff421185763fbc6d38007083608440e98df119364104346800916b61a52108c007019a3fbc6d3805d04f2031c1088e04822b027c03a81152072056a108ca850006410208ac1651bf2001c0668fef1b4e37ec1308e071be604546014153813e01d40b18ccb02a6380404f807502c605740b28007019a02f47f78da704ce031c07b8211204a18cc28e905884cf054c6fc82bb1fde369c700809f00ea058c0ae8711000e03342db4153813e01d40b1826702a637f2133c007013e01d40b1815d02ca0c4c0668fef1b4e099c6fa82c7169e09dc6f94267813e01d481c8162800f001c7004257807241020b3c1cf1be1053e04f807502ca056c18f8dfa818f157c0634007800e38148438baf1bea0aec7f78da721763be4063c1671c15001e8438baf1bea0aec7f78da7217601d480580c7081e382c12b8df705b2032c0338ded04ce001c041814e800f01743388fbd187a2a143198cbb000e40940a0824e84cf076c1458dfc84af2ebc6fa8fef1b4e421c8058e0b018e095c6fe82df04ce0a2c5548dec851707743fe8e0884cf2ebc6fa821d0102103c7f78da7210e0aec85d805d013e01d43388fbd150a18cc65d8485204a093c0b2814104cd095e5d78df5043a02042078fef1b4e421c15d90bb00ba027c03a82570ce23ef4542863319761214812824f02ca0c54133c15d1bd9095e2078fef1b4e421c5d78df5057642ec04f807503b637b412b824f0d2a3dbc3198bbb204a00240b2815d090a2d6a12bc1db1bda421c5d78df5057642ec1898d3484a70ae4174420f8c4e18ea0f0c253006e1b220d2c2bf1f79064e2078708818f38046fa80c71be60694705900b2171031e15d8063018e102c04f8075203e382c214842b1c063824041838303261b8c3388fbd1e7e18cc6a083af208e0c4c33a8f868327027c03a81dd1bda3fbc8218da70ff61b343678f3f0c7a409433a81650325069617181a520a505365cd8e08822b18cc7b5809f03c237f40a68ded064e186408a81d11be105363198f6b03c237f47a781db022a0c4c0a6848b1c01045606680bb022a2e9c64d90a683c302ec190825d085a085483b8df6836700dc066807083270c4c0ad41679bf642bc78b8df91bf6059c6f890bb00c20aec142827b1b4e37cc10b8e0702f2300c3198f6b06ee37f43fe90771c1237dc059814e82cf42ec2128167036637dc31981931f7e37d20d9cfef1b4e01c401c83b91bfd064e04f8f6f0b220c4c12f8ded062a0f620b3cfef1b4e03cc21282d90c4a37b47008e071956122c81285930ff6053e5e38e02822b01742168f831bee37cc04082c3006e3dfa059c1d319f9029e6f88da702da028c05880b3014e01a46fa81151bfa1c941898f1e822b028c058806902233cbc6fa40a780ea029c169853c814f37c46fc80a7214902a633e86210dd1029e6f88da7014e044405483c91c06105470040a980ea31cc0548dee822301d475f40a98162102c28e851b090a13047c08696814f0b7416f8df50c8a37f204fc02b1c0204546f7809f0816106c20a840f1c12380c70284cd07b6111c1e4409f822a37bc0888ded014e03e4011807504ce38241db809f029e) (ReplayFast.packedGroup 6 0xe244fb89b50f9627841d089c70de71bcc0d348258bba177c3de45c980ca019c0cd42d785ae172240dc5770ad715ac2d145bf97ce251c254893681370fa404d41a38b7e068a399d04f0e66275a406c5ff0c0e14fa401c34d036902ce29380b28fc710741da43758bba0dd20d2c4df0905054e0d281528f5f11bc16e41b38ae206ca3d6c1cf0ead1eae20985a1087d1e362a481e70a7d0b062ed8cc68523087416082908ef736d46e281cf1b65001e0388667006a001a117c4a9045d1cf621483dc8daf01fc36b473980fe3d7a18bc48909e102ce20680df01660c5a399c9ed09f6272a2b5c3e70ad51c4675a8ebb1fa1013602683a88e13119424f46e393aa12a44e346d38da61b8c44a84a9111d1b8e25584b714851b4e4468a2f096228e225acb1b096a2da228dcee109e1141628d850484f3171413c46cd8b9e1184231878d17ed1b261cc8fcf04bd101e04b8571080d0b3e1bf82ce882f01fc2618417216d1b1611c8241005d1b0e22e8c18858f0b1c1618e748b9317142de85c90b9e430a35dc10f21350dd62ef85d914890bce17983751fc104be4aa8b5c82430484097802e8a7b073429e46b7807202a213fc2c704fd1aae20d90a88877073c21d46a781023cb2352c1e715491a361f390988ceb103c48d46698686358a333c0331ded19660c48e288cab1084401465382d62d1a322c487152918ee034881a8c6f1174787463183d23ca21c7c5eb071d012e032804a86030c044b6462588263c9a221c2f7088518462ea8976831b13340c645b780aa3c1a29ec0d1040513c60ea8ea68867133476d431982de1cf213ac5c31f2906be1cc84b31e65069e50181af13ce28142198319140606bc4f381a7095a12cc25c89cf0b6e27020d3ca05034e06bc4f3852d1756280a0d3ca03035e279c0ff88830c2228140d382750a7a0bca13aca051406069c21981af13ce13c413a41a7940a189450181af13ce273c27a81a68c4b280c0d789e703fe220c77f89cf0c22281427a837505e518460d789e703fe220c50184ad096618444e7462386f23bb230ccfcd187d183e2288c068c070b942bf85a48b6f3bfc44145a985c610bc2d445a78206164e2b88ffc8a57139c780425d82820972248cf4d1e8d0c6627a84f104ea273a0d3c9c1139e11442ee81af13ce12cc3d587af0be21e943a387450e9e07fc10081fb0c3a1ab437586631f323ba42498491104a14ac021837f0232103c32b8f631e9e16543388193034e092c1778318886713ac50285d9035e10cc2428515140a280450181af13ce12b47a3874f0cc614ac0d789e7095a3d1c3a286eb0c62160c2bd858110221eac3d78435135e21044e08451186e1e942488ef50d9e064a2c8c3a708fd14f67e1834106ae30ac17e899a886727c4500843313f1135e2b8877a886706bc4f38a051f6a15ec2a68cef09ae1d743af84330e2a1a4462b85550aca011448d8217071b3c0c36341af940606bc502433b998a17ba0d7ca01035e13ac19d8466835f06bc1b98a05140628044fc857b1d7906be0d78a05140617641c6837b0d6e1d242f7438d83ee280c0d78a01140a17642a0842f0b220cee2bd89f8835f0dd429e8a0513360d5c7e182fd069e06841a68a010b2626bc50186030f5a06c40d789db06763c243a3874d01ee187437b862d139e0e344e084531ee62f6c27c83e720390cee29e8a0513360d5c7e182fd069e06c44ed81ad035e0d3450186030f5a169c44188cb041a16dc4e084a9139e112c222881b067516de77f812d0906273c0e484fb0dda0a8c72f45a793360d5c7e182fd069a280c30187ad096e12c44e0838d139d09d64ed82751335164e22388ff055227c41c983a31382280c50285d90b26232c4414593896e3cca2c8c60f1dde169a29ec53d140a27e45018a010bc217bc3a6862d205515a62bd85e1089114f62178ffa87ab12c41ea451f87323fac7e585548a37146c5c18585170d146e2bc857b16fd14165c28b8b0aee2e22281c217007a3c12272caed096e231226bc54d1f6a341c6cc44698af2194c6bb44499a92168a205c57b029d0f8e272847a871b174c2fb85eb08ba4024787847b1a160e321ecc57b1e96341c2b243d183623b921e2ce5b1c7605b46ea43b79f0a1c4a1d9c3b30966148443688f520fe245a1d9c9030a4221b483f892686db176c3f185a286ab00fc1ce8e3301110cbe1e18612864f12b47a34321881e32ba18fc1cf04050c460ba872e861b0c1c64842e98af24282170c4bd0dde1a147b1867d075e02c4051820285bb106c2928487075e1b0c25e40a981521f0216cc0fd0cb10b5620b8c92859f41042078e16853f2f0c3fd429b8686137c098847d0b9e1184231830c85171a9478d834c84f3173c250427392aa2da2136c3430621093e21a85a2826704cc127426782aa0bf47d9426185f20c3a12fc3990aa909762f9817b0cda1d3a129c5d90bb62d4a128c23f1de1093e1228c32834b2bec0d284b709722b82111c4211e7108464678af4834b2bec0d28b288367111c76a41a595f612d4575415382a6234c45984a7118506360f6909082cf318c0b38e1902ee36ea0b3c17102d636b20a9c153217a22a20a9c4b3114d053e2a68738829b376c55540c785fa031a0a3c5f71fc60db2088c3a31da503de22a890c81eb0e4c1e186fa818f30943e58c1f20a9029e0f9851c814b))) (q (q (ReplayFast.packedGroup 6 0x3061b083571e221f0c77387ce817f02fc0428838817f1774042806507820e4c66d882a810b02143c9808500360a04011877f00ce019405f83791b7102fe042884d003609ec14088330186030405f81670b32008c3bf806700ca06cc08b816b02ee36ac72e8dbc836701a403381b303f6080470f8e391c7e06f401b867f1c1907ee03380650402370a0d9c0230efe01a40328171040236c46f38dd31bb206f42b08217055a36a41448503108e09fc7b2885282cf008c426877f02ce06cc0fd82018af6214a0fdc06900ce39cc7298e8f02d200dc33f8e2b037a38520b3c0c30182167205fc0230efe030c06080bf1b6e399c2af859d1cd502fe011877f018603040348067017e38b4718855f0b3a38d205fc0c3018201a403281711b96371c2af859d1ba1021605f88310186030441a859d1f8a15ec04284eb19ae1ffa05fc01b1f1a1d1475c81fb0f6202fc19e87c51fa2213a05fc01b1f1a07ec100874f0cc6008c05f80b700ca0c140b383c104f610bc3ef84470eea084c25c81ff0a5e36dc72c8e671cca1234822416780360cf47c687470e2a15341f2825f02cd087e09b904882cf030c05b806507821f1422687ed0d86201c258814102cd0806011877c83f73e343a6862d0e8e1c542a680650aaa0e4c1e0842f06da40ac2bb8848836701a40328deb1bad059e0348067074a38f2011c01b0682008a042c06708ce0e7c24384891c9d00962ed802480db15dc0d340258aee0cea011c02300da177c01285ef0e8a3ae43d887a71e921ee2036c01b06861ed2012c3430035008e011806500ce083401240238046019c0328025832e04ac3ca40238eea006c0fb819100461ef441483ab09d61eec3e387a50bb61f0a011c01b032207dc3ba87c700ca0c9c25687470e9e1874331908d0f7e1ea445b87ba8037006c01180250ede01b4185876680db006c012877f07261ddc6c58778804b34e401185c902561e6a011c0230f6a006c3bf812b167a1f52011c01b00d2019c0118767004a0d5c198876906ba1e02012c06d004a1dc2036ccd709d60d843c04025836630a2011c02500461dd2012c01b004a059c0fb808500ce01a419883570b8209d403687670c221dc4408878082cf12cc29080bf016e059c1098e6282cf009429082011f4a087a012c02502ce07ec10087a102562cf43e442018966019c25185c909d6045c38641fb82ce00942598521003602fc05b806900ce01943b282130ed238bc7308e5b1b92177c75a83150f4a1d4420d81dd0cca25641bd4167804a12cc00d81f7040207ec04287670ed23ad43a387450c3a3ae435681670367045c59e876a82cf006c3b480c1017e019423985b10f020dbc6288fd109ee0d747758ddd059221a474a408580ce01940ce40258966006c06080bf00ce01947a384510e8e18742398117004a07dc0ca87670ed22cf47248367099100962598f470e8e187477483930e9e198c0328d450a61008e0338065041a067200dc06700ca008c00d8165004a0214235813b02cd021601287b5004a019c032879b029a030405f806900ce0214189836f036612bc72441b3818202fc042831306de019c0328167036e01a425881b31bca171441686e502e2377418a8dd48367019c032880b0d460d740b88e42810b00943ca80bf016e059403380650426059c0db802500d20cc413a85c10c020d5c60c9009072602142588817100102160338e9d1c92395c7dd848f103900960338065004a0532013c2f70d1d00963178165017e02dc033806504261bcc08b81b7004a1fc4013880904f2136466b8309102a1a94119845307820e4c23a908b1065009e31780250fe21bcc08b806900ce009c0a087c706620d5c41f8853010a197468f40858ec63d2c4264027895607dc0bd90b50cd500960138025062602fc37981b701820dbc7c986e502821f22013c0250bbe0c4c05f80b702ca1bcc0db82130c5e175403680c3018201a40328cd709d61a9429c836f078217bc1eb874507ea3ae42cd8c51010a12dc3fa4025817e02dc0b286f3036e084c31785d500da030c060806900ca00940138cd70d4a14e41e083d71d8e0fd414c84430b3629bc3008085096e1eea013c0bf016e059437981b7037a045c10984e30c5e01a4033859304ea3b7459185d7004e12dc25887e0804f009c2f887470c3a1b4c7f984771f321fe41c9878b09aa13440d990688da708cc3f38fb10fc9164e41287bd0f761b4c2c985f08de7019c03281668dcb019c721835d0fad18be0338065026e059a2c9c62f1f310c2e09b847f0b9e0c2a264c4c900d238dc18a851189163a0a264c0670992390c2458e96899301a40338e371c9511962bb85a2874b157c726439f80ce3ab42478e52838b268448284eb073e13244f0851108ca1f2c1ee83c309ba06c41c987b9074a15c404b81a7207a3cac0e289f706a62a7c14482b517be08cc3ec44c9890a24144d08393098213241d189c708a6220c37c86e51ee611d408b80410de6164a441c09709d2130427584c5098e0f0c0d08d6b01491bce04b84e91eee071c766853907920292264c9f7136a13ac1cf89a1120a1ee437985af08a6271c1d3894b207a0a4c1a989ff0342069c264857714111bce275839f134224141c987b90de6271c1d3894b207a0a4c1a989ff0342153426386f90d121552379c6f313690e7e4d0838b073e) (ReplayFast.packedGroup 6 0xd141ea810102c2373c0f18283118d05fe00c8877138626fc05fc1411d6a1d3c336874d0c5a19442ef8551049a161c1608577004a11942b282e700c2092c34e901903f21a6c05f817f0c4200d482041fd8e8a1eec3a3410187aa058470981e30d89017e00f87b8803307f400c8a5714ba069c182821e803300642d4849108fd00661a281fd06ea17b43a3859308061da4724898700be1c9c38a8d2b0a9e35dc5f6804507263064407844f08c20f843a08ea1043604041c080190c4e08d22c9c1fd130e1c840fe83750bda1d1c39387151a56153c6bb82330726134c4c483750bda1d1c38a8d770a9e07f41ba85ed0e9a18b43a3872712fe206c4c641fd83fa1e542c9872108ff040c23f459383fa139c1ba859309220d1434985ed0e8a3ae41ea887d20262222349c879139626540ff8fe109d61a4c399479583fa1e543e3c10312451e5624881a683fb16a41a2840306ea17b43a38715034e07f43ca87c7072635dc43f47c79832203c23083e11d4221d41e3887a83fb07f41c98d77139907f660c880f08c20f8475089a5078e27220bec141017e05f40fc81fd1879161e2a88587075a158a126c5510b1209323e1c5ed0e9e19b43a286eb028202fc24a817d03fa0dfc3e142b185820ac401247bf986629ca3d5c0cf0f7d0c9e25983268df703843d5411588220452352c0df0df50c8606b8320868f03cc35242d7868e0b5a35dc3290d751f160318a848f870174410438f80560e3a3dfc03f0f991c060ec8700853f00e414f42d982ee0b62007c1d3001d04560e981148d471a8c58646fb881e25aa2c9ce130b25134e15984d30df5160600f89228aab27dc4c3871113e511fe2c081370aaa241c23f85df0726102448f47bd922e12dc42d47bb8a9e1eea17dca9314fa22741938c3f03fe0bec53947b98f7210241c990bf046602dc2a785ed0e8a1d1c48b89190f7711445a090aa8f7317742ef8a108f6b1ed453f830b14e91ed63da830b141a1c4453b47b595021c4450747b19f4e3ffa3d3c6df0f4b015c1d447a195020d7450742f9816e0be45fb435f86be09b23cdc54902a5049e1d383a1024e0dbc7c7425d91b62c0c5978eb70e8e259454c861d047e097468f47958ed20f523c9c71116e11e2e3888b328f03424c61689ab1a7a27623bfc6690ef11df60dd82ac8ef3040c48f477791b241bc46f47118af21c423bac07b09c60834779819f18ce42523b8cb7316da2dec3b7c5850e211dae1538c608ed3057c70984631f1d08be1178ae9096e23023b3c985096626023b2c4b30952272a366c9d10962221227bca31095228fa248c4e7026e01941d383a1047e124202ac3a700aa120a255c4ab074213da279c6cd096613ca1b2cb2506c91d8e09b8555188119fe7dc867e85f30e9c1d082f88eb323c400f88fc8e43040c478471b85ee15145f7834c8e1b040c492470b86ba2112384c42f11951be61ae8f648de704145c94205840a0722372c8d115f212e4458433f85ea04c419f412186de0482369c0bb01921132090c1211f1d1b3657e84ad15d91b166ef8e2502e6398a35cc4b11131175e2eb88bb15c51a8e3518ae5096222b2351c4b7095222f22a9c55312a11a3e25689cc8cff233425988aa8cd7014c0e444cf899e181c2e843658eb22bca09cc36306ca032a093c139024d0cd617e8335069d197632e8877096226da32ec4a9096e21e2272c4e50c5f12a425888b4865f13ac19746118c222cac25c88c48c2312b4385460183e6032a2f8c5071f5d049e093802e8baf12c425488aa86030c0457745c98e8a3ae43a3872705d2420442245c18e8a3ae43a3872718a213ac611872105120f0c5ef81a68b6f141c38445a9826e15547c7419982560d0c0cc448189c608340e1863103310d9e2568366848b0dbc23e4065890201942318461048a08f401741e183c605820e3c1e1038d167609b8b3c8b3716a4154402385ee008a2c9cb211c4d160609b8f888037006c7d04561803616da2aac01b0d9914be00d86c48243006c090429b80360a6a130c01b04c1142600d8c5289ef006c689420580360812264c01b179512be00d8be28957006c4a542f980360be2248c01b12a5123600d895a88ef006c81e447580363fa2221c01b1add10f600d8cec87eb006c64243d780362a7a1d5c01b179d0e9600d843c873f006c3e840cb8036032a1c8c01b1d7d00be00d802e86df006c759433597c20cd21b6c2f7068631321b3c4ed09210d7e1198d2a85630a2417182b0866304ac62d4327873206bc2d585ad0e361552185cff71e390bee1c98fd70a610b3e119826c856715c404b82b284f30f1c3f442758b9e1f2a12ec1171865085610a8c6e8403136c1c841fb803614220f0cc47039106ce082815c82cf0bec0ae40c380720b3a060c37f073902fe258825c80cb019418740b7826e2fdc2e7847e810b0c3c2e78f8e80d33dbc3198bba80cf103c1d740658b9e1202011c23f17ed006e00d8085107a008c05b827b0ef20fbc41f80bf085e030440085dd1d6e12c4720874d0e8a0b94173862d1d72168c03280c30d4a36dc42183610b0231441af86b880cb019c03280691bc6123c6df406980d2019c0b38e8b1c9a39c40a081e082cf01a40338ef9091e38f2061c06900ca37a47468ef91d55030666b84eb108601a403380c0817f021405f806900ce200466b84eb1086)) (q (ReplayFast.packedGroup 6 0x602080c5ed0e8e1c9c4808101138506062278c18827f177c2f687470e4e270c4f98101861607f44d840a585521324052402993760c2c4d44027820226da00cc027003200a452e85db14c617cc3a6862d0e8e1c5452b8c571e4a08cc1c9821f146a0c2c5158911012b166c26b4029804e262c00cc0270032241c00f890e8033006409f8029004e08fc04a87470e4e29845ee8181142e07f43da41818e8e18745ee87891866045c0bf8d23149629242e48a4c82ff28dc51885c9147500a6013817b0052009c09f801902fe285c5078a151432287419382b1141905fe11f82f704360fe461981170be61d1c3a6861d0e4e18b40bf8d2308e6291c5248a270b5a06ba0bfca3720be28cc5188a231a4e1022014c029027d05ee0818906827f009c47780270be61d1c09f87270e2a261c2a78d771a560e4c11984d31302097c4bf413f8032009c4c384e70be61d1c38a8f7d1aed009e013813f0bbe17b43a28eb90b02092a09fc17b047e05fc00c80270bbe17b43a28eb90e8e187409f809d04960c2c0c084d705c60974720842f0c3109765508c330f12045c6918b5484972dcc5b58f4916ed060656a8acd1e922b6204ecb11013a2c2209fc23f0bbe17b43a786630e8e121409f81810437175430a85a6827f177c2f6874f0cc6086c09f88d916e62d846068ac8827f177c2f687510cca1d3c331866d0e9a18b4328830b114a1f6c56a8acd0fba2b14301854d027e045c3df421b915e2c445578c0d15ed05fe013817f02f5060617d8a9682ff087c0118393152e362c54d417b804e069a0a0d06d1d51009e013814112c21dbc4b44141804e007c490876f1251009e00c8eb50e9a18b401387710e222dc42bb8fc705620f0c0a0824f078e2d945cf8b4c804b3904012843516bd0506565876f158d009e00c80270bbe102485f830b0a9e3ad43a38727090a07f40a08ad30e222b3a0a0ceb50e9a18b432885df0ede2b740228577058211942b18219071a19d202fc24d136215dc16084650ac6086480c81410ce9009e02f80271272017c013801f122d009e013805f1d6a1d1475c87470e4e05fc57f8a7905ee3194583413f83fe05ec0c085310a5a04fc06d84110f8a159c2b183150c4a0dea0bfceb50bbe10243a3872703fa153c3a28eb90e9a18b43da82f702fa2c2c3888b0e82fb3194559881b16310506367869e80bf009c014c4ef0031009e01389c30e22271a013c0190bbe17b43a3871509ce0ff41c98d770aa9006602f8029004e290400c8a3511263adc3a38a5d06ea295c7fb8a2b043608fc26b82e314c60cec2bd8a66813b3d2458a4029804e00a42c089628053009c1ba85ed0e8a3ae40148b3516763d2459f4029804e0dd42f687451d7200a447088e71e9223a2014c019004e017c1ba85ed013a1d1c0a0823f02fa0acc26b8029050239220bec61d1f32045c6198a971fee29ca04ec3750bda1d3c336874d0c5a19443a38715047e2c043f588af15ce2c242a68a7d1866045c58886031e4a315c022817d075a15f42b1405f804e069a014c15f02c2319c6e7810f005203141504027813a009c02f817f0437241c048890e82ff0dd42f6874712123fdc487405f80be02741ba85ed0e8e1c9c013823f02fe0acc0fe828914b2414452a417f86ea05fc2f6874504361d1a0bfc3750bda1d34328874702fe28fa10dc61d1f321eec08b8c33142d02760138019146615441ba85ed0e9a18b43a38727146e242c1588a311446206c204405f804e260c02f85dd004e02743ac85f30e8e1c9c4c381fda17e153c20481f9846602d61c984d2813b17cc3a389871fee25fa02fc02700322602013c0191d6a1d1c38a87270e9a18b4013809d016a07e402f8b2f165a0ac44a4405f9d6a1d1c39385df217e153c20482330726134c02f41f99d6a1d3432887470bbe05fc3c58b2e82ff1c9c85f854f08123fdc1cd8abf15760b042bb8d5b0432158c1c687fa816b2ba4572855105820094499828905c608fc05a8aad103635dc571409d804e3ad43a385df013a2734080c727217e153c2048ff704660e4c4d284d3003e265204ec027003226da013ceb50e9a18b43a387270e2a00640808027013a114475a87470e4e177c0bf83ef11ae42fc2a784091fee0e5c1cd87410726228c44d82f105de02fc048417f9ef20bb417882ef02fe236c44c82c1004a219c14482e3047e355483c835282ff154475a87470e4e177c85f840917da3fdc1cb839b072602fc00f885a817f08cc26982350eda2d4204ec8ad11621544160802510be0a24171823f016a228440d8d771155009e0138101017e027475a87470bbe1e4c0bf40bf804e02fc080417f8e4e2a745b690bf0a9e10247fb801f04660e4c2698ace817f006405f825d013b177c0fe8eb4804f040400c80271d6a1d1c2ef809d07de29ec57f82f7217e153c20482330e82011418782f105de045c3e1409d8bbe050475a87450dd6124c24a841b0e9e19b43a68651049a02fc7bc87ef16060bb485f840904660114187811702f9009e75a87450d5a16c42f4835708aa027453d802715e1027605f8b030bbe050475a87450d5a16c418e824b0e9a19442c385e906b2386c22b84590e9e19b43a38727217e10245f6804502fa17ec04e811c820305fc08088851d6a1d34316888108ca10bc75a87470e4e356c1e1885710fe02947fb88748203) (q (ReplayFast.packedGroup 6 0x640128eff034900960128017003219a40bd4025804a005c3b3805e804b0094080405f8202005c2f987470e4e1c544c387210a9e017c6bb4101802e05ec00c86690201016609f8a3100b2292209fcd2b061608cc6198a0e8203005c080898713022614193897e8203006477f801706ea260c4c2898f095a13d41794017827e005c00c810120fe2a5a080c5df0bde1d1c09f801903321c540cb8017020209b454d823318ad04060488101032906660cb80170f8d065e00c8669027f005c0d340958e2a30fc04a8556804f12a41854025a126006200bc199004a009c00c84e9027e04ac83f81a3041a072400b8196834700642ef85ef0e8a3ae40cc813f20fe1c348378928827f009409f8199804a00640cc86690bbe049c4cc41998ae217dc0cc824b0c2a3cc20ccc5df0bde049c3a28eb913e641bc4fb41978686120204ac393012904fe478809111f9046622e83e2817f153c66d805f83f234aa012c0270032009405f805f02030834271812b176e070c62a8197002e18c46198051013202ec3a58242802f2e7c2838017119502fe10f805f8032009c77f805f0bbe17bc3a28eb9017e26d483789b0817f177c2f787451d721d1c38a8d89017e41bc4f9405f80be268a05fc5df0bde1d1c38a8d8913ed02762bc874d08ce18b427587090b45009604e8025004e00640818eff122e12cc48e409d803219a40128019004e3bfc04e89a3096626a204ec5df0bde1d1c38a805f096636244f1405f8bbe17bc3a387270f3226f44c9854f19b63b140228395013a017c4dc409d8b82271a012c025003202fc012872080bf0f1c856823c804b0064334802480b3114c6918f7320c60f1c262804301fa07640d18118804b00640138eff090a177c09f81011d6a1d3c331874d0c5a19442ef8025135626b46c3840900be42fa012c30b004a278c1bc8fa2804f0064013809d00b206bc270820d0256070c63381988497083419841af822216fc2ef811106ca049e2a78ec50466336c1c985ef0e8e1c9c2694059824e0274013801900b2065610684e302562edc0d781c280b316fc2ef805905f208cc67240598bbe01641b2409d8496009c00c820d0256065462d809d20fe177c2f787450e8e246448b87bb123d0656013824b0032083409584e30386319c5db812718aa0d0c0ca424b8032009c04e86690206177c2f787450e8e245c3bc87bb123102fe05f8778847b2fb414e8bdf058a419a10fc669003102760138019053602720d7cc55064904460988110824f00643348026813b00642ef80270efe102404e90be80b304c481a8bf305f20e4c1d0805908c6336c01781270ef104064dd89a3138610d40bf4027835e009c08089cd095226f2080c5df0bde1d1c39387150a9e336c762839304660404254825f134a134c47b41018bbe17bc3a28eb9138641bc37140298eca26dc25689ba804f06bc01380290032177c2f787470c3a26f44e68f99022e1dd2013c029003206bc2ef85ef0e8e009c3ba81170bbe040438885ef0e8e18747cc89c6805306bc2ef85ef0e8e187401489f313c627344de817f1dd21d64217843507260aa44d54029835e177c2f787470032059401390bf0466102402283930e4e2fb42a787451d7218743ac84d30052404c4e3845106160e5c7cc85b30f2e1c8a0d7c019034a177c2f787470dee04b427384830726336c4e6878113c50696096877483030d6c0a2831a82ff188c7204127847a0982042c1a5024e08f404240958466025205fc5df0bda1d1c38a835e816f117c4b98754813b08cc1c980b68033006405f809d112612c425b84b9148228d452986c3072629746c58a56813b027405f88e90bbe17bc3a28eb911ce3d24470409d8bbe02fc00c84b702fe17bc3a28eb9013905fe05f8763034d02fe05f817f112205fc05f8181111a225c2ec854f19b617bc762839307321d1c119888b0e4e134c42c418182fe02fc3b1887082ff006425b8181017e28ec78a85d9130205fc507418180321d8c27380bf096212e40c081af0d860e4c10dc9871e26263a0d7c4b1130506065278a3d07fa0c1452840bf817e06bc2ef85ef0e8e1c540c088670a9e097c42e809110b5060605f818110be06be00c85df096e17bc3a28eb90e8e1c9c0c080bf122e23d417b894318ca24ea0c0c181017e1d8c42b41818ec606020bec39904f102fe0be85df0bde1d1475c8019035e1d8c10d80bf0eee236a05fc5df0bde1d1c393854f17da336c7628399072601141cb846d0e820bc417780be843722d438588b082fb177c0d78019096e17bc3a28eb90ec6086c0be8b030e162c1a10dca8106ba211453f417d8bbe336c1c985ef0e8e1c9c2a78ec50466134c0d78019096e1d1475c874d0c5a1d8c17b817d161e3eac7e841af8bbe17bc3a28eb9035e22241ae81fd908a22120d7c019030212dc2ef85ef0e8a3ae44e3835d108a270a0c0c4e7003212c42ef85ef0e8e1c541a281af03fa100c0c086c3072635dc4cc41fd8032139c0d784b10bbe17bc3a28eb90e8e1c9c38a834508060604361863707260e846bb847713ee31944f741818bbe17bc3a386f70ed227344d2879f0f46153c0c08cdb1d8a16c417882ef072601141ca8c19101e17e423089c90ce60f841e38ec1191a391a0d7c4b90bbe17bc3a387152096117423d83931aee278a0c0c5ef0e8e153c66d87410726) (ReplayFast.packedGroup 6 0x1b5c0088165078a39541d7848517c10a2e0738e77017a0afc15c8e871cea0bbc1ee802d051614ea177c0e31baa03bc74083f705dd0bce3e08e8285e31ba474142ef84ae39ea176c05d0dba1b64310800f000601ba175c4891d050b9e6ea803301de3a04208850e85c705e474140ef9d06033407780e91c1e03cc72d8dd500662a2437442cf8366388a160ce5b1baa0f140b987051c4503d62a78097080a10bc07a42b3891a0ce2032c4e7026e0192158c01f13f90ab600f81a6855713346bd42a988461802150c08115050a6e2c483ce853319ec7b8867d1f3e03fc27881ab090a130428a417b95a22b6c7da8ade8247048c0bd429382ba12bc0ad41138ba2089c089850884e7018c04184151f7909b615d8f5084c31b7c2b0402389ce1ea4620904908c6008a0f7c1ef0365091e56184fb15710896112801f048d08c61188fb484bb3c64155853283270fb4767819284a310341f386b2848b3d3c7b1848f08363ea47b0414d820a053203bc5d300ee091412c847d0477170c11d424d9cfa106c742424b8a5e0ab2121c5e107b101668498c2d00b103d623480f519810906255823f826a164211dc5cb0b9e0c0211ac3b71e4908c67e98f24845f27ac76c89c4833b2b7c1cc8b1a82ab0554104819c843f135428b41f98dc2069a060cd690181024e38f875d03f1016e049824100ee0e9c09a805a80b340d40968eff074e016210dc4e308e1048e091905a841f041484441fb89f63dd20a3c6c3028e325a0fccfb5090e36620e4c5cf1831009626d8024838f076420b41c381be3eda0ccc5f5099d065e6bb8f25170106562bc856a80b3083402c8bb68303007c3904129825219aa093c3b90a7d048e2598194822f1744118836e816f02dc621405180a21daa081c3910a9103165988b04816f02dc25c84ad10c102de43284b1128d02962238ec8813313a42034023838e0264839401f8302008c12880a5003e02444b340a5818a060459e81230a8a08ec17b8c4b189a16742fb85d5033202dc2f587a7020602940938363032d02de062801f03020bdc6268b3d022e312c2ce81f5016d0606062819904a206020dac3b312b906be1c98c18816f25044b7892f016e259a0c0c927003f007c1288022828f152c604408b828e022a00fc023018a365400f4133877a11ea00fc01f00460bd406285d5026624c42f581810bee1514350900d0aa607ec0d683630dbe065c0814181803e1ef4099cfa50045049e17a85450476029438d825b0da1007e01180c51b2a008c17a80c5061208ec7c48117024e007c1e881330e8e18740e441339e12360c5b8412780460bd4062830904663f0438a891f18ae248204cc0530131031619e8022814b031414c8fa68047005c0118aa7002e0664282802306d21e1c83681c3047e39bc140826f050a3a4c7448de105ce00dc09380708047005c28281af036a0a240118b8717062de45348b8b0bc21be2011c1af036a0a2400b850500462e245c2885516fa2144535855121423f742f387290e4e1a2434586910e6e315c12685630aca11942d2804506fe103c10b82e7046a1a0c7b18d030ce2019c1788180804706bc0da82930512005c28281f9041e178411f8c33002e008c0998123014a29941748f650e4e0dcc7cb40a58a9a17841ae8f491eca11243ae8b13085e1c5412f80a515ad083e52f8b7f0bca1be20fccb7516de296c2a8906f1e6e3c320dac23f18660bdc3d8835305d61df20d7c01712f206bc00b897d002e25bc2a68975122641bc3ae87610e2a1c9c3168d770122206c49741a5845e24aa0d1c95f1f39026604c81c6832f0e440cb4199834615140fc82f7167a313c0cc85130466005c0d2827d029906960d2889506ba23b204cc099017206d20fcc1a305ee313408140c981923f920e4c9391a46253a0e1c017124d068e00b906d06d2068a0d7c01712cd069647588e5166e23720d1c7870a0a3a620cccb210e0e0d3a0cbc27d0781065625b88d482ff2b04268417b896a23b2097c95504e604bc2768b4482af12c425c8ab682830924250413f9d0605c471d412ba13a30f40678e10824f083c6444111842e140c13141018a0a050205bc54d0d9102562f581570b6d017e32385ee80b325c432783d30a81009e59984b111bd009622f80b70712135200cc5dd0bb2245200bc017004a006402f802700b2092c4884027804a005c52b8025002e00640138eff146a28ac1cc80590256405c66e82331866286a013c025002e2904515805f202e006452b8027034a28d202fc017004a294c00c810114823bfc51a805f1456298c52b817b096615c42f98fd90e8e1d342d7862d0129040600b802514a612b42ee85ed00be28ac00c8059122215c404b81110c1e28d202fc017004a298c529801900be290477f8a35064e295a02fc4350bba12b40bf4059802e262c012c019002e009402f810100b2049c0cb8019002e009402f810100b20654093c127142e0db44874127841a138c0958127038616b42ec8a3b034228b46c48a210e261e2437a8ec104a5016602c8101004a005c00c813f032f092c48741958496024448340598202017c01280170032059409f8a29147e13dc2ee85f3142e1d1c106812b0e2a187437b8efd00b104fe080801906ea049e2a782cf1d89040600b805f0202261c47781270bb2263a080c987043626041cc897e80bf))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5a076c0111d0a04241bb8e7701da0bcc6ea410980223a140e980ef1d02149c20886790dfe1404305828a80eb018c73e406b81de3a040088e850822000c06680b901ce039473b8e5b0a4e00ec14d804b821e074c35d8329090a056c27f81650c821a04101403b81de3a040088e8501ca396c29380e3019a38ec1e2831f0cfa188403c4011802239ec0778e810076375417d86b100ea383a01dc0111cf60b5472d80ef1d0203b40718e771c1e0fb45cb86490c56165c1768e8680233a0c089806b1baa038c707800300220b5472d804b01de3a043ab86810c56042401d83891cfa39fc1f486a4821303bc740811305aa396c0018011009614a40358dd501c6227c707404b83a2073c73c86bb1c7500ee0718e0f000617142e78ccd199e00f401d8e6d1c460424025411385aa396c00880030b9a171405c8ccd199e05940b781671c7501ae16a8e5b01de3a0403582fb05e238ec0e781131d050c06245832085e3000c00886bb1cf20b541788e5a85f70b5400880030b9a171405c8ccd199e05940b383c485ab004400185cd0b8a02e46668ccf01d6375416a80bd017602e41d58e0f01d60bde5458dd485ab05940b3813e844f06dc72d40c38c360c7a008c0c3002239f20c6ce8302de38ea008c0111cf6038c707803f01de3a041f684850cea1b1c7ea82d4818712140088e7b01de3a046ea80c31cf900460778e8100120042089c529031a01e68198dd480233a0c008800300f237540898179027e05dc72d83290492388a03cc0030b8a173c25080030b8a173c194810f00f223ea089c011090a000c0778e811baa044c72d82271c760ca473e8cf50c361d5c0e68e5506921cea113c1131cb6089c76f86392065089e0898e5b090a000c21d84f1062631dc72a4113890a000c05e80b901760eac7078a870c663d3c0898e3b09e239541a48ff08227000c194874a8023121400185cd0b8a173c0778e81017a02ec6668ccf1cf2004470782f71cb603ac21e8dd51cee0af474182fb03ae395473e8301150e18cc7b180670ff60df473f82ab02260f94113430182ee06dc71142fb9baa00cc03e80cd18790bde73c82f11baa03b41bb8e7685e307440088e0f01de3a040198e830a520bbe374818d8c72186c64f401181ce039473b83771cb500262078e7c80073a0c0048dd5031a383c0728e5b02f203bc740852901ce39dc02e80cd1cfa103c0088e87057e168437d8a8f0db2000c01a86711c4607340dd8e548023063470780e51cb6039c73b801105db1ff414dc3771cf1063674180ef1d02063473d829b05cf305473e429b853600246878dd4831b0a6c0048dd5031a343a167c40d1cfd063614d80bd002202ec0c68e5b087a00246ea8e8301de3a0405c8ccd199e059409f81771c4606cc0828499092e1b7c2b08226853700440778e8107ca0fa41f68e7f1c3a39ea0c6c0091baa00cc741801101de3a0429486e902f218d431c8fd50c3614f472a829b1cf60b3c1f283e903190a6e0048dd51d0600cc37486351faa03bc5cb8e80801339f40718e0f1d0600440778e81053639ec00483e507d2387473f400981de3a0420780eb1cb6038c7078e8301721a9436e86db1a823f541b88e2305aa00241d78485091638ec0c281b285ab038c70782cf819a022214dc0eb1cb6038c70780ef1d0203341f6803f0d4a1b6c7ea8088844f39dc73682ed20422ffa0c9ce55031b3a6c73f407581ce39dc0718dd501de3a0473e80cd017a02ec01c806f0c6618f4310862b00ea16842cc8e8680eb03bc7408f630cea12140728e5b01ce39dc2078063019a36bc21f8e7f0a42063472a807f039a01d4145401181de3a047428011013f148c74140119d0a39f40088e0f013e396c07580b381660b9c73f40b381d6375401980ef1d02104435f80ef1d0202f41f283ed207639ea04fc07d00c603bc7408411019a074c04f800f1f7a1b6405984391baa0fb408ac3bd1cf5027e04f80ef1d0210440c98dd501da39dc15e82b91cf239d411386dd0db6350434c8fd5022a39fc1c183e90ff60b541e6848f1caa130471d834b0c6104560778e81019a02341f283ed0229089e0778e81019a10e41f48bc71cfd064e04f80ef1d02104406680b30dba10e41f283e907da39fc08ace7b07121cf2059c0330c420bc204fc06301de3a0420880cd1d0e027c73b80f101da396c6ea81151cfe0e0c1f4843901661b7436d82ef0d320a6a08ace87013e39dc0768dd501e2396c03180ef1d0202e411381930d5e1b7436c862105de1bfc543858f022a05941e28173090a0b3a0c9c09f1cee03c472d81d301da37540778e810822033405e857f0b06064c73d82ef0dba1c0c21c850107ca13046ce42ef8172350431087e30d562a1c2428e3b02ca05cc16742279baa00cc72d807d01de3a04007863305e1027e03e806301de3a0420880cd017a02e46668ccf057e168437d81c30dba1b6c36c8e5b0c423f54338809f0dae03ac17681dd1cf239546ea82e71c7600cc5438e7f021a02240b283e507da056c5f08e7b065a2c9c1138508802339f40318e8501de3a0407380e51cee396c0088e7f0106151c74382bf0b42070a112c2a504490bb66ea904d1cd90046008863d0c560bb2008c01105db03bc74080e71cee1bec145c5471d0d00460728e5b01c6375403180ef1d02104406686dd0db23504145800f05da) (ReplayFast.packedGroup 6 0x3a1421181f101960adc4348057890a1472008c4871d4a1f02004c10500ae0042002c0211d023a0c05d8e7b00ae00142948e5b00120414008c1830021002671d8e811d0602ec73d8e7d09160ef405c8dd4800b001474280bb1cf63a040108ccd199e02a40618e3b001201aa061c057020a060c124828d027617ac17a8b23092e0982035ce8300d603062458e7c80d702a473e80c103aa01aa060ce831d0200ec00080bd0c66030463c8dd48183001474280a903ce000c07140a9800a3a140108e5b015201240648e3a817b3d8c7a783af002a0522054cdd51d02396c0028e85017639ec05e80a91c1d02f606f803b00662a1c31a86391faa186c0448c990a7a0f940c940a99baa3a0c74081bb1caa07343a140059d063a0401080051c7601246ea80bd0152396a05ec003000a38ec0c18b8e8153074c3a140059d023a0c01d81dd091202f46ea80c11e9e030c0a48e5b000a02a205ece83091204f4740852309d600ec73e84a3017a22e40c78e5a818300ec06040c380763d3c18b806a8183036c37840bb9d063a0401080c31d0a02ec72d80c11c76012435b8dd48183037c20885230182395407f8318818306ec0848e0e817701ac0618e851d063a0405d8e3b091200ec0608e7c8177008402480ba8187000c0618e5b03ce0334071c18f042503360618e5b1d0202ee05d8dd481870e4c01080c31c760f04024c1050092061400840c381863754064c07b039e3a0c74080210076007c71081070eae0a6472a40c39d023a0c29480df00762fec06186388183146c33a40bd81be149c1228679063d02ee01d81bd0d62383a05cc03b19ea0c0476f8e5b09e201ae0db8e5480433a0c0108e8108d602ec05e8e7b1cfa0f0405980b900d6383a059c48b0166061471d406b9cfa02f473d8e8300423a04235803b0cea01ac36540bd81763a0c0108e8108d600ec1d1847907420ef46ea8e7d017a383c0de8e5b17e614a405988b8817b00ec54386390c7a186c31580bd090e122c7428e3b051a396c294853d0d4a39541f482ab1cfd02f601d8a870c72187c3198f4f011a12f473f85290a46396c742828d0556029471d40bb9d060084740846b00763334242845d142639f45f98135024a40dc1de83a11baa33d476f861f097a14a42918e5b1d0a06f40f381b71c1e395404684f11cfe38ec1f08201052502e633a803f07da0302059c48709163a143798e3a80d7187c0de84bd0a52396a010c12d0166008473f80b9101e01aa05cce7b070211ac24283fd0382383c01f83eb073a1af47b187fb1cf901ae01d851510d63a12010c06b084202cc40783db005a008423a40b387e20eec6ea806b000639f4741846b1cfe02cc7428423089902ce1c1803b090e0b740468e5b037a383a052c4f11ca9027e245808d8ee62a1a035c12d00d6396c1d18ccd199e39ec1f1880f08ba042c11d815f1c7601dc74183e508d600e437486330c6a3d3c30b839d002a1a5c24485151d0901ae509828d1c7600ec741884101563a14244801f10f100ee01d8e5b013e375474181771c4606dc0598e770076396c04f8dd5027e078c0358e810176111400180b907ea39d415c85371d0a148474181771c460a342428249011a383c067805d02ca33346678e5509b2071c73f838f014902e60358e810076396c05c80bb8006059401d8e5b013e37545c7813e816700ec72d806b1d0202cc22283d700d63a0401d8e5b017314dc04f8dd5027e3a0c0bb8e23051a24d412440b38076396c04f8dd5027e05946bf409f80d60efc740408d8076396c0de8e2300d63a04741817700ef0efc6ea406b80d600ec72d81bd1c460234035803b1cb606f471180771c7605ac741407780d600ec72d81bd1c4606e472a80fd1cfa3a0c03b848501370ef473d804308de19d43638945023901de741806b02ca00ec72d81e3037e06f4667816100ee0a0c73b81a50b4241b4743404d837e18241ff804c811f03241eb408d813e3752035c06b1cf60ef4046408781aa021a046ce0f01aa37540198a89208101ae70782e71d0500ee01d818c80970fb41aa403b8076388c0ba8e8280770b8c6ea83bd020a05941718dd5003e3884273903703de057c496847a8023007c09d40038096383c0738e7701c637540088e8500d6396c0e980ef1d021044066803b0cfa186c31086a71cea000c601806f1cda00c411240038006012c70780e31baa039c73b80ef1d020044742841100d6396c0e9803b0c361a9c73a822d017202ec0b282c105fa023c14b403b8096383c01d80e71cee038c0088e8500d6396c0e980ef1d02149c00180cd0172080c1bb81651cf20ca4160404b80223a140358e5b01de3a042938411019a012c21c86db1faa0232025c0ef1d020fb473d804b01de3a0405e83e507d2367473f406b80d6190c05c80bb017a0eac70780eb1baa00cc02580ef1d0203345cb809b011239ec73f83e51b3901ae0358e23017202ec05e83ab1c1e03ac6ea8621150e027e0bb8e8280d7004474281b71caa076400180b9017602f41d58e0f00fa03ac6ea803301e239dc0778e8100223a14208812b057a0ae473c82d71ce9012e26080ef1d020044742809f0096396c075806b1c1e00440598e84809703bc74080111d0a104400180cd0172149c0e980ed1cf2012c71d810f09fe1904340820302de3a0a087c01105d63a12084c3ed0f0a)) (q (ReplayFast.packedGroup 6 0x20c741800d1cf20744165804b1baa004c06e8043850639da009c00b1cfe020c0e882cb009637541c080051c4611bc021803b1f7a40a432d86c11f920e741f283eb1c1e011c1bb872f1cee004c67981eb1ce9012e02e80d71ef60082006ce831d0a07dc0058e7f000a000c0f9800d08460fd473a804b1cf60e040288dd5033e017406b80210c661884337839f1d0e0a8420c81cd039e130472a8e3b0c62043409c8a8c80a30efc006404b801a02340028e23006a3a140068e830dd218cc7b581f30006108c1fa8e7500160e7c1548d57056e0a3a006ce831d0a002c73f80051c4600ec0018e81002a037c2948e0f073e3a1c0068dd5006a01e43748a8f1cf618cc31e85a100a63dac3158e7700ee33cc0288e751cda08640f5400d9d063a040058e7f000a388c73e83bd1cf60f9c02b83e7117d002e0068e851d0639f402580051c46002c72a80fd0076029408a404b801a3a140058e550172383c74183c30006012c740842107e639f46ba80a8801b02e47078e83000a388c058800d08de0282058c0b91c1e00147118043014302c473d400d800a388c0058e5501fa00ec7a0800d09820014711800b1caa03f40d4400d884e002c72a80b91c1e3a0c0028e230076368473d804308de003472d81e71db6088c1ef802b1cfa3a041f288bf0d7a18a47b1863d104e19d45fd8e3b090a37540c4815c801b03f47a080a0801702e4707800b1d0a06e472d84cd084e368473d80bb1d023a0c00683e508660014711846f00860df41ce8e7d00af1b0436e86a4801b002c74284cd20f9002e05d8e810172383c74183c3000a388c01d85230372396c0e980c301be080c33e86790d023e7c342862b0ca638ec0f4800b1cf60fdc35783dd00ea0302005c0df0a4600ec0e982030d0218ac33e86850cb619e41e180051c46000c18886af001600340608057001d012e6ea80db009502ee05c8e0f01763a141f984211d0606e472d83dd018714940028e2300760df41c48e7b1cfa11bc24382e08177133411140b980760bdc1df801480973a0c73f80051c46375401a805d007602e47408523082201bc54786330c723d8c30f80c10176012a060c6ff1ec610442918e7f007610a473e8e87090e1f8c2ae857b00ce12fc2bf85ef09fa0e1436b8efa81773a0c05c8e810a463754208803b000a388c01a806f0c7a18ac21c83e51b3a13046ea8e831d020014711803b006a01bc31986ff1ec6148c2088a8f1cfa121c03383b509fe13f41c381df048502e60028e231baa00d401d806f0c663d8c1f88e83009739ec3228e7c802b00ec17b83bd1d0239ec01d80051c463a0c5cb86430cb60354237872f002a012a059c40f07da021a058c3f71c3902a60028e2301fa106c01d84870e02130428c8e7b014b191483a872e814700ec0f881e71c760c7c72d407997f64014128402180721ba2004c49d0a81001674180050012383c01d80211cf601e474081bd1cb606ec72a81cd0a42037c101867d0c422fec6ea8d411cfa19d424280b280f3008473d80091c1e06f472d81bb1caa0734002852100760efc6ea803901ae1cfa010c0091c1e06f472d81bb1caa0734002802100f202361dd8dd480f3148401d80d7040619f430d862100f2300c73640798dda0fec6668ccf1fbe0a9412e8e771cea093435340218012383c0de8e5b037639540e680050a4200ec74080df040619f431080791d0239f420780091c1e06f472d81bb1caa073400285210076037c101867d0d0a3a0c2a080211c7601240c281f108d606cc24284bc80ef0f941fb82cf087100260048dd500762a2a004c009022900860e7831f091602f433c401187763a02004c00901aa033c03b8e8080133a0c1c9800509c6333466780091c7600440108dd5009206143618769047611ea010ce55007e0014290803b01521ac43d58a8707ca3a0473f86390842186c29e8e5b0a6e092414685eb164e126a008c0091c760e4c00281b71cb639f41bf801107ca0fb41f58e811cfe00846ea86b71d0a133483d4021809206143618be0802300fc01d80a906aa375423580488013030400280110d96002473e4011800a148401d8edf0c3613c418f82271ca900261bf803f0a4200ec4138645075e3a0474280b10a6e227c72d40058076008400280091cf6004404683e507e6383c01f80a91baa01247418e7d1c76122c05180890c8618fc7cf824509e23a141e48e548147001401d808d07ca00441f98e0f001239ec01f80a91baa39f47418021009238ec24580a301a2246c72d86cb036e3b7c05240a9950e033c548408d800a00442108003089901ae014822e80233a0c0108011009237540048e7b1cfe0e04002803b1cfa10540358e0f150e0fac0468633090a121c3378e85079a108c0f88f6c80d739fc0028e7d082a002473d8003004200440248dd50072017404181bd0376396c72a80d70dd21adc0e686331d0a19c421181f100af0adc06540119d0638ec0608e3b1cfe002473d803b1cfa1fec36386cb1faa3b7c2788e55036e06ec72d8e0f007e03442524009800a00ec1dd8e831baa39f40048e3b09160fc473f808d0ff6383c3658edf03760292004c00507e2008400280091cb639f41dd8dd51d0600ec73f806b03d206ec0088e0f1d0a0234211805680d7000c01080050012396c72a81cd1cfa39fc20a83bb1baa035c741803b0022) (q (ReplayFast.packedGroup 6 0x11841c981290342048400e8391119613ac2638197169900a60118027002e0cfc00c8bf3185a40d41c985cf034e17742f78cdb00f2266407b8b4a804b008c0138017067e00942ec81a7139a1e3c66d4025804e008c01289d4804f009c254801f1382007c00c80270952008c4e380791385009e00f80190046069c4e880790dc5006600c801f00510066011812d003e009c00f802302ca41241c980190029009e34789e2804b04c46b980168047026c0498027011a137c1568025002e3c543a386f70806010c17c813705ea021402a847d20ca008c4a7844f034213e4760824680873c544e689990962010a04dc01f2095024e156809d011a026c0498401010a27542588004810b04dc042409d804a024c04e84b110c60d44437409d929a23dc2ec8f150b92246204dc0b70126153c01286110bb23c542bc867719b61d1c3a6886b0e4e18b4006856b02ad024e00f8068811b007c32e4025804a1394049840103490096407809b011a00946af81b10d72273204dc80f0726024c6bb864d0e9a15ca049c3031abe069a046c08d108213942ec8f150e8e1c5439385d7017e07d2046c841060501e604e8f1480ef007c02840759a56069a037c2b10a0a27d479287131d7205ec0378279140501be5ac823116b901b600f834480d3002c503405f807e02ca02bc03700d209b2028c9e513d6005c4f585590e8e1c9c4f681a70aa216142b68ebd0512317c028405388ba0902028c01f132d01362bd902c800f033c5448006809701b45034047803e277a021c2fd01ee232201dc01f000900ae1cc854d1e4a147c38a8092800b22240028886803b0a548004011836215e4174829d05120f0c13a8352801b15e4274857101e9002e4fd8f8d0e8e00344e189f313f6153438a825f1362176c005400d93e600344e8801d206d003600689e9095a3d1c3a78663005622140ff83670a5a2774275845f002100ae3c785dd0029003626f800d13e600ac37386cd202a0e4c00a402b93e61b0c00ec3931412176400accdb034d004e0fc8466802330944ce400d93e6282400689dd08be00442a689fa802306bc7fa400d941227cc7848017133a1d1c38a85f705fa051c07b89d080171c9c38a81a7017e2402002c1a7000a153c43f400590e6005c17e8f150e8e1c9c0d3800506ae0d341448f0d1109001678a87451d7217640fe81a68007176c02f85648003000c1df8dd5000a388c01a8001001639fc73e803b1945000e0008e7d001639fc0028e2300763a043fd86cf0c7a000c6408dd48007000473e800d1cb6001471180151c1e06e472a80fd1d02026c741400180263754242800d1cb6000473e8e83090e3a14001801d172608340068e5b0002078c73e804717e2383c7408053002239ea001c485002639f474184871d0a00ac0068e5b0002078c00580031ca2319c02184dd09a9010e74184871d0a121428a4003801a396c00081e3000612140098e7d1d06121c742802b042637540028e23006a002c73f838300c6020c01d81510086011c70781b91caa03f45f88e810782036c1c5806f042a00ba023c00d1cb600040f18046808739f474184871d0a12140068e5b0002078c0218e0f008f2fc400a4043801a396c73e8e83090e3a14242800b037206fc26a85148057003472d800103c600146668ccf041a138c29b853902c2057400a83c1047600ac707847d17d60ffc1d44013890a003472d800103c639f40028ccd199e06240b0815d04763c2c01586591f1e3a0c2438e850a720d1c0098015009a383a009ce83000a388c01d8e7b08de21da000ce7d1c7614440008e3b001639fc73e87fb000a388c07d800b1cfe0e0c20a803b00061b1c36586991dbe0f3c0a58f6109e2363c1898e851caa39e41cf8bd91aad00460068e5b03ce002c73f841500762fec06d86330c7a2ecc337862b0d1a0f2c6d785770982421474340019c76002c73f8e7d000239ec1f58e0f000a388c07d800b1cfe10540068e5b007606e472a8e8303aa122c39780bd0cad000671d80011d0239f40088e0f011a002c73f803b013e3a0a008ce3b00023a041f2800b1cfe39f420a800d1cb60014711803b199a333c0dc8e5503aa004473b83bb1baa00d406c8e83091601bc05e86328023014c134853521060eec0cd400187ca001471180fb001639fc73e838300c6003472d80830076000c1f483e71c1e39ec4b881b91caa075400880e11cee0a8c1538e831cea39b4245800104321d4a008c1d5000a388c07d8e7d001a396c0058e7f002219847cf8f7104e606ac15b84c31d0a079c1d5842b1d0e0afc1628e77054639d2008c1d5000a388c73e803b0a222d0a006ce7d0022003474081d3001639fc01d83831d06121c03386cb0c361d5a008c00b1cfe004473d8381001a0014711803b1cfa1ebc74140119d0600340e980051c461494046803505dd00360058e7f001a105473e400d80223a1c0068e7903a23a0c742800b1cfe020c0028e230006010c6ea803501ae1ba400986350c720af41638fd50c3639dc00d8047014607b470785291caa0a8c74082d90dda39ea021c00d1cf20ddc0214047800a1bf4711401380ba004a008c00d1cf20b2c0e88e83001639fc04180051c4600446ea805d006a035c009cf7b0dd100460098e7b001a39e41658e831cfa018c00881d1001639fc041803b0e55004e03a800b1cfe) (ReplayFast.packedGroup 6 0x18847b180210192360466c841f0119032602e841d1c8a020c0ef8ce6818b001468a8d17194a3b0c66440c1800a03640678be4817341b401c85b50b760ee4059849b00e218cc7b180ab0a0a00746be8e4519c502ae6c28d9f1ae219146d140958baa1c8203fd06d179202ac5e840219a96353c6ac86451ab9004e1dc80b9007202cc00980cd000a030401080c9018a036403886331ede01fc6418c7f04de31d402b858d0626309c0c3870e80ff036403886331e9e16f40bc83771a96353c1bf8d2d04de334402b8e45057602541898d6101f21c3c0c38c3900fe050c278841518ba354c26681ed178e200a060c0c1019b35641bb8c948183001406280c101933d645ce40c5995a0ddc63840c181b2010424280c5190e322c245837f18fe309c13781f1018231d2062c0c9018a0ddc6a740c986ee352a062c04109160364242837f06ee30e469681f104de3344060c057012a0c4c07c81628043304c1bb8c008027001401c8d151a2e2eb46908c7b1a2232941bf80d7004207443198f631ede34341378cc9042e3e2c2c68da500260c4c61883ad0e1e01040c38c0a817300e41dc80b3000a0e9429b86d307ca030468a8d17175a34840628c0b037a02e45f240c582ee3732060c03901820dcc65640c1874a14dc36983e500720ee405980c901b201c431a8fd517fe0dcc0628d59012e0302064c373176902ce0598bb9008a2e82060c537084606f406480c10416329c00b40c98ba606d2062c039000a174c30282b517ea06d4060801706822fa201cc27b007102f630385ff05be07cc081807c807300e41dc8d3080732ec401c82650002001468680d91a8e391469940ab803a141201cc00504ca16d42de8d0d1762000469980d900720aec1bf8bbb0c6618d469f8f630c8a350c3fe83331a5a02ac5e38cf10e32167c18a80f9186a07c40b1848500aa09241bb8c7e815734fc5d88039000a343406c86070b7634dc20a829f013612140e5848b186a238c63384d5015502ce01c80371961023e1b280c4800b0a04135800501660322002c00500f60a0404780bd019a174c05e85d500d634fa066c6070bfe150c0d181550205032e2da85bd06d60cca047c00502ca02f42da85bd0ba60a0403d826b04ee2ec40008ca9042e00dc03986331ede023c6968b1f04fe30d41468c671a7e01541a787a109521e1a047c08f06263d4483682c91a8d02ee0c4818f186a34cc69f848b00a9001600280bd05060a045d88d3f0076181c2ff860502e205dc61a828d004900161408283176202f430385ff0c0a17540668025019602ec00240cd98fe17540b980048197181c2e985d517c2083a063cf5b182502ee05d8c34817b031c140906d017903262da85bd05a20b341698333069a1e1c2828d60818f09ac14080b3040e16f400b893f018634fa059c5b50b7a0b4405940c38ba619fc10886e50246000c00b40c18ba6354205ec5051a8d02ee5d8816d18fd02e60678a9100e102de024805481670ccc00b40b1974a2ef42af8bd0815f15e4394875f015d02a61378d3e814f007c4c840a580a226644c983271321028e00f89d8809b157c00040038af61534189802300063f140268fb11d7a1d3413686510c5a32ec6cc902b081e03840464023803e1562009c0130045003e009800e8143004c3e2409f802642da04ec0130385026e0098c3c812b004c3ad40938026340a046c01319f1022e0098594810b004c8144083802619c2040c0131f7901fe00986b480ab015469f407d8856029a03cc42b041501de00f88f880df007c4f040558082303a029c31300d9012e18683070e61010e14e832f0c19004e037807700961f7402187470d0e004c02987ea8087012c03c8042802701dc02587dd010601f4343883b0dee015460c801280ab012c03f8083089e117c2658812802701bc03b804b0fba010c00b88230f220c9c04087eb0be6004c3a386f7100a117c06387d2809701bc0218bed0e521d2434485f31aee00741c98055206e012a02ac04300de2fb439486891aee0e4c00b87490be6007478a872d0cbe01fc04186c30be2015203bc06f0086005c03f8083055a2fb4394872d0e921a2432f8f150bde17cc6bb801d0726046402587f717b612dc12980950f05012e021804b096601da040c043002e007425980130fd501e678a884a80df20bc021806f0e521d2478a883680df0fbc04180810aa215ba02ac81917b61fda029c08300fa30ea025c01f0f39010e00f87b6805f007c4c940299836302c2d08c20801300a46978eff002601b481b8a1308ba11ac2908485002e0404282906d09761bbc7b1800920363a8c3fd8e9e80132e7c28383f1001100a600f90370726284c00980510052005c4fa402980d2005c15889b3086a012c0a74027803e27d2009c0130472014a009d0370742117411f8f55024a00bc12c845d1ace17ac22e84a1142640dc70e845d047e0e847aa8125005e139c2f585d302b2022c685802700520acc140845d02b2284c7aa84ef206e0e8411f8125005e174c2f58e1d0116342c01384eb0726092c4ab806f00262682014c3231eae04cc1434027942640dc70e84ef004e0d3468c835709d60e4c03783610389009e17f8052804b303c608860880470184748401d8046009c00b833f0032137c01285dd0bde1d1c38a86f7005226841068bf3185a40d429581ad089e)))) (q (q (ReplayFast.packedGroup 6 0x2f245ce8529002e2d9a00cc01d1722008400c8bb9006600dc5d282bb00c2004c5e280e10ba617547ed8039179a00f45e8841300760f941f383ed17822e346bd82ab009e06f42608b9901f204146da8738807b004c5e28037174a018401982bb00322ee4010801d172200e45e68bbd00be1ff45c68bb5037a0ddc5ce403b804200cc01b8ba50576004c3548bc48073104404e8b9d037a2e341f6803f010d007601080191772174c5e4846f00822c5c242801c8043004c5e280330b4241b45e84019823e004c0198037174a0aec0308bc501c22f245de840f003202c4010803900763d4c5e08bc90ba6175402087fb172235045a481bb037a0204082877a8077001430385ff0ba61814242848b090e1e6c0fa8b95179a03940f1801b055d00e65e48005006e2e845d280330026181c2da85ff0ba618142dd82b5171a140c43681f504da1524242831302823eb2010c037000a00640588ba5177a157c0098bc5081e2f241438ba1072600cc15d806101c2181c2e9860500720f0c7a98bc708520e2415a8b8d1752140c01e826d00421b6c04283b306b610e45da83e505be1e941024021842e3f242fe8021052100e61a08013178a103c5e48033006e2e9415d806101c22f041c1803b0082019c5c88d410322061c01c808080772f2430385ff0b7612142458487172a2f340c58c6703e210ac2a4821e803300dc5de8ba51742085c019826302221a545c686cf003100ce00980051a3a2eb4647804b0c72186c01980631a1a00ec00281870322348461887ad18f5018e0028c0b002634745d68c8f00c601cc00980051a3a2eb464780330bfe086c2ea89eb000a343401a804b0c6a251403e8c3101f6046c69084a7008101f6002818b1a4214a463d4073802e00141a08d0c80c700ec019c04b0c6a3f540028033181605dc690403382ca00142e985d51fb6018c5f28033172e022468a83e50f49018e0b285d30baa001402781bd020a31ec0b68c30809700142e985d504ae345438b866700e240946528be5006a05946058d0d00963f6c04b87a480732e540e78b9c806f004c01b826f1a7500de1378265000a01fc6868ca9006e41b46a34037806e168415f8dc080431fa411b40199ea639a45e040138b7216d42de85bb002610842128423088a066424d8019003a04bc2828da28033004c21185b50b7a16ec2dc84210332111424d85d50e66366a009c019002600e40108cbd077235b403180a919c5018e01b80051a422eec3198f631afa0dfc31080d900ba16d42dd82bb00ae3b0c04983131b3e03e43fe8d9b0936106c84d80811236051462240218032004c01c808d077202cc03e808f0116018c0028605055e3d8c7b780950042174c286807319aa3e44322848519ce0ecc29b801d12b9025664e8f351941023e00280950c663d8c7b7809b194a32cc64e808f01b2391416f8cc28137001404d80219a2e332468a837f0041026e286807319aa0dfc7c8864507621214673841d017a33aa03ec0390026006404683b9016601f4137808b012a18cc7b18c7f01ae05e46998d3117663e44322841d090a350c05e8d46812b00143748bbb18f5022e079844280fb01f4031c6331776018a03ec2db07723d8c047808b19ee33ec7c8864506fe121468283b103e610741c8807d1a11023e6598cb106fe3e4432283b1090a32fc20e83a5017a330a045cf631ed601740028219015a345c68a837f1f22022c242848b01f230c4195909a811b174c2ea808d00d602340098f1b0b6a16ec250808f090a010400985051842162c6a3408f8b76030c7918016811b00e40098019077202cc78d8357085e00142da85bb089602340f983f505520adc16d8287012a12840478323002d025615b8357003a023e3028005055e14146948dc10ad225f2046c0190026001430385b50bfe16ec24d854303ca0e4416d80b9003a03642828d28803302345de8bc90b7216d42de85bb0842108c220844517822f3424d81990032121c114408d877200e40098f1b17a2032403fc26f176101ce0028d170a1a3362031c00500e21ba403980c118f605dc0de8c0a8043085c6d24013802601fc2ff85b50072001430385bb024e126c2a180b300c600840468d251b020af404781cb03b6075c1c88c4918d6319c5f0825b0195023e0028d2501b2026c20e906d1b45023600281df011a34546b28d6d01b20af420d8487014100860028d11004203645e1408d800a077c0468d211afa036415e841b01350236002808d00e218cc7b186451a2e0af4066906d1b09023600280d90182345c0de84870082302a031c005175a2ee45da8bc9177a2f3415e848700c6106c32281df008235040408b9101a606f45c6407f8b6a004c2e985bb00fe1b4c82e83b9093602345dc8bb517922f345e8808f0c1613cc0ce408d80720ee405986d320ba025432a80c100e218cc7b1802101560b2c04680cd04de350a04ac5bb0b6a126c01c83b901661b4c82e85b90b7a174c2ea8199012a036403880b90c6609bc7b180ab018a14141a680a4818b16d4801842d066a08ac0028605056a287c7684095800a3484692801d025d01fe01c80050c0a025415a82af01d20fec2da801320da00e400285bb0882126c03f80cf017203640628d28819f18ec801842d04de099c19a40cd83be107c04d40c997722ef45d08ec31749023606080710c66) (ReplayFast.packedGroup 5 0x4e00f801311ea23c401187470e2a23fc0488d8911e5004e00f88f10026060402c802111ee009417e801d0a16003a012c021003e23bc036876907aa215a010c01f11e21e24007801d920a3c543a38715103e1c8447886c311ee072407b401b803e270a00cc7270e2a153c0ca8d768003000408b401380262104007401388060e8c00f84c10e42026402d802d0955003e051804700de1764011874d0c5a1d1c393800f055a007c4ee8d4d134d003e023806f0bb201dc01187470e4e1c5405f82ac800f007c4fb4005801a0242000c0010ba6003c024800100f6001c00285b50ba616ec14282711a8e34cc2508012801f000403d8007000a174c0078485050a09c46a38d3300270134351400f80020a1402a400780020a1469f4005800a0a140004005800a00042da85d30baa16ec69f800702a612142508055020a3882003c07b0001001600380050aea000430385ff0c0a17542a4878d0a7e03ac05d801b09d6003c13e8020801f000469f85b50ba616ec23384e50c5e02dc2504007877e000600285b50ba617542dd80130066006402e8c8f003a00040078165204a18cc012818b05ca00c4003849f00d6364c6228d9b082207740414007802600dc00c800f000200940c8818b003a00c41a08165002e00a401a81e70c0e16ec01c80790a2a05fc0dc8505000e2fe201cc485008241b42828d9e8063003c00985ff043500a60028c8f180a00a45fe8725018d009600280370062004c00780330032323c0b290250c6a17f41bc8024806309ec000402598ea32246384021855e240a007c033002600dc0108cdf0002006413d800f19710086019801d0b42000400c803704f641b46758cc3001f014c02b4001803a00140098019191e00cc01b85b50b7a0a1c0108d3b0002168415d8d47006218cc31a8f4f1faa003c01d8d430ffa0ccc01281bd0e3a2fa2012c6070bfe1814012803d0072078201dc411007500f600085b50b7a30d419b80fb02d22e8c69681e50da9003e01880130066006400e805d001d00c600980370066006400e8005050e008464786070bfe174c30285d50cce01c48128be9006200d4012813b037a053201dc05d0dae020c62c81dd036e30d45f08039890a0152010c005191e059481286331ede3dac0b2823300ba1754172800f1a7600042d08d4700720084158825504c6177c1108ec513dd00e67a18209101a006c678821d203100862d085d30baa00847d889bd13c60dcc2598f2113ed00862ea890313d62a2c21a8be9012e26ca007c2e50c6634ec63f85a1001e0ddc6a38d430ffa34b200ec5d500d1006600c801d172200840098bc50bfe086c5d881910682)) (q (ReplayFast.packedGroup 4 0x760008d78803700043d940198002274a00bc00113650056000899e802700044e240118002282a005c0011205001e00081f9141500060008007003e002c20081a68007093c830909e8003008c3a387150006004c00c8233000200542e780250005000600b80230e8e1c9c001801508be003c2e785cb0b8e170c00880130a9e346c144805b0001006600d855a80030dbc12c8000802b000c60e80230e8e1c541c9801f1aee069a008c015003a000c008801700460bf43a387490e2a0084695801904662fdc4da4021803a000c0098009157a177400b80230e8e1c5417e8021004b08cc5fb81a68043000c0098cdd00370e4c03280748023006c00e801080373c543a38715003a000c0098ad51aee0e4c032800a8007000c00b4015803a029a001c01d0046000c00a8749003e264417e81a7001626d400cc5d9015d005601187470e2a097c2d58399003e0052008c01f1369000e001801d156229b455985d900461d2417e80af155d000e00d802f0006003c00f81a7003e008c3a387270022271a001c02f05fa008c3a387270dee1c5401080030fe62c542a78d77078e346c0228395051208f41a9845b2061000e011874d0c5a1d1c00180191611008601187470e2a34ac62b8b08803b008c3a38715003e01d41198727034e004c2a780b51aed) (q (ReplayFast.packedGroup 2 0x842bd8001002e006c0018013003a0ab4015840b046208d47ee8435086210dc0ef82c3013d000e00b801100020ab4003854f001200642f181fb001e009401080230e6a000c02840259d72192c021402388be30641c98f2504621c4c275864b0c260f0c6ad82ac8017007c00540018002009a010c0010561) (ReplayFast.packedGroup 1 0xb003e01a400280170012003c000800300260ab4003817c800b00440008015000a0ab2004c009002e0044000800d0559002626083e50022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34369 : (runProg 6 (evenMask 217) (s34369,get4 s34369 0) p34369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h78 h84 h96 h99 h100 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have good : Claims4 f s34369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4602 u115 115),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z778 32),(R (R (R Z5412 u26 26) u117 117) u120 120),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1971,Z6110,Z1971,Z1971⟩,⟨(R u126 Z3201 126),(R Z6894 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4794 u26 26) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5550 u29 29) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2187,(R Z6312 u28 28),Z2187,Z2187⟩,⟨Z3475,(R Z7592 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5205 u22 22) u26 26) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),(R (R Z5775 u114 114) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2425,Z6476,Z2425,Z2425⟩,Z3752⟩,⟨⟨(R Z572 u28 28),(R Z5317 u26 26),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1666 1),(R (R (R Z5865 u115 115) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2833,(R Z6642 u99 99),Z2833,Z2833⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4658 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R (R Z5430 u29 29) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2007 71),Z6166,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3322,(R Z7078 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z305 7),Z4849,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R (R Z5581 u29 29) u117 117) u120 120),Z1103,Z1103⟩,⟨(R (R Z2239 u99 99) u108 108),Z6354,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3545,(R (R Z7755 u28 28) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z470,(R (R (R Z5230 u22 22) u29 29) u115 115),Z470,Z470⟩,⟨Z1372,(R Z5794 u124 124),Z1372,Z1372⟩,⟨Z2454,(R Z6518 u108 108),Z2454,Z2454⟩,Z3787⟩,⟨⟨Z599,(R (R (R Z5339 u26 26) u29 29) u127 127),Z599,Z599⟩,⟨(R u100 Z1740 100),Z5974,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2888,(R Z6700 u108 108),Z2888,Z2888⟩,(R Z4278 u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4703 u115 115) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z5477 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z2057 100),Z6212,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3373,(R Z7244 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z328 71),(R Z4873 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5723 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z6392,Z2295,Z2295⟩,Z3635⟩,⟨⟨Z503,(R (R Z5275 u22 22) u124 124),Z503,Z503⟩,⟨(R u84 Z1428 84),(R (R Z5814 u120 120) u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2502 u108 108),(R (R Z6556 u28 28) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3835⟩,⟨⟨(R u78 Z696 78),(R (R Z5378 u26 26) u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u108 108),Z6006,(R (R u100 (R Z1866 u99 99) 100) u108 108),(R (R u100 (R Z1866 u99 99) 100) u108 108)⟩,⟨(R u121 Z2955 121),Z6761,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4775 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5502 u115 115) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2117 121),Z6264,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,(R (R Z7446 u28 28) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4894 u115 115) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,Z5754,Z1177,Z1177⟩,⟨(R u126 Z2388 126),Z6432,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3707⟩,⟨⟨Z544,(R (R (R Z5298 u22 22) u114 114) u115 115),Z544,Z544⟩,⟨(R Z1579 u29 29),(R (R Z5839 u114 114) u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2633,Z6598,Z2633,Z2633⟩,Z3884⟩,⟨⟨(R u71 Z733 71),(R (R Z5396 u26 26) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6052,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3029 57),Z6855,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4614 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z791,(R (R (R Z5416 u26 26) u120 120) u127 127),Z791,Z791⟩,⟨Z1976,Z6124,Z1976,Z1976⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6898,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4798 u26 26) u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1023,(R Z5559 u29 29),Z1023,Z1023⟩,⟨Z2196,Z6320,Z2196,Z2196⟩,⟨Z3495,Z7604,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z421 65),(R Z5211 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1336 u94 94),(R (R Z5779 u115 115) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2429,Z6490,Z2429,Z2429⟩,Z3757⟩,⟨⟨Z577,(R (R Z5322 u26 26) u115 115),Z577,Z577⟩,⟨(R u65 Z1692 65),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2838,Z6654,Z2838,Z2838⟩,(R (R Z4191 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4670 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z5458 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),Z6176,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,(R Z7167 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z310 7),Z4861,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1118,(R (R (R Z5585 u29 29) u120 120) u127 127),Z1118,Z1118⟩,⟨Z2245,(R Z6362 u28 28),Z2245,Z2245⟩,⟨Z3551,(R (R Z7765 u28 28) u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R Z5234 u22 22) u29 29) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1379,(R Z5800 u124 124),Z1379,Z1379⟩,⟨Z2472,Z6530,Z2472,Z2472⟩,Z3805⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R Z5366 u26 26),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R Z1763 u114 114),Z5982,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6730,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4295 u26 26) u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4718 u117 117) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5482 u114 114),Z917,Z917⟩,⟨(R u100 Z2069 100),Z6222,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3380,(R (R Z7253 u28 28) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z332 71),(R Z4877 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R Z5739 u114 114) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6406,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3645⟩,⟨⟨Z515,(R (R Z5279 u22 22) u114 114),Z515,Z515⟩,⟨Z1485,(R Z5821 u124 124),Z1485,Z1485⟩,⟨(R Z2506 u108 108),(R Z6568 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3860⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5382 u26 26),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1885,(R Z6014 u108 108),Z1885,Z1885⟩,⟨(R u121 Z2960 121),(R Z6783 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4386 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4780 u22 22) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z5506 u120 120) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2125 121),(R Z6280 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3430,(R Z7483 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4900 u117 117) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5758 u120 120),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6440,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3713⟩,⟨⟨Z548,(R (R (R Z5302 u22 22) u114 114) u127 127),Z548,Z548⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5852 u124 124) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2735,Z6606,Z2735,Z2735⟩,Z3990⟩,⟨⟨(R u71 Z742 71),(R (R Z5400 u26 26) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1928,(R Z6062 u28 28),Z1928,Z1928⟩,⟨(R u57 Z3034 57),(R Z6878 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4571 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4634 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z802,(R Z5422 u29 29),Z802,Z802⟩,⟨(R u7 Z1986 7),(R Z6132 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6996 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4807 u114 114),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1049 u29 29),(R (R Z5565 u29 29) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2210,Z6328,Z2210,Z2210⟩,⟨Z3503,(R (R Z7693 u28 28) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5218 u22 22) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1340 u94 94),(R (R Z5783 u117 117) u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2438,Z6498,Z2438,Z2438⟩,Z3763⟩,⟨⟨Z584,(R (R Z5329 u26 26) u29 29),Z584,Z584⟩,⟨(R u65 Z1704 65),Z5958,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2848,Z6672,Z2848,Z2848⟩,(R (R Z4239 u22 22) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4682 u114 114) u120 120),Z35,Z35⟩,⟨Z859,(R Z5467 u114 114),Z859,Z859⟩,⟨Z2033,Z6190,Z2033,Z2033⟩,⟨Z3341,(R Z7195 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z315 7),(R Z4865 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R Z5714 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2252,Z6370,Z2252,Z2252⟩,Z3609⟩,⟨⟨Z482,(R (R Z5267 u22 22) u127 127),Z482,Z482⟩,⟨Z1388,(R (R Z5805 u114 114) u124 124),Z1388,Z1388⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6538 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3823⟩,⟨⟨(R u78 Z635 78),(R (R Z5370 u26 26) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1788 u36 36),(R Z5990 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2947 57),Z6747,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4302 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4729 u124 124) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z5489 u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2086 57),Z6240,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3386,(R Z7287 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z336 7),(R Z4886 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R (R Z5745 u115 115) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2344,Z6414,Z2344,Z2344⟩,Z3661⟩,⟨⟨Z522,(R (R Z5288 u22 22) u117 117),Z522,Z522⟩,⟨(R Z1497 u94 94),(R (R Z5829 u115 115) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6576 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3864⟩,⟨⟨(R u7 Z713 7),(R (R Z5387 u26 26) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1897,Z6026,Z1897,Z1897⟩,⟨(R u121 Z2964 121),Z6792,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4405 u29 29) u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4784 u26 26),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5537 u29 29) u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6294,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3443,(R (R Z7548 u99 99) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5194 u22 22) u26 26) u29 29),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1251 57),(R Z5763 u115 115),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2404,(R Z6454 u28 28),Z2404,Z2404⟩,Z3727⟩,⟨⟨Z555,(R (R (R Z5306 u22 22) u115 115) u127 127),Z555,Z555⟩,⟨(R Z1605 u127 127),(R (R (R Z5856 u114 114) u115 115) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2818 126),Z6626,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4014⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5404 u26 26) u114 114) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1951,Z6080,Z1951,Z1951⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6886,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4582 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4647 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z5426 u29 29) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),Z6148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,(R Z7043 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4820 u29 29) u114 114),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5574 u29 29) u114 114) u120 120),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2234,Z6340,Z2234,Z2234⟩,⟨Z3519,(R Z7740 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5226 u22 22) u29 29),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1363 u28 28),(R (R Z5787 u120 120) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2450 u127 127),(R Z6508 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3780⟩,⟨⟨(R Z595 u108 108),(R (R (R Z5334 u26 26) u29 29) u114 114),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1729,Z5966,Z1729,Z1729⟩,⟨(R (R (R Z2874 u115 115) u117 117) u120 120),Z6688,(R (R (R Z2874 u115 115) u117 117) u120 120),(R (R (R Z2874 u115 115) u117 117) u120 120)⟩,(R Z4273 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4694 u115 115) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R Z5471 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z2052 u36 36),Z6198,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3355,Z7214,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z320 71),Z4869,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5719 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2261,Z6382,Z2261,Z2261⟩,Z3619⟩,⟨⟨Z486,(R (R Z5271 u22 22) u114 114),Z486,Z486⟩,⟨Z1392,(R (R Z5810 u115 115) u127 127),Z1392,Z1392⟩,⟨Z2490,(R Z6548 u28 28),Z2490,Z2490⟩,Z3828⟩,⟨⟨(R u78 Z680 78),(R Z5374 u26 26),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5998,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2951 121),Z6753,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4310 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4769 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),(R (R Z5496 u114 114) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2099 57),(R Z6254 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3413,(R Z7407 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4890 u114 114) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R (R Z5749 u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2377 126),(R Z6422 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3689⟩,⟨⟨Z538,(R (R Z5292 u22 22) u114 114),Z538,Z538⟩,⟨(R u32 Z1558 32),(R (R Z5835 u120 120) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6586 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R u7 Z720 7),(R (R Z5391 u26 26) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1918 u117 117),Z6036,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z3019 57),Z6817,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4535 u115 115)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4790 u26 26),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1010 84),(R (R Z5545 u29 29) u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2171,Z6304,Z2171,Z2171⟩,⟨Z3469,(R Z7588 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z387,(R (R Z5200 u22 22) u26 26),Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z5771 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2411,Z6464,Z2411,Z2411⟩,Z3737⟩,⟨⟨Z564,(R (R (R Z5310 u22 22) u120 120) u124 124),Z564,Z564⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2827,(R Z6634 u99 99),Z2827,Z2827⟩,(R Z4030 u115 115)⟩,⟨⟨(R u32 Z764 32),(R (R (R Z5408 u26 26) u115 115) u117 117),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1960,Z6098,Z1960,Z1960⟩,⟨(R u126 Z3195 126),Z6890,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4590⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4603 u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z780 u14 14),(R (R (R Z5413 u26 26) u117 117) u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1972,Z6112,Z1972,Z1972⟩,⟨(R u126 Z3202 126),Z6895,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4795 u26 26) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5551 u29 29),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z2188 u108 108),Z6314,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3488,(R (R Z7593 u28 28) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5206 u22 22) u26 26) u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),(R (R Z5776 u114 114) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2426,(R Z6480 u108 108),Z2426,Z2426⟩,Z3753⟩,⟨⟨Z573,(R Z5318 u26 26),Z573,Z573⟩,⟨(R u1 Z1672 1),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2834,(R Z6644 u99 99),Z2834,Z2834⟩,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4659 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z5454,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2012 71),Z6168,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,(R Z7097 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z306 7),(R Z4854 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R (R (R Z5582 u29 29) u117 117) u124 124),Z1105,Z1105⟩,⟨(R (R Z2240 u99 99) u108 108),Z6356,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3546,(R Z7758 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5231 u22 22) u29 29) u117 117),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1373,(R Z5795 u127 127),Z1373,Z1373⟩,⟨Z2459,(R Z6520 u108 108),Z2459,Z2459⟩,Z3789⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5363 u26 26),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u100 Z1749 100),Z5976,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6706,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4279 u26 26)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4706 u115 115) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R Z5479 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2058,Z6216,Z2058,Z2058⟩,⟨Z3375,(R Z7248 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z329 71),(R Z4874 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z5726 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,Z6398,Z2310,Z2310⟩,Z3641⟩,⟨⟨Z509,(R (R Z5276 u22 22) u127 127),Z509,Z509⟩,⟨(R u84 Z1434 84),(R (R Z5815 u120 120) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2503 u108 108),(R Z6558 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3854⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5379 u26 26) u120 120),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1871,Z6008,Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z6763,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4776 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5503 u117 117) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2119 121),(R Z6268 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R (R Z7449 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4895 u115 115) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z5755 u114 114),Z1182,Z1182⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6434 u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3708⟩,⟨⟨Z545,(R (R (R Z5299 u22 22) u114 114) u117 117),Z545,Z545⟩,⟨Z1590,(R (R Z5841 u114 114) u124 124),Z1590,Z1590⟩,⟨(R Z2634 u52 52),Z6600,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3885⟩,⟨⟨(R u71 Z736 71),(R (R Z5397 u26 26) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6056,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z3030 57),(R (R Z6865 u99 99) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4618 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u78 Z795 78),(R (R (R Z5417 u26 26) u124 124) u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨Z3231,Z6900,Z3231,Z3231⟩⟩,⟨⟨(R Z270 u22 22),Z4802,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5561 u29 29) u115 115),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2198,(R Z6322 u99 99),Z2198,Z2198⟩,⟨Z3498,(R (R Z7614 u99 99) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z422 65),(R Z5212 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1337 u94 94),(R (R Z5780 u115 115) u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2431,Z6492,Z2431,Z2431⟩,Z3759⟩,⟨⟨Z578,(R (R Z5323 u26 26) u117 117),Z578,Z578⟩,⟨(R u65 Z1694 65),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2839,Z6656,Z2839,Z2839⟩,(R Z4218 u22 22)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4674 u114 114) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z5460 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),Z6180,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,(R Z7169 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z311 7),(R Z4862 u114 114),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1121,(R (R (R Z5586 u29 29) u124 124) u127 127),Z1121,Z1121⟩,⟨Z2246,(R Z6364 u28 28),Z2246,Z2246⟩,⟨Z3560,(R (R Z7827 u99 99) u108 108),Z3560,Z3560⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z5264 u22 22) u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1384,(R Z5801 u127 127),Z1384,Z1384⟩,⟨(R (R Z2475 u46 46) u64 64),Z6532,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3806⟩,⟨⟨(R Z625 u29 29),(R (R Z5367 u26 26) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1779,Z5984,Z1779,Z1779⟩,⟨(R u57 Z2939 57),Z6735,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4297 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4719 u117 117) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R Z5485 u120 120),Z932,Z932⟩,⟨(R u100 Z2074 100),Z6224,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3382,(R Z7258 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4882 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5742 u114 114) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6408,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3647⟩,⟨⟨Z517,(R (R Z5283 u22 22) u124 124),Z517,Z517⟩,⟨Z1487,(R (R Z5825 u114 114) u120 120),Z1487,Z1487⟩,⟨Z2507,Z6570,Z2507,Z2507⟩,Z3861⟩,⟨⟨Z705,(R Z5383 u26 26),Z705,Z705⟩,⟨Z1888,(R Z6016 u108 108),Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R Z6786 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4390 u29 29)⟩⟩,⟨⟨⟨Z141,(R (R Z4781 u22 22) u120 120),Z141,Z141⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5508 u124 124) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2136,Z6282,Z2136,Z2136⟩,⟨Z3433,(R Z7485 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4901 u120 120) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z5759 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,Z3716⟩,⟨⟨Z550,(R (R (R Z5303 u22 22) u115 115) u117 117),Z550,Z550⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R (R Z5853 u114 114) u115 115) u117 117),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6612,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z3994 u29 29)⟩,⟨⟨(R u71 Z745 71),(R (R Z5401 u26 26) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,(R Z6064 u28 28),Z1931,Z1931⟩,⟨(R u121 Z3060 121),(R Z6880 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4635 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u96 96),(R Z5423 u29 29),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1987 7),Z6134,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6997 u28 28) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4809 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1054,(R (R Z5568 u29 29) u117 117),Z1054,Z1054⟩,⟨Z2212,Z6332,Z2212,Z2212⟩,⟨Z3505,Z7704,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5220 u22 22) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R Z5784 u117 117) u124 124),Z1341,Z1341⟩,⟨Z2440,Z6500,Z2440,Z2440⟩,Z3775⟩,⟨⟨Z589,(R (R Z5330 u26 26) u29 29),Z589,Z589⟩,⟨Z1712,Z5960,Z1712,Z1712⟩,⟨Z2849,(R Z6674 u108 108),Z2849,Z2849⟩,(R (R Z4246 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4686 u114 114) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R Z5468 u115 115),Z864,Z864⟩,⟨Z2038,Z6192,Z2038,Z2038⟩,⟨Z3351,(R Z7198 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z316 7),(R Z4866 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),(R Z5716 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2254,(R Z6374 u99 99),Z2254,Z2254⟩,Z3610⟩,⟨⟨(R u78 Z483 78),(R Z5268 u22 22),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1389,(R (R Z5806 u114 114) u127 127),Z1389,Z1389⟩,⟨Z2482,(R (R Z6542 u28 28) u99 99),Z2482,Z2482⟩,Z3824⟩,⟨⟨Z644,(R (R Z5371 u26 26) u124 124),Z644,Z644⟩,⟨(R Z1789 u36 36),(R Z5992 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6748,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4305 u26 26) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4730 u124 124) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R Z5490 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u57 Z2089 57),Z6244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,(R Z7289 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z337 7),(R Z4887 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R (R Z5746 u115 115) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,Z3663⟩,⟨⟨Z523,(R (R Z5289 u22 22) u120 120),Z523,Z523⟩,⟨(R Z1498 u94 94),(R (R Z5831 u115 115) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6578,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,Z3866⟩,⟨⟨(R u7 Z714 7),(R (R Z5388 u26 26) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1899,Z6028,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6805,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4407 u29 29) u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4785 u26 26) u29 29),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1007 84),(R (R Z5538 u29 29) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6296,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3445,(R Z7563 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5197 u22 22) u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5768 u114 114),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2405,(R Z6456 u28 28),Z2405,Z2405⟩,Z3729⟩,⟨⟨Z557,(R (R (R Z5307 u22 22) u117 117) u120 120),Z557,Z557⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R (R Z5857 u114 114) u117 117) u120 120),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6628,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩,Z4018⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5405 u26 26) u114 114) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1954,Z6084,Z1954,Z1954⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6887,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4585 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4650 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z819 1),(R (R Z5427 u29 29) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1995 7),Z6150,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,(R Z7049 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4821 u29 29) u115 115),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z5577 u29 29) u115 115) u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6348,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3521,(R (R Z7744 u28 28) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5227 u22 22) u29 29),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1364 u28 28),(R (R Z5788 u124 124) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2451 u127 127),Z6512,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3782⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5336 u26 26) u29 29) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1732,Z5968,Z1732,Z1732⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6690 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4274 u26 26)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4695 u115 115) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z5472 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z2053 u36 36),Z6200,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3357,(R Z7217 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z321 71),(R Z4870 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5720 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2263 u36 36),Z6384,(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3620⟩,⟨⟨Z490,(R (R Z5272 u22 22) u115 115),Z490,Z490⟩,⟨Z1393,(R (R Z5811 u117 117) u120 120),Z1393,Z1393⟩,⟨Z2495,(R Z6550 u28 28),Z2495,Z2495⟩,Z3829⟩,⟨⟨(R u78 Z683 78),(R Z5375 u26 26),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u100 Z1857 100),Z6000,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2952 121),(R Z6754 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4330⟩⟩,⟨⟨⟨Z87,(R (R Z4770 u22 22) u29 29),Z87,Z87⟩,⟨(R u84 Z948 84),(R (R Z5497 u114 114) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2102 57),(R Z6256 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3415,(R Z7413 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4891 u114 114) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R (R Z5750 u120 120) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2380 126),(R Z6424 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3690⟩,⟨⟨Z540,(R (R Z5294 u22 22) u117 117),Z540,Z540⟩,⟨(R u32 Z1559 32),(R (R Z5836 u120 120) u127 127),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6588 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u7 Z722 7),(R (R Z5393 u26 26) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1919 u69 69),Z6040,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z3020 57),(R Z6835 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4537 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4791 u26 26),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5546 u29 29) u115 115),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z2183 u108 108),Z6306,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3470,(R Z7589 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5201 u22 22) u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5772 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2413,(R Z6466 u99 99),Z2413,Z2413⟩,Z3738⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5311 u22 22) u120 120) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R (R Z5861 u114 114) u120 120) u127 127),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2830,(R Z6636 u99 99),Z2830,Z2830⟩,(R Z4031 u115 115)⟩,⟨⟨(R u32 Z768 32),(R (R (R Z5409 u26 26) u115 115) u120 120),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1963,Z6100,Z1963,Z1963⟩,⟨(R u126 Z3197 126),(R Z6891 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4607 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z785 78),(R (R (R Z5414 u26 26) u117 117) u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1974,Z6118,Z1974,Z1974⟩,⟨(R u126 Z3204 126),Z6896,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z247,(R (R Z4796 u26 26) u120 120),Z247,Z247⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5555 u29 29) u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2189,Z6316,Z2189,Z2189⟩,⟨Z3489,(R Z7594 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5207 u22 22) u26 26) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z5777 u114 114) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2427,Z6482,Z2427,Z2427⟩,Z3754⟩,⟨⟨Z574,(R Z5320 u26 26),Z574,Z574⟩,⟨(R u1 Z1674 1),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2836,(R Z6650 u99 99),Z2836,Z2836⟩,(R (R Z4189 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4662 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z5455,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2013 71),Z6172,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3324,(R (R Z7133 u28 28) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z308 7),(R Z4855 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,(R (R (R Z5583 u29 29) u117 117) u127 127),Z1108,Z1108⟩,⟨(R Z2241 u99 99),Z6358,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3547,(R (R Z7759 u28 28) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5232 u22 22) u29 29) u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1374,(R Z5796 u114 114),Z1374,Z1374⟩,⟨Z2461,Z6522,Z2461,Z2461⟩,Z3801⟩,⟨⟨(R Z621 u14 14),(R Z5364 u26 26),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u100 Z1751 100),Z5978,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6708,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4286 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4707 u115 115) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,(R Z5480 u127 127),Z907,Z907⟩,⟨(R u100 Z2061 100),(R Z6218 u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3376,(R (R Z7250 u28 28) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z330 71),(R Z4875 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5734 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6400,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3642⟩,⟨⟨Z512,(R Z5277 u22 22),Z512,Z512⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5816 u124 124) u127 127),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2504,(R Z6560 u28 28),Z2504,Z2504⟩,Z3858⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5380 u26 26) u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1876,Z6010,Z1876,Z1876⟩,⟨(R u121 Z2957 121),Z6764,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4777 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5504 u117 117) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u121 Z2121 121),Z6272,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3427,(R Z7464 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4896 u115 115) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1191 32),(R Z5756 u115 115),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u126 Z2391 126),(R Z6436 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3710⟩,⟨⟨Z546,(R (R (R Z5300 u22 22) u114 114) u120 120),Z546,Z546⟩,⟨Z1591,(R (R Z5842 u114 114) u127 127),Z1591,Z1591⟩,⟨(R Z2635 u52 52),(R Z6602 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3895⟩,⟨⟨(R u71 Z739 71),(R (R Z5398 u26 26) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R u57 Z3031 57),(R Z6866 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4619 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z797 78),(R Z5420 u29 29),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u7 Z1981 7),Z6128,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6916,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4803,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1046 u22 22),(R (R Z5562 u29 29) u117 117),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2204,(R Z6324 u99 99),Z2204,Z2204⟩,⟨Z3500,(R Z7627 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z424 65),(R Z5214 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R (R Z5781 u115 115) u124 124),Z1338,Z1338⟩,⟨Z2432,(R Z6494 u28 28),Z2432,Z2432⟩,Z3760⟩,⟨⟨Z580,(R (R Z5324 u26 26) u120 120),Z580,Z580⟩,⟨(R u65 Z1695 65),Z5954,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2842,(R Z6660 u108 108),Z2842,Z2842⟩,(R Z4221 u22 22)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4675 u114 114) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z5463 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2024 u99 99),Z6184,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3335,Z7189,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z312 7),(R Z4863 u115 115),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1123 u94 94),Z5708,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2248,Z6366,Z2248,Z2248⟩,⟨Z3572,(R (R Z7829 u99 99) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z5265 u22 22) u120 120),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1386,(R (R Z5802 u114 114) u115 115),Z1386,Z1386⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6534 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3808⟩,⟨⟨(R u78 Z628 78),(R (R Z5368 u26 26) u115 115),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1782,Z5986,Z1782,Z1782⟩,⟨(R u57 Z2940 57),(R Z6738 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4298 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4722 u120 120) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R Z5487 u127 127),Z935,Z935⟩,⟨(R Z2080 u120 120),Z6232,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3384,(R (R Z7274 u99 99) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z334,(R Z4883 u114 114),Z334,Z334⟩,⟨(R u71 Z1158 71),(R (R Z5743 u115 115) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2336,(R Z6410 u28 28),Z2336,Z2336⟩,Z3649⟩,⟨⟨Z518,(R (R Z5284 u22 22) u127 127),Z518,Z518⟩,⟨(R Z1495 u94 94),(R (R Z5827 u114 114) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2509 57),Z6572,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3862⟩,⟨⟨(R u7 Z707 7),(R (R Z5384 u26 26) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,Z6018,Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z6788,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4394 u29 29)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4782 u22 22) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5532 u29 29),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2138,Z6284,Z2138,Z2138⟩,⟨Z3437,(R Z7491 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4903 u124 124) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5760 u127 127),Z1235,Z1235⟩,⟨Z2402,Z6448,Z2402,Z2402⟩,Z3719⟩,⟨⟨Z551,(R (R (R Z5304 u22 22) u115 115) u120 120),Z551,Z551⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R (R Z5854 u114 114) u115 115) u120 120),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6614 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4005⟩,⟨⟨(R u71 Z746 71),(R (R Z5402 u26 26) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6884,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4578 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4642 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R Z5424 u29 29),Z811,Z811⟩,⟨(R u7 Z1990 7),Z6136,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R Z7033 u108 108),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4811 u124 124),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1060,(R (R Z5571 u29 29) u127 127),Z1060,Z1060⟩,⟨Z2213,(R Z6334 u108 108),Z2213,Z2213⟩,⟨Z3506,(R (R Z7734 u28 28) u99 99),Z3506,Z3506⟩⟩,⟨⟨Z436,(R (R Z5221 u22 22) u127 127),Z436,Z436⟩,⟨Z1358,(R (R Z5785 u117 117) u127 127),Z1358,Z1358⟩,⟨(R Z2448 u127 127),Z6502,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3776⟩,⟨⟨Z593,(R (R Z5331 u26 26) u29 29),Z593,Z593⟩,⟨Z1718,Z5962,Z1718,Z1718⟩,⟨(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),(R Z6676 u108 108),(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127)⟩,(R Z4254 u26 26)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4690 u114 114) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5469 u117 117),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2044,(R Z6194 u28 28),Z2044,Z2044⟩,⟨Z3352,Z7201,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z317 7),(R Z4867 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),Z5717,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2255,(R Z6376 u99 99),Z2255,Z2255⟩,Z3613⟩,⟨⟨(R u78 Z484 78),(R Z5269 u22 22),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1390,(R (R Z5807 u115 115) u117 117),Z1390,Z1390⟩,⟨Z2488,(R (R Z6544 u28 28) u99 99),Z2488,Z2488⟩,Z3826⟩,⟨⟨(R Z651 u69 69),(R (R Z5372 u26 26) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1790 u36 36),Z5994,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2949 121),Z6749,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4306 u26 26) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4731 u124 124) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R (R Z5494 u114 114) u115 115),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2095 57),Z6248,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3390,(R Z7322 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z338 7),(R Z4888 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R (R Z5747 u117 117) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2346,Z6418,Z2346,Z2346⟩,Z3672⟩,⟨⟨Z525,(R (R Z5290 u22 22) u124 124),Z525,Z525⟩,⟨Z1499,(R (R Z5832 u117 117) u120 120),Z1499,Z1499⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6580,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R u7 Z716 7),(R (R Z5389 u26 26) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,Z6030,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4414 u29 29) u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4788 u26 26),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),(R (R Z5539 u29 29) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6298,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5198 u22 22) u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R Z5769 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2407,Z6460,Z2407,Z2407⟩,Z3733⟩,⟨⟨Z559,(R (R (R Z5308 u22 22) u117 117) u124 124),Z559,Z559⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2825,(R Z6630 u99 99),Z2825,Z2825⟩,Z4022⟩,⟨⟨Z754,(R (R (R Z5406 u26 26) u114 114) u124 124),Z754,Z754⟩,⟨Z1956,(R Z6086 u108 108),Z1956,Z1956⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6888,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4586 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4654 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z5428 u29 29) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),Z6152,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3320,Z7050,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4822 u29 29) u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5578 u29 29) u115 115) u120 120),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6350,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3524,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R Z5228 u22 22) u29 29),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R Z1365 u28 28),(R Z5791 u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2452 u127 127),Z6514,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3784⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5337 u26 26) u29 29) u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1734 u36 36),Z5970,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z6692 u108 108),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,(R Z4275 u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4698 u115 115) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z895,Z5474,Z895,Z895⟩,⟨Z2054,Z6204,Z2054,Z2054⟩,⟨Z3359,(R Z7223 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z322 71),(R Z4871 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z5721 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2264 u36 36),(R Z6386 u108 108),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3632⟩,⟨⟨Z493,(R (R Z5273 u22 22) u117 117),Z493,Z493⟩,⟨(R u84 Z1422 84),(R (R Z5812 u117 117) u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2500,(R Z6552 u28 28),Z2500,Z2500⟩,Z3830⟩,⟨⟨(R u78 Z689 78),(R (R Z5376 u26 26) u114 114),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6002 u99 99),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2953 121),(R Z6757 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4773 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u115 115),(R (R Z5499 u115 115) u117 117),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u121 Z2112 121),Z6258,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3417,(R Z7419 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4892 u114 114) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R (R Z5751 u120 120) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6428,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3691⟩,⟨⟨Z541,(R (R Z5296 u22 22) u124 124),Z541,Z541⟩,⟨(R u32 Z1560 32),(R (R Z5837 u124 124) u127 127),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2630,Z6590,Z2630,Z2630⟩,Z3882⟩,⟨⟨(R u7 Z723 7),(R (R Z5394 u26 26) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6044,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z3021 57),(R Z6839 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4792 u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5547 u29 29) u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z2185 u108 108),Z6308,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3471,(R (R Z7590 u28 28) u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5202 u22 22) u26 26) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5773 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2422,(R Z6468 u99 99),Z2422,Z2422⟩,Z3739⟩,⟨⟨(R Z570 u28 28),(R (R (R Z5312 u22 22) u124 124) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1659,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1659,Z1659⟩,⟨Z2831,(R (R Z6638 u99 99) u108 108),Z2831,Z2831⟩,(R Z4038 u120 120)⟩,⟨⟨(R u32 Z775 32),(R (R (R Z5410 u26 26) u115 115) u124 124),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1966,Z6102,Z1966,Z1966⟩,⟨(R u126 Z3198 126),Z6892,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4610 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z788 78),(R (R (R Z5415 u26 26) u120 120) u124 124),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1975,Z6120,Z1975,Z1975⟩,⟨(R u126 Z3205 126),(R Z6897 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4797 u26 26) u124 124),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1017 84),(R (R Z5558 u29 29) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2194,Z6318,Z2194,Z2194⟩,⟨Z3491,(R Z7596 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5208 u22 22) u29 29),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R (R Z5778 u114 114) u127 127),Z1328,Z1328⟩,⟨Z2428,Z6484,Z2428,Z2428⟩,Z3756⟩,⟨⟨Z575,(R (R Z5321 u26 26) u114 114),Z575,Z575⟩,⟨(R u1 Z1675 1),(R (R (R Z5869 u117 117) u120 120) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2837,(R Z6652 u99 99),Z2837,Z2837⟩,(R (R Z4190 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4666 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z5456,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),Z6174,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3325,(R Z7155 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z309 7),Z4859,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R (R (R Z5584 u29 29) u120 120) u124 124),Z1114,Z1114⟩,⟨Z2243,Z6360,Z2243,Z2243⟩,⟨Z3550,(R (R Z7763 u28 28) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z476,(R (R (R Z5233 u22 22) u29 29) u124 124),Z476,Z476⟩,⟨Z1375,(R Z5798 u117 117),Z1375,Z1375⟩,⟨Z2463,Z6524,Z2463,Z2463⟩,Z3803⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5365 u26 26),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u100 Z1753 100),Z5980,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6713,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4294 u26 26) u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4714 u117 117) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u114 114),Z5481,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u100 Z2067 100),(R Z6220 u108 108),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3378,(R Z7251 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z331 71),Z4876,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5738 u114 114) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6404,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3644⟩,⟨⟨Z514,(R Z5278 u22 22),Z514,Z514⟩,⟨Z1484,(R Z5818 u115 115),Z1484,Z1484⟩,⟨(R Z2505 u108 108),(R Z6566 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3859⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5381 u26 26) u127 127),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1879,Z6012,Z1879,Z1879⟩,⟨(R u121 Z2959 121),Z6780,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4778 u22 22) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z5505 u117 117) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2123 121),Z6276,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3428,(R (R Z7470 u99 99) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4898 u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1202 32),(R Z5757 u117 117),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6438,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3712⟩,⟨⟨Z547,(R (R (R Z5301 u22 22) u114 114) u124 124),Z547,Z547⟩,⟨(R Z1600 u96 96),(R (R Z5850 u120 120) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2637 u52 52),(R Z6604 u99 99),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z3986 u26 26)⟩,⟨⟨(R u71 Z740 71),(R (R Z5399 u26 26) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1925,Z6060,Z1925,Z1925⟩,⟨(R u57 Z3033 57),(R Z6868 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4570 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4631 u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z799 78),(R Z5421 u29 29),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u7 Z1984 7),(R Z6130 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6961 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z287 78),Z4804,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5563 u29 29) u120 120),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2207,Z6326,Z2207,Z2207⟩,⟨Z3501,(R Z7629 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5216 u22 22) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u94 94),(R (R Z5782 u115 115) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2434,(R Z6496 u28 28),Z2434,Z2434⟩,Z3762⟩,⟨⟨Z583,(R (R Z5326 u26 26) u127 127),Z583,Z583⟩,⟨(R u65 Z1703 65),Z5956,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2843,Z6664,Z2843,Z2843⟩,(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4679 u114 114) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z856 65),Z5464,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,Z6188,Z2030,Z2030⟩,⟨Z3337,(R Z7192 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z314 7),(R Z4864 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),(R Z5713 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2249,Z6368,Z2249,Z2249⟩,Z3575⟩,⟨⟨Z481,(R (R Z5266 u22 22) u124 124),Z481,Z481⟩,⟨Z1387,(R (R Z5804 u114 114) u120 120),Z1387,Z1387⟩,⟨(R Z2479 u64 64),(R Z6536 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3821⟩,⟨⟨(R u78 Z631 78),(R (R Z5369 u26 26) u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1787 u36 36),Z5988,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2945 57),(R Z6744 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4299 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4726 u120 120) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z5488 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨Z3385,(R Z7277 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z335 7),(R Z4884 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R (R Z5744 u115 115) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2342,(R Z6412 u28 28),Z2342,Z2342⟩,Z3651⟩,⟨⟨Z519,(R (R Z5286 u22 22) u114 114),Z519,Z519⟩,⟨(R Z1496 u94 94),(R (R Z5828 u115 115) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2512 57),(R Z6574 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3863⟩,⟨⟨(R u7 Z710 7),(R (R Z5386 u26 26) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1894,Z6020,Z1894,Z1894⟩,⟨(R u121 Z2963 121),(R Z6789 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4402 u29 29) u115 115)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4783 u22 22) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5534 u29 29),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2151,Z6292,Z2151,Z2151⟩,⟨Z3441,Z7538,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5193 u22 22) u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1250 57),Z5761,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2403,Z6452,Z2403,Z2403⟩,Z3725⟩,⟨⟨Z553,(R (R (R Z5305 u22 22) u115 115) u124 124),Z553,Z553⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5855 u114 114) u115 115) u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6616 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4010⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5403 u26 26) u114 114) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6076 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6885,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4579 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4646 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z5425 u29 29) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R Z6144 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,Z7040,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z293 78),(R Z4812 u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1070 u69 69),(R (R (R Z5573 u29 29) u114 114) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2228,(R Z6336 u108 108),Z2228,Z2228⟩,⟨Z3517,(R (R Z7737 u28 28) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z440,(R (R Z5225 u22 22) u29 29),Z440,Z440⟩,⟨Z1361,(R (R Z5786 u120 120) u124 124),Z1361,Z1361⟩,⟨Z2449,(R Z6506 u99 99),Z2449,Z2449⟩,Z3778⟩,⟨⟨(R Z594 u108 108),(R (R Z5333 u26 26) u29 29),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1720,Z5964,Z1720,Z1720⟩,⟨(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),Z6680,(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127)⟩,(R Z4269 u26 26)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4691 u114 114) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5470 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2046,(R Z6196 u28 28),Z2046,Z2046⟩,⟨Z3353,(R Z7211 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z319 71),Z4868,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z5718,Z1129,Z1129⟩,⟨Z2258,Z6380,Z2258,Z2258⟩,Z3616⟩,⟨⟨(R u78 Z485 78),(R Z5270 u22 22),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1391,(R (R Z5809 u115 115) u124 124),Z1391,Z1391⟩,⟨Z2489,(R Z6546 u28 28),Z2489,Z2489⟩,Z3827⟩,⟨⟨(R u78 Z679 78),(R Z5373 u26 26),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1791,Z5996,Z1791,Z1791⟩,⟨(R u121 Z2950 121),Z6751,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4307 u26 26) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4768 u22 22) u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R (R Z5495 u114 114) u117 117),Z943,Z943⟩,⟨(R u57 Z2097 57),Z6252,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3412,(R (R Z7358 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4889 u114 114) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R (R Z5748 u117 117) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2347,Z6420,Z2347,Z2347⟩,Z3675⟩,⟨⟨Z529,(R (R Z5291 u22 22) u127 127),Z529,Z529⟩,⟨Z1553,(R (R Z5834 u117 117) u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6584,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u7 Z719 7),(R Z5390 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1908,Z6032,Z1908,Z1908⟩,⟨Z3018,(R Z6814 u108 108),Z3018,Z3018⟩,(R (R Z4418 u29 29) u127 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4789 u26 26),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5541 u29 29) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6300,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3447,(R Z7578 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z386,(R (R Z5199 u22 22) u26 26),Z386,Z386⟩,⟨(R u121 Z1268 121),(R Z5770 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2409,Z6462,Z2409,Z2409⟩,Z3735⟩,⟨⟨Z561,(R (R (R Z5309 u22 22) u117 117) u127 127),Z561,Z561⟩,⟨(R u32 Z1614 32),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2826,(R Z6632 u99 99),Z2826,Z2826⟩,(R Z4026 u114 114)⟩,⟨⟨Z758,(R (R (R Z5407 u26 26) u114 114) u127 127),Z758,Z758⟩,⟨Z1957,Z6092,Z1957,Z1957⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6889,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4587 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4655 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R Z5429 u29 29) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1997 7),Z6160,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,Z7052,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4825 u29 29) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5580 u29 29) u115 115) u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2238 u108 108),Z6352,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3525,(R (R Z7753 u28 28) u99 99),Z3525,Z3525⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R (R Z5229 u22 22) u29 29) u114 114),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1370,(R Z5792 u117 117),Z1370,Z1370⟩,⟨(R Z2453 u127 127),Z6516,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3786⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5338 u26 26) u29 29) u124 124),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u100 Z1739 100),Z5972,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z6698 u108 108),(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩,(R Z4277 u26 26)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4702 u115 115) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R Z5475 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z2055 u36 36),(R Z6208 u99 99),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3372,Z7226,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z327 71),(R Z4872 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5722 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2267 u36 36),Z6390,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3633⟩,⟨⟨Z499,(R (R Z5274 u22 22) u120 120),Z499,Z499⟩,⟨Z1423,(R (R Z5813 u117 117) u127 127),Z1423,Z1423⟩,⟨(R Z2501 u108 108),(R (R Z6554 u28 28) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3833⟩,⟨⟨(R u78 Z693 78),(R (R Z5377 u26 26) u115 115),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z6004 u99 99),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2954 121),(R Z6760 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4338⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4774 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5501 u115 115) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2115 121),Z6260,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,Z7441,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4893 u114 114) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R (R Z5752 u124 124) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2386 126),Z6430,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3696⟩,⟨⟨Z543,(R (R Z5297 u22 22) u127 127),Z543,Z543⟩,⟨(R u32 Z1563 32),(R (R Z5838 u114 114) u115 115),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2632,Z6592,Z2632,Z2632⟩,Z3883⟩,⟨⟨(R u7 Z725 7),(R (R Z5395 u26 26) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6048,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z3022 57),(R (R Z6844 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4542 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4793 u26 26) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5548 u29 29) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2186 u108 108),(R Z6310 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3472,(R Z7591 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5204 u22 22) u26 26) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5774 u114 114) u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2423,Z6472,Z2423,Z2423⟩,Z3750⟩,⟨⟨(R Z571 u28 28),(R Z5316 u26 26),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u1 Z1663 1),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2832,(R (R Z6640 u99 99) u108 108),Z2832,Z2832⟩,(R Z4042 u124 124)⟩,⟨⟨(R u32 Z777 32),(R (R (R Z5411 u26 26) u115 115) u127 127),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1969,Z6104,Z1969,Z1969⟩,⟨(R u126 Z3200 126),Z6893,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4598 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34369 ok34369)
