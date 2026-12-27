import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s25361 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8486457120597125791768) (lf 90117) (lf 90117)) (node (lf 12349472934) (lf 131948912050234) (lf 12349472934) (lf 12349472934)) (node (lf 52232641470535) (lf 1103512762401538096) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 999910180299456586) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 9961593105863934033926) (lf 1080949679992602652) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1098977826827436180) (lf 1144031961552699456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909938767) (lf 882802288551657480) (lf 52232909938767) (lf 52232909938767)) (lf 3162395)) (node (node (lf 118209782145171) (lf 9150593961442522431532) (lf 118209782145171) (lf 118209782145171)) (node (lf 6644342851) (lf 9372062999808240975958) (lf 6644342851) (lf 6644342851)) (node (lf 108203214782563847118798918) (lf 855765300040679444) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829)) (node (node (lf 35736342700049) (lf 8486511179185817124916) (lf 35736342700049) (lf 35736342700049)) (node (lf 1495239061920104460) (lf 1103486372243030036) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507191877809) (lf 7010528450110397169700) (lf 132507191877809) (lf 132507191877809)) (lf 981884780365135883))) (node (node (node (lf 1597603) (lf 8855464059666025971736) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 1117009263874179130) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577650839) (lf 134703328591940) (lf 16577650839) (lf 16577650839)) (lf 1148553160883421374)) (node (node (lf 10134659219) (lf 8855464061865049227292) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1080990361923141696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556703776) (lf 5903624713299868942348) (lf 193520556703776) (lf 193520556703776)) (lf 3260711)) (node (node (lf 12416393365) (lf 8412535051706494795828) (lf 12416393365) (lf 12416393365)) (node (lf 11953868503918561476612) (lf 9371972933313251541088) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129454243941) (lf 7674638250666331865110) (lf 62129454243941) (lf 62129454243941)) (lf 3490145)) (node (node (lf 11208532131) (lf 1026920777309962294) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 134700241584150) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 828755801064947750) (lf 2007219) (lf 2007219)) (lf 7895909108658213191704))) (node (node (node (lf 11074183301) (lf 810733698726395932) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1144037459110920250) (lf 7449468967) (lf 7449468967)) (node (lf 2039961) (lf 101165002031112) (lf 2039961) (lf 2039961)) (lf 3449251)) (node (node (lf 86321931657363) (lf 819749694476828716) (lf 86321931657363) (lf 86321931657363)) (node (lf 483373) (lf 8855473095452583051340) (lf 483373) (lf 483373)) (node (lf 6913040483) (lf 6493929530858903093260) (lf 6913040483) (lf 6913040483)) (lf 3408183)) (node (node (lf 2214830107) (lf 918833285130879028) (lf 2214830107) (lf 2214830107)) (node (lf 8412670172895966150788) (lf 134700106678280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974509) (lf 7453250302382673575962) (lf 1974509) (lf 1974509)) (lf 3342703)) (node (node (lf 15369281699) (lf 9371864823832450269238) (lf 15369281699) (lf 15369281699)) (node (lf 15101206733) (lf 1103503965234642976) (lf 15101206733) (lf 15101206733)) (node (lf 8121147447) (lf 8191264189316566958122) (lf 8121147447) (lf 8121147447)) (lf 8855247886883911794712))) (node (node (node (lf 614411) (lf 918820090991296540) (lf 614411) (lf 614411)) (node (lf 3691405347) (lf 1080976068271767616) (lf 3691405347) (lf 3691405347)) (node (lf 15101305051) (lf 882793492458504200) (lf 15101305051) (lf 15101305051)) (lf 3162383)) (node (node (lf 7822230220957885309074) (lf 954857684640202796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 69823216672815) (lf 8265123247394833252438) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603338648727339076) (lf 101164465848332) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3342661)) (node (node (lf 990879889489035404) (lf 8412670159695316156468) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13960265924) (lf 134706147213320) (lf 13960265924) (lf 13960265924)) (node (lf 16175194343) (lf 7010555469509138186272) (lf 16175194343) (lf 16175194343)) (lf 3539321)) (node (node (lf 10846928735012479320070) (lf 8486529194683838267446) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430134419) (lf 1103490771497566246) (lf 14430134419) (lf 14430134419)) (node (lf 9372063017957162926262) (lf 891817192172601406) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 918817891968090136)))) (node (node (node (node (lf 155659) (lf 8265105198911463276568) (lf 155659) (lf 155659)) (node (lf 10994466657705893576714) (lf 981896874993221690) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 65427317907479) (lf 134703731900490) (lf 65427317907479) (lf 65427317907479)) (node (lf 1720444884026638398) (lf 122058139566174) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5435957261) (lf 8486457122796149047324) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1080983764853276736) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862875) (lf 107764488110088) (lf 140202833862875) (lf 140202833862875)) (lf 3293467)) (node (node (lf 18143619768341) (lf 9150611975841031946284) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 9371954915616207143002) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 6272631657866327261206) (lf 131407143526599) (lf 131407143526599)) (lf 3359063)) (node (node (lf 10625756950164750401552) (lf 9150611980239078457396) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 114912724082829) (lf 134700107366420) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153054011731837104) (lf 7674638258362913259556) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 119852807700491))) (node (node (node (lf 1409359877) (lf 9150666008041444212760) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 1026938369496236090) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761493) (lf 1103512763877933126) (lf 1761493) (lf 1761493)) (lf 17249018097)) (node (node (lf 12013723795) (lf 9150666010240467468316) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974297) (lf 1144046255204073536) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321377) (lf 6493920523659648335884) (lf 15101321377) (lf 15101321377)) (lf 3195179)) (node (node (lf 50031738724379) (lf 9371765743541136310324) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758931139) (lf 9372026976508780085344) (lf 13758931139) (lf 13758931139)) (node (lf 1621357445551800420) (lf 936849887629803542) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3457381)) (node (node (lf 11476983971) (lf 1144014369366425654) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 1103503964831989786) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795)) (lf 8855139800492854706200))) (node (node (node (lf 73735) (lf 8264952078723155656732) (lf 73735) (lf 73735)) (node (lf 62126769446957) (lf 1144039658134208570) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909840411) (lf 792716001010696200) (lf 52232909840411) (lf 52232909840411)) (lf 3383707)) (node (node (lf 117110136283283) (lf 94562295431212) (lf 117110136283283) (lf 117110136283283)) (node (lf 532509) (lf 8265105231896812109908) (lf 532509) (lf 532509)) (node (lf 15504023779) (lf 7674521151578461880332) (lf 15504023779) (lf 15504023779)) (lf 3440955)) (node (node (lf 88521223397525) (lf 1008905279020466228) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027664488512300269574) (lf 134701180551176) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177957) (lf 882806692369694746) (lf 16175177957) (lf 16175177957)) (lf 3482023)) (node (node (lf 12148121765) (lf 9371900852629469298742) (lf 12148121765) (lf 12148121765)) (node (lf 1728595) (lf 1103475378200330276) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 101166881767472) (lf 7986798679) (lf 7986798679)) (lf 7527091320773662916632))) (node (node (node (lf 81000834017446539126980612) (lf 1026906483658801180) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 981901273039798336) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 792723697592205320) (lf 15101305045) (lf 15101305045)) (lf 3293455)) (node (node (lf 1237015) (lf 1026915279751872556) (lf 1237015) (lf 1237015)) (node (lf 11732696719070832541742) (lf 8412724221582542372950) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1099008066820260036) (lf 828744804740546580) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260743)) (node (node (lf 1826977) (lf 9371900851529957670964) (lf 1826977) (lf 1826977)) (node (lf 12175256455500754599946) (lf 1103475376589717516) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139654084813030) (lf 855785095008075808) (lf 139654084813030) (lf 139654084813030)) (lf 3359103)) (node (node (lf 12282290339) (lf 8855473083357955145782) (lf 12282290339) (lf 12282290339)) (node (lf 1744981) (lf 1103512761730449446) (lf 1744981) (lf 1744981)) (node (lf 25233924214) (lf 104465953521726) (lf 25233924214) (lf 25233924214)) (lf 1008889885857677336)))) (node (node (node (node (lf 548883) (lf 9371909843336049639448) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 1080976068271767610) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248573974) (lf 134706147819630) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304358887647) (lf 882809987549134910) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288604689) (lf 8412679153700431380508) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 1035951066443415616) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070935) (lf 122058139484168) (lf 14967070935) (lf 14967070935)) (lf 3277089)) (node (node (lf 1261025489527685140) (lf 9150666019036560490540) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15235342531) (lf 9371972930014716657754) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 7453223278585886048278) (lf 131407143297191) (lf 131407143297191)) (lf 3359067)) (node (node (lf 123705863938201) (lf 9150666023434607001652) (lf 123705863938201) (lf 123705863938201)) (node (lf 121510062301325) (lf 1103473178237517846) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 7674701308757696561188) (lf 974931) (lf 974931)) (lf 126450682822667))) (node (node (node (lf 2483134469) (lf 774704902110019612) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1144031961552699450) (lf 3288719403) (lf 3288719403)) (node (lf 1761433) (lf 134704133898320) (lf 1761433) (lf 1761433)) (lf 3162371)) (node (node (lf 1220629) (lf 810742495222071340) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 9371909871923351961676) (lf 12416622745) (lf 12416622745)) (node (lf 15101304993) (lf 7305577262904345001996) (lf 15101304993) (lf 15101304993)) (lf 3178801)) (node (node (lf 10404369013426299748362) (lf 963869282075623476) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 14295867589) (lf 9371981942711529554020) (lf 14295867589) (lf 14295867589)) (node (lf 16040878251) (lf 7453367393773962166294) (lf 16040878251) (lf 16040878251)) (lf 3424615)) (node (node (lf 15235113123) (lf 981884780365217846) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 1103475377931894816) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 999900283486847014) (lf 2040053) (lf 2040053)) (lf 774702703086764056))) (node (node (node (lf 9739988966106397196292) (lf 9150395794262824747036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124835161333678096) (lf 1117024657037197370) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610379350219) (lf 82470351585288) (lf 122610379350219) (lf 122610379350219)) (lf 3260681)) (node (node (lf 99516071190661) (lf 981879282807029804) (lf 99516071190661) (lf 99516071190661)) (node (lf 11658630516849915559964) (lf 9371954912317672259668) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1892579) (lf 6494019602851450667020) (lf 1892579) (lf 1892579)) (lf 3277119)) (node (node (lf 88521223348365) (lf 1116991671687970868) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430036163) (lf 16443179016) (lf 14430036163) (lf 14430036163)) (node (lf 15906676909) (lf 7010501426313609642016) (lf 15906676909) (lf 15906676909)) (lf 3506547)) (node (node (lf 15369412773) (lf 9150548930943806783542) (lf 15369412773) (lf 15369412773)) (node (lf 5704933395) (lf 1103489671851704356) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 855780693203468336) (lf 16712130791) (lf 16712130791)) (lf 9371765728147973521432))) (node (node (node (lf 112711552835717) (lf 1144000075715264540) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387137825643986964) (lf 1080980466318344256) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832803997) (lf 936838887815544840) (lf 14832803997) (lf 14832803997)) (lf 3162391)) (node (node (lf 10256632912558071889926) (lf 1144008871808335916) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362592289) (lf 8486529212276024311894) (lf 4362592289) (lf 4362592289)) (node (lf 1099008066820014244) (lf 7010483405318030360596) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195211)) (node (node (lf 1564823) (lf 8486466143189543338036) (lf 1564823) (lf 1564823)) (node (lf 14698504387) (lf 1103496267310956556) (lf 14698504387) (lf 14698504387)) (node (lf 62129856716849) (lf 101165808025632) (lf 62129856716849) (lf 62129856716849)) (lf 3473791)) (node (node (lf 11879637157) (lf 9372062982216054931510) (lf 11879637157) (lf 11879637157)) (node (lf 1531270608053633044) (lf 134702523875376) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105589) (lf 999906881764573252) (lf 2105589) (lf 2105589)) (lf 1116976278525181976)))) (node (node (node (node (lf 1335429) (lf 8486511163792654336024) (lf 1335429) (lf 1335429)) (node (lf 3288703013) (lf 1008922871206674490) (lf 3288703013) (lf 3288703013)) (node (lf 14967038151) (lf 1103503967247908926) (lf 14967038151) (lf 14967038151)) (node (lf 1153061708850118878) (lf 999903577860980798) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1543675923) (lf 8855446047466539712540) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 1035953265466703936) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 999903577189629960) (lf 1843297) (lf 1843297)) (lf 3309861)) (node (node (lf 101715094462613) (lf 819754092523339828) (lf 101715094462613) (lf 101715094462613)) (node (lf 1613893) (lf 9372063002007264231514) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 7453250300183650320406) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3318163)) (node (node (lf 2885984291) (lf 954863182198292534) (lf 2885984291) (lf 2885984291)) (node (lf 8707800064226900869260) (lf 1103486372377247766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1666396739890462770) (lf 7674728330355460833316) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 6641530511643681980440))) (node (node (node (lf 4630814725) (lf 8855211860285916020764) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1144034160575987770) (lf 3154468903) (lf 3154468903)) (node (lf 1745049) (lf 666609712007053320) (lf 1745049) (lf 1745049)) (lf 3260675)) (node (node (lf 46732801187861) (lf 8486313016404165951532) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 9371954907919625748556) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821409) (lf 666609717644263436) (lf 17248821409) (lf 17248821409)) (lf 3391797)) (node (node (lf 119857237680274) (lf 1035926877187293236) (lf 119857237680274) (lf 119857237680274)) (node (lf 14295801989) (lf 9372026979807314968678) (lf 14295801989) (lf 14295801989)) (node (lf 130857723248810) (lf 8781587010278994346006) (lf 130857723248810) (lf 130857723248810)) (lf 3309929)) (node (node (lf 10773132750418740527108) (lf 1080963973643763766) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 53331750395921) (lf 1103489671583268896) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 7674638261661448142890) (lf 2023543) (lf 2023543)) (lf 7527082313574408159256))) (node (node (node (lf 1188963496839159814) (lf 7822239228152575868956) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1466419) (lf 981896874993221696) (lf 1466419) (lf 1466419)) (node (lf 999920078253867210) (lf 936833390257324040) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195149)) (node (node (lf 117110136348821) (lf 1080958476085575724) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823350956091) (lf 9371972926716181774420) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859747) (lf 855785093665898508) (lf 1859747) (lf 1859747)) (lf 3547567)) (node (node (lf 720662262378037388) (lf 9150503893848021368884) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14027382981) (lf 134703730999304) (lf 14027382981) (lf 14027382981)) (node (lf 69826438291535) (lf 828755800662294560) (lf 69826438291535) (lf 69826438291535)) (lf 3424633)) (node (node (lf 125906229436549) (lf 9150566945342316298294) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295916739) (lf 1103478676869480486) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 8191264192615101841456) (lf 17114783927) (lf 17114783927)) (lf 981868287690752024))) (node (node (node (lf 112161729912964) (lf 981870486714056732) (lf 112161729912964) (lf 112161729912964)) (node (lf 101716973625493) (lf 1008923970718318656) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690034775) (lf 909820588183601160) (lf 53332690034775) (lf 53332690034775)) (lf 3293463)) (node (node (lf 100615582834835) (lf 8043744281021662281772) (lf 100615582834835) (lf 100615582834835)) (node (lf 1597507) (lf 8855473100950141190230) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 936849887495585812) (lf 57731273252903) (lf 57731273252903)) (lf 3211601)) (node (node (lf 1318945) (lf 8265123228703135580212) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 1103472078591655956) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792661942320) (lf 8191210140623480274976) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 94562295316491)) (node (node (lf 101166882275492) (lf 119852807749690) (lf 101166882275492) (lf 101166882275492)) (node (lf 14832803989) (lf 1103492971191943216) (lf 14832803989) (lf 14832803989)) (node (lf 2007261) (lf 999907981276201030) (lf 2007261) (lf 2007261)) (lf 9150503878454858579992))))) (node (node (node (node (node (lf 155653) (lf 8855392002071987912728) (lf 155653) (lf 155653)) (node (lf 12349472932) (lf 136347495432250) (lf 12349472932) (lf 12349472932)) (node (lf 47834326425623) (lf 134702926594110) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640414) (lf 999913478834339920) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1140957193) (lf 1116978477548437532) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296204436) (lf 1008926169741606976) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825364451415) (lf 909823886718533640) (lf 69825364451415) (lf 69825364451415)) (lf 3195163)) (node (node (lf 14429905047) (lf 9371954890327439704108) (lf 14429905047) (lf 14429905047)) (node (lf 5033746499) (lf 8412724223781565628506) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 828750302432985110) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597)) (node (node (lf 53328528744465) (lf 9371954894725486215220) (lf 53328528744465) (lf 53328528744465)) (node (lf 1495237412451287052) (lf 1103490770289606676) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507057660081) (lf 7453250307880231714852) (lf 132507057660081) (lf 132507057660081)) (lf 4295442439))) (node (node (node (lf 106663500726404) (lf 9150611964845915668504) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318390243469) (lf 1144030862041055290) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211661586583) (lf 1103496271203270726) (lf 118211661586583) (lf 118211661586583)) (lf 17249067257)) (node (node (lf 10403094675) (lf 9150611967044938924060) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1117019159478976576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025212113) (lf 6051198665889813790732) (lf 123710025212113) (lf 123710025212113)) (lf 3309863)) (node (node (lf 12416458905) (lf 8486322028001467220020) (lf 12416458905) (lf 12416458905)) (node (lf 11953940561512599404548) (lf 9150621011627589025888) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500755045) (lf 855785094336987158) (lf 66527500755045) (lf 66527500755045)) (lf 3514795)) (node (node (lf 11476967587) (lf 1035927976698921014) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 1103512760656707606) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 765703203097755686) (lf 2023651) (lf 2023651)) (lf 8264843990133075312664))) (node (node (node (lf 13221666949) (lf 810733699129049116) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 1035953265466703930) (lf 7449600047) (lf 7449600047)) (node (lf 1117015867253227672) (lf 81370839941128) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3482023)) (node (node (lf 99516071190675) (lf 7822239236948668891180) (lf 99516071190675) (lf 99516071190675)) (node (lf 483357) (lf 9150621000632472748108) (lf 483357) (lf 483357)) (node (lf 6778806339) (lf 7231799293808627335180) (lf 6778806339) (lf 6778806339)) (lf 3424567)) (node (node (lf 18143888187405) (lf 954862082686713908) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 134700240912392) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 765696606027989018) (lf 1941733) (lf 1941733)) (lf 3375473)) (node (node (lf 99517413499043) (lf 8412670160794827784246) (lf 99517413499043) (lf 99517413499043)) (node (lf 16174948557) (lf 134700912672800) (lf 16174948557) (lf 16174948557)) (node (lf 8523800679) (lf 8191291210914331230250) (lf 8523800679) (lf 8523800679)) (lf 9371756720948718764056))) (node (node (node (lf 1155085) (lf 954848888547131420) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 1117004865827602496) (lf 12282405043) (lf 12282405043)) (node (lf 14832853205) (lf 936836688792256520) (lf 14832853205) (lf 14832853205)) (lf 3211535)) (node (node (lf 7822230218758660702340) (lf 963864884029161516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11732417495893935570990) (lf 8412697199984778100822) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1603338648727339044) (lf 8191210129628363997196) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3162439)) (node (node (lf 1319067) (lf 8486457135990288580660) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 1103464381473275916) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 7453277327278972731424) (lf 17114734831) (lf 17114734831)) (lf 3187075)) (node (node (lf 10847144907794593103878) (lf 8855464076158700388406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569923) (lf 1103496269055787046) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 909831590682116158) (lf 2039929) (lf 2039929)) (lf 954846689523925016)))) (node (node (node (node (lf 286731) (lf 8412679151501408124952) (lf 286731) (lf 286731)) (node (lf 10994520702000933650442) (lf 1008918473160097850) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104422856248672326) (lf 134704134553680) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304358953199) (lf 1071978769453793374) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214731785) (lf 8855392004271011168284) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 1117012562409111616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321435) (lf 108863999754248) (lf 15101321435) (lf 15101321435)) (lf 3178785)) (node (node (lf 13745439023113) (lf 9371972904725949218860) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 8486529214475047567450) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 6493992586751244533782) (lf 127008828350631) (lf 127008828350631)) (lf 3408215)) (node (node (lf 10625756967207516176400) (lf 9371972909123995729972) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 112713566560397) (lf 1103512760522489876) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085498367919390896) (lf 855785095276511268) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 126450682773515))) (node (node (node (lf 2483101701) (lf 6641602571436743295004) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907596) (lf 1035945568885194810) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1843415) (lf 1103496271471706186) (lf 1843415) (lf 1843415)) (lf 17249018081)) (node (node (lf 14161207443) (lf 9372062967922403770396) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 1144050653250650176) (lf 136901614297269) (lf 136901614297269)) (node (lf 141302345490641) (lf 828743704692031500) (lf 141302345490641) (lf 141302345490641)) (lf 3244331)) (node (node (lf 10404224881745549475850) (lf 98960341942324) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14295802051) (lf 9372063005305799114848) (lf 14295802051) (lf 14295802051)) (node (lf 1621361843598311524) (lf 999900282413105174) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506533)) (node (node (lf 12013854883) (lf 918834384642506806) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 134700510019610) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763)) (lf 9150287705672744402968))) (node (node (node (lf 188423) (lf 8412526031313100505116) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 1080990361923141690) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558297154224275530) (lf 101165136265224) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178761)) (node (node (lf 86321931657349) (lf 918828887084318764) (lf 86321931657349) (lf 86321931657349)) (node (lf 434221) (lf 9150548947436481200212) (lf 434221) (lf 434221)) (node (lf 1876195) (lf 828750301761896460) (lf 1876195) (lf 1876195)) (lf 3178813)) (node (node (lf 88521223397517) (lf 1026919677798383668) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736546106338197510) (lf 134701314785288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177933) (lf 936849887898239002) (lf 16175177933) (lf 16175177933)) (lf 3359091)) (node (node (lf 11611185285) (lf 8412679167994082541622) (lf 11611185285) (lf 11611185285)) (node (lf 5839167571) (lf 1103478676735262756) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7231979457584931782704) (lf 7986798647) (lf 7986798647)) (lf 7822239225953552613400))) (node (node (node (lf 81000834017453136196747268) (lf 1035913683047759900) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 1008922871206674496) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 101166075904008) (lf 15101305037) (lf 15101305037)) (lf 3326223)) (node (node (lf 30238247673875) (lf 1035922479140831276) (lf 30238247673875) (lf 30238247673875)) (node (lf 17114325175) (lf 8855446079352376918102) (lf 17114325175) (lf 17114325175)) (node (lf 1099008066820260004) (lf 7674521155976508391444) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293511)) (node (node (lf 1269911) (lf 8043744285419708792884) (lf 1269911) (lf 1269911)) (node (lf 120410282221763) (lf 1103478675124649996) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 882806692772347936) (lf 1974385) (lf 1974385)) (lf 3383707)) (node (node (lf 15503515811) (lf 9371981917422762115126) (lf 15503515811) (lf 15503515811)) (node (lf 46734814781461) (lf 1103478677137915946) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924200) (lf 1071961177267748926) (lf 25233924200) (lf 25233924200)) (lf 1026904284635594776)))) (node (node (node (node (lf 548899) (lf 8265123213309972791320) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 1117004865827602490) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038389123694614) (lf 1103489673596534846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310388959) (lf 8781532989073698357310) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5436088337) (lf 9150548916650155622428) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 1080987063388209216) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587355) (lf 12348882952) (lf 17114587355) (lf 17114587355)) (lf 3326241)) (node (node (lf 1261021641035644936) (lf 9372026947921477763116) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14161633475) (lf 9150621008329054142554) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 828753600967917590) (lf 135805189808295) (lf 135805189808295)) (lf 3391835)) (node (node (lf 123156108116120) (lf 9372026952319524274228) (lf 123156108116120) (lf 123156108116120)) (node (lf 130306155323533) (lf 1103475377260806166) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 855774096133701668) (lf 811091) (lf 811091)) (lf 139646432968711))) (node (node (node (lf 4630618117) (lf 7527046286976412385308) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1008926169741606970) (lf 3288719399) (lf 3288719399)) (node (lf 1843413) (lf 1103512764549021776) (lf 1843413) (lf 1843413)) (lf 3187075)) (node (node (lf 29139004497941) (lf 7896017206044386557996) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 8486484170782192386124) (lf 16711622837) (lf 16711622837)) (node (lf 123709890896033) (lf 7453151215494289850380) (lf 123709890896033) (lf 123709890896033)) (lf 3211569)) (node (node (lf 10537361555) (lf 981883680853540916) (lf 10537361555) (lf 10537361555)) (node (lf 15369609413) (lf 9150666049822886068324) (lf 15369609413) (lf 15369609413)) (node (lf 16040681643) (lf 7674728322658879438870) (lf 16040681643) (lf 16040681643)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 1008906378532094006) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712209) (lf 1103478676466827296) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 101166210678822) (lf 2007269) (lf 2007269)) (lf 6715425574329711493144))) (node (node (node (lf 9739988966106397196292) (lf 9371756723147742019612) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124835161333661712) (lf 1144046255204073530) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122610245066955) (lf 792718200033984520) (lf 122610245066955) (lf 122610245066955)) (lf 3293449)) (node (node (lf 117110136316053) (lf 1008900880973905964) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 8486529211176512684116) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 7010528436916257636364) (lf 15504007363) (lf 15504007363)) (lf 3309887)) (node (node (lf 121506840682645) (lf 1144013269854847028) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503777987) (lf 134702925594632) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 7453223284083444187168) (lf 15906480301) (lf 15906480301)) (lf 3252619)) (node (node (lf 15369281669) (lf 9371909859828724056118) (lf 15369281669) (lf 15369281669)) (node (lf 6107619411) (lf 1103496268921569316) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 7453367408067613327408) (lf 16712130743) (lf 16712130743)) (lf 83567179153432))) (node (node (node (lf 112711552966797) (lf 918820090991345692) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 1117009263874179136) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832738461) (lf 999889283538255880) (lf 14832738461) (lf 14832738461)) (lf 3211543)) (node (node (lf 10256777027746147745798) (lf 7896161321232462676012) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35738356162593) (lf 8855464093750886432854) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 720657311219318804) (lf 1892455) (lf 1892455)) (lf 3244363)) (node (node (lf 1826967) (lf 8855401024664405458996) (lf 1826967) (lf 1826967)) (node (lf 119860459299010) (lf 134699570495500) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129454063665) (lf 1071957877122252832) (lf 62129454063665) (lf 62129454063665)) (lf 3506559)) (node (node (lf 12416508069) (lf 112155286831162) (lf 12416508069) (lf 12416508069)) (node (lf 186922681532436) (lf 1103486374122078256) (lf 186922681532436) (lf 186922681532436)) (node (lf 2105581) (lf 107764488405060) (lf 2105581) (lf 2105581)) (lf 1143997876692058136)))) (node (node (node (node (lf 1597573) (lf 8855446045267516456984) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1026937269984591930) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038103) (lf 134702925938750) (lf 14967038103) (lf 14967038103)) (node (lf 1153061708850118846) (lf 8191291228506517274698) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1812111379) (lf 9150593952646429409308) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 1080989262411497536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332689952801) (lf 104460584468488) (lf 53332689952801) (lf 53332689952801)) (lf 3162407)) (node (node (lf 10268893333) (lf 7527091336166825705524) (lf 10268893333) (lf 10268893333)) (node (lf 55531042086981) (lf 8486529217773582450784) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108012517094375590) (lf 7674611229068567592982) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375457)) (node (node (lf 2886000675) (lf 963870381587251254) (lf 2886000675) (lf 2886000675)) (node (lf 8707854109071898132620) (lf 1103490770423824406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 7674755351953225105444) (lf 2023669) (lf 2023669)) (lf 6715317487938654404632))) (node (node (node (lf 10000375941) (lf 9150359765465805717532) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 1026943867054456890) (lf 4228243499) (lf 4228243499)) (node (lf 16711852185) (lf 738667307118723080) (lf 16711852185) (lf 16711852185)) (lf 3293443)) (node (node (lf 46732801122309) (lf 9150395803058917769260) (lf 46732801122309) (lf 46732801122309)) (node (lf 11584834533905444192282) (lf 8486529206778466173004) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 141302345375905) (lf 8781316788803793485836) (lf 141302345375905) (lf 141302345375905)) (lf 3473717)) (node (node (lf 1286173) (lf 1080962874132086836) (lf 1286173) (lf 1286173)) (node (lf 15369543813) (lf 9372063008604333998182) (lf 15369543813) (lf 15369543813)) (node (lf 130857723052202) (lf 6272613645666841002010) (lf 130857723052202) (lf 130857723052202)) (lf 3342697)) (node (node (lf 10773348923200854310916) (lf 1116992771199598646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12396644407632502292496) (lf 1103490771094913056) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523817079) (lf 7231979454286396899370) (lf 8523817079) (lf 8523817079)) (lf 8264952076524132401176))) (node (node (node (lf 106507) (lf 9150404801462079504412) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 1008918473160097856) (lf 3691421747) (lf 3691421747)) (node (lf 999920078253867162) (lf 792721498568917000) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244301)) (node (node (lf 117110136283269) (lf 1116987273641410604) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356211759) (lf 8855473099850629562452) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 882806691430170636) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 990879889489084564) (lf 9371864822732938641460) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630405) (lf 134704133701640) (lf 1630405) (lf 1630405)) (node (lf 69826438291503) (lf 7453250305681208459296) (lf 69826438291503) (lf 69826438291503)) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 8412724203990356328502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295916691) (lf 134702523793446) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 8191291214212866113584) (lf 16577781975) (lf 16577781975)) (lf 1008889885857628184))) (node (node (node (lf 112161730035853) (lf 1008892084880932892) (lf 112161730035853) (lf 112161730035853)) (node (lf 1098979476296319140) (lf 1026938369496236096) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701915) (lf 936842186350477320) (lf 69825498701915) (lf 69825498701915)) (lf 3326231)) (node (node (lf 12282175639) (lf 8265105209906579554348) (lf 12282175639) (lf 12282175639)) (node (lf 4765294659) (lf 9371981935014948159574) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 999900282278887444) (lf 61029808365607) (lf 61029808365607)) (lf 3244369)) (node (node (lf 35736342732825) (lf 8412697181293080428596) (lf 35736342732825) (lf 35736342732825)) (node (lf 42336231399437) (lf 1103473178103300116) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792259289136) (lf 855771897110446112) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 98959939239947)) (node (node (lf 101166882275492) (lf 123151745286202) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295802005) (lf 1103496269726875696) (lf 14295802005) (lf 14295802005)) (node (lf 1941725) (lf 108864000032838) (lf 1941725) (lf 1941725)) (lf 9371864807339775852568))))) (node (node (node (node (node (lf 286725) (lf 9371900836136794882072) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 139646432968762) (lf 1400875) (lf 1400875)) (node (lf 65427317907527) (lf 134703329247300) (lf 65427317907527) (lf 65427317907527)) (node (lf 1720444884563640382) (lf 114361558171728) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214731789) (lf 1144000075715313692) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 1026940568519524416) (lf 1499191) (lf 1499191)) (node (lf 69825364418639) (lf 936845484885409800) (lf 69825364418639) (lf 69825364418639)) (lf 3244315)) (node (node (lf 963870386017198226) (lf 8486529189186280128556) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 13356277955) (lf 8855446081551400173658) (lf 13356277955) (lf 13356277955)) (node (lf 108203214755541699262988326) (lf 720658410730946582) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473749)) (node (node (lf 53330676293657) (lf 8486529193584326639668) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912724082885) (lf 1103496267847827476) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419117745) (lf 765702103586127908) (lf 141303419117745) (lf 141303419117745)) (lf 4295442443))) (node (node (node (lf 1089541) (lf 8855473066865280729112) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 981902372551442490) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804116066455) (lf 1103503967784779846) (lf 135804116066455) (lf 135804116066455)) (lf 17249067249)) (node (node (lf 12013707411) (lf 9371972895929856196636) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1144040757645852736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321425) (lf 6124985642184786214924) (lf 15101321425) (lf 15101321425)) (lf 3326247)) (node (node (lf 828750302635278484) (lf 8855256909476329340980) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11953940565910645915652) (lf 9371981940512506298464) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642343) (lf 882806692101259286) (lf 66528037642343) (lf 66528037642343)) (lf 3375461)) (node (node (lf 12013838499) (lf 1080963973643714614) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 1103486372645683226) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635)) (lf 8412417942723020161048))) (node (node (node (lf 13221798021) (lf 7822230220953321111580) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 1080989262411497530) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 738672804676943880) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 99516339626131) (lf 9150404810258172526636) (lf 99516339626131) (lf 99516339626131)) (node (lf 532533) (lf 9150666036628746534988) (lf 532533) (lf 532533)) (node (lf 6778806307) (lf 7305586270103599759372) (lf 6778806307) (lf 6778806307)) (lf 3522871)) (node (node (lf 2214830101) (lf 963869282075672628) (lf 2214830101) (lf 2214830101)) (node (lf 56630687883331) (lf 134700509380616) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941709) (lf 7453277323980437848090) (lf 1941709) (lf 1941709)) (lf 3408241)) (node (node (lf 125905692565667) (lf 8855392018564662329398) (lf 125905692565667) (lf 125905692565667)) (node (lf 16175079633) (lf 1103512761327796256) (lf 16175079633) (lf 16175079633)) (node (lf 8523800663) (lf 936849889374634032) (lf 8523800663) (lf 8523800663)) (lf 819738698957897752))) (node (node (node (lf 80999653353768227677749252) (lf 963856087936090140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 1144026463994478656) (lf 12148170915) (lf 12148170915)) (node (lf 14832853197) (lf 87967909806088) (lf 14832853197) (lf 14832853197)) (lf 3244303)) (node (node (lf 7822230220957683957892) (lf 981879282807078956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11732696719620923932718) (lf 8855419057754612645974) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1603336999258325028) (lf 855760901994168332) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211591)) (node (node (lf 1319063) (lf 8855392017465150701620) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 1103469879031496716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735783) (lf 7674638256163890004000) (lf 140203907735783) (lf 140203907735783)) (lf 3219847)) (node (node (lf 10847144912192639614982) (lf 9150611981338590085174) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698569875) (lf 1103503965637296166) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161192) (lf 936853188446388286) (lf 206716307161192) (lf 206716307161192)) (lf 963853888912883736)))) (node (node (node (node (lf 548875) (lf 8486466127796380549144) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 1026932871938015290) (lf 11611234467) (lf 11611234467)) (node (lf 12618104422856248672278) (lf 134705074077790) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304358953183) (lf 130854232637544) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3288473609) (lf 9150539909450900865052) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 1144034160575987776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114603743) (lf 111063023042568) (lf 17114603743) (lf 17114603743)) (lf 3211553)) (node (node (lf 18143619768329) (lf 8855473077860397006892) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 8855464095949909688410) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 828752501456273430) (lf 135805726941383) (lf 135805726941383)) (lf 3424599)) (node (node (lf 10805813401) (lf 8855473082258443518004) (lf 10805813401) (lf 10805813401)) (node (lf 121509793849485) (lf 1103469879702585366) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011731607728) (lf 1071957877390688292) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 123151745286151))) (node (node (node (lf 4630585349) (lf 6715389547731715719196) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 1080981565829988410) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711950551) (lf 1103503968053215306) (lf 16711950551) (lf 16711950551)) (lf 17248952545)) (node (node (lf 12013756563) (lf 6715425585324827770924) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 9371900864724097204300) (lf 12416639129) (lf 12416639129)) (node (lf 123710025113761) (lf 7010429357724455305228) (lf 123710025113761) (lf 123710025113761)) (lf 3260715)) (node (node (lf 10404368996933625331722) (lf 918833285130829876) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 15369543875) (lf 8855473108646722584676) (lf 15369543875) (lf 15369543875)) (node (lf 1621361844068098150) (lf 101165136936982) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3359079)) (node (node (lf 15235080355) (lf 954863182198341686) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 1103472079396962336) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691)) (lf 9371648634557661675544))) (node (node (node (lf 319495) (lf 8486313007608072929308) (lf 319495) (lf 319495)) (node (lf 11216124835161333678124) (lf 1117019159478976570) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1558297154224275482) (lf 909809593067159560) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211529)) (node (node (lf 99516339658901) (lf 954857684640153644) (lf 99516339658901) (lf 99516339658901)) (node (lf 434205) (lf 8265123246295321624660) (lf 434205) (lf 434205)) (node (lf 15369789635) (lf 828752500785184780) (lf 15369789635) (lf 15369789635)) (lf 3277117)) (node (node (lf 86322065875085) (lf 1035926877187342388) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 134701583253512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177901) (lf 8191210137324945391642) (lf 16175177901) (lf 16175177901)) (lf 3391859)) (node (node (lf 15369347237) (lf 8486466144289054965814) (lf 15369347237) (lf 15369347237)) (node (lf 6107603027) (lf 134702523777060) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 7453340386469849055280) (lf 7986667575) (lf 7986667575)) (lf 8264961083723387158552))) (node (node (node (lf 95118293049477) (lf 1080949679992553500) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 1026937269984591936) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 882795691481792520) (lf 15101304989) (lf 15101304989)) (lf 3178773)) (node (node (lf 47832447000599) (lf 1080958476085624876) (lf 47832447000599) (lf 47832447000599)) (node (lf 17047216310) (lf 9150593984532266614870) (lf 17047216310) (lf 17047216310)) (node (lf 1099004218327990436) (lf 675621314945531924) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342663)) (node (node (lf 1564827) (lf 8265105214304626065460) (lf 1564827) (lf 1564827)) (node (lf 13758980291) (lf 134702523580428) (lf 13758980291) (lf 13758980291)) (node (lf 62129856913489) (lf 936849888300892192) (lf 62129856913489) (lf 62129856913489)) (lf 3408255)) (node (node (lf 15503646887) (lf 9150666024534118629430) (lf 15503646887) (lf 15503646887)) (node (lf 186922681647172) (lf 134702523826218) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249018041) (lf 909834889216999492) (lf 17249018041) (lf 17249018041)) (lf 1035911484024553496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371927857734559154200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 1144026463994478650) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134471) (lf 1103490773108179006) (lf 14430134471) (lf 14430134471)) (node (lf 140204310388927) (lf 891817186803892286) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5436219409) (lf 8412724189696705167388) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 1117015860944044096) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587351) (lf 909831583300042760) (lf 17114587351) (lf 17114587351)) (lf 3195173)) (node (node (lf 1261025489527685128) (lf 9372062976718496792620) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 15235375299) (lf 9150666044325327929434) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 6494019608349008805910) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440987)) (node (node (lf 1335331) (lf 100059853570102) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132676) (lf 1103478675795738646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 8781505953182282924068) (lf 811059) (lf 811059)) (lf 1117024657037197319))) (node (node (node (lf 2483200005) (lf 7822194192156302082076) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 1080983764853276730) (lf 4228259887) (lf 4228259887)) (node (lf 16711950549) (lf 134705073422430) (lf 16711950549) (lf 16711950549)) (lf 3195139)) (node (node (lf 46731190542357) (lf 8264952087519248678956) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116994424628740248) (lf 9371927886321861476428) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 17248821457) (lf 7674512144379207122956) (lf 17248821457) (lf 17248821457)) (lf 3244337)) (node (node (lf 14698127515) (lf 1008905279020417076) (lf 14698127515) (lf 14698127515)) (node (lf 13758931077) (lf 9372026978707803340900) (lf 13758931077) (lf 13758931077)) (node (lf 15235375275) (lf 7453376400973216923670) (lf 15235375275) (lf 15235375275)) (lf 3178857)) (node (node (lf 1351717) (lf 1026920777310011446) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 134702523744288) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007253) (lf 1071957877524906022) (lf 2007253) (lf 2007253)) (lf 810731499703140376))) (node (node (node (lf 1188959098322862084) (lf 819740897981153308) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174686381) (lf 1144050653250650170) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 101165404733448) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 99516339626117) (lf 1026915279751823404) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738356244535) (lf 8855464092651374805076) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 7010555458514021908492) (lf 15504007331) (lf 15504007331)) (lf 3350935)) (node (node (lf 121506840682637) (lf 7896125296833490157620) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503909063) (lf 134703328296968) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 738678306798600224) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 99517413499013) (lf 8412697182392592056374) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430150867) (lf 134701181108260) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 7674728336952530599984) (lf 17114783975) (lf 17114783975)) (lf 954846689523875864))) (node (node (node (lf 94568470126724) (lf 954848888547180572) (lf 94568470126724) (lf 94568470126724)) (node (lf 101716973740181) (lf 1144030862041055296) (lf 101716973740181) (lf 101716973740181)) (node (lf 8265136760400524181660) (lf 101166210138120) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227927)) (node (node (lf 10256777044238889312262) (lf 8265096202707324796972) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4362477601) (lf 9150611998930776129622) (lf 4362477601) (lf 4362477601)) (node (lf 61029942616135) (lf 828753600833699860) (lf 61029942616135) (lf 61029942616135)) (lf 3391821)) (node (node (lf 1827007) (lf 9150548929844295155764) (lf 1827007) (lf 1827007)) (node (lf 1679437) (lf 1103464382010146836) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138960) (lf 7305766425083811184672) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 85765799510023)) (node (node (lf 12416589991) (lf 116553870213178) (lf 12416589991) (lf 12416589991)) (node (lf 14295916693) (lf 1103489672657010736) (lf 14295916693) (lf 14295916693)) (node (lf 2105565) (lf 1071964475802632260) (lf 2105565) (lf 2105565)) (lf 8486421091800106762264)))) (node (node (node (node (lf 1335443) (lf 9371954879332323426328) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 1035944469373550650) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577650887) (lf 1103490773510832196) (lf 16577650887) (lf 16577650887)) (lf 1153061708849987774)) (node (node (lf 1812127763) (lf 9371954881531346681884) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1117018059967332416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556818512) (lf 5534689831825006821388) (lf 193520556818512) (lf 193520556818512)) (lf 3211559)) (node (node (lf 12416393367) (lf 7822239241346715402292) (lf 12416393367) (lf 12416393367)) (node (lf 55530505150469) (lf 8855464099248444571744) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108016365720617126) (lf 765694407004733462) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408225)) (node (node (lf 3422871587) (lf 981884780365168694) (lf 3422871587) (lf 3422871587)) (node (lf 8707854107422429315212) (lf 1103496267982045206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 8191264186018032074788) (lf 2007267) (lf 2007267)) (lf 702645108646051864))) (node (node (node (lf 11074117765) (lf 9371720694350722990108) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 1035951066443415610) (lf 7449468971) (lf 7449468971)) (node (lf 2040033) (lf 792710503452475400) (lf 2040033) (lf 2040033)) (lf 3318163)) (node (node (lf 83417800140907063963435012) (lf 9371756731943835041836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532539) (lf 8855464088253328293964) (lf 532539) (lf 532539)) (node (lf 9445746397716005126304) (lf 6051207673089068548108) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3506485)) (node (node (lf 18143888236565) (lf 1116991671687921716) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 9372063014101892137072) (lf 125908377247941) (lf 125908377247941)) (node (lf 129757540335786) (lf 7453223280784909303834) (lf 129757540335786) (lf 129757540335786)) (lf 3285391)) (node (node (lf 11611185315) (lf 1144014369366474806) (lf 11611185315) (lf 11611185315)) (node (lf 12396716465226540220432) (lf 1103492970118201376) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147495) (lf 7674701312056231444522) (lf 8121147495) (lf 8121147495)) (lf 8412526029114077249560))) (node (node (node (lf 221195) (lf 9371765730346996776988) (lf 221195) (lf 221195)) (node (lf 3959857203) (lf 1026932871938015296) (lf 3959857203) (lf 3959857203)) (node (lf 990912328639266970) (lf 101165807435784) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293453)) (node (node (lf 6641530511650192507012) (lf 1144008871808286764) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 69823350956087) (lf 9150621005030519259220) (lf 69823350956087) (lf 69823350956087)) (node (lf 55531981545509) (lf 909828289194442764) (lf 55531981545509) (lf 55531981545509)) (lf 3195205)) (node (node (lf 990879889489084556) (lf 7896161325630509187124) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1712327) (lf 134705073340424) (lf 1712327) (lf 1712327)) (node (lf 13503521126143398363182) (lf 765699904562872352) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3473785)) (node (node (lf 1368103) (lf 9150593966940080570422) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 1103486373450989606) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 999895881279586352) (lf 16577781943) (lf 16577781943)) (lf 1116976278525132824))) (node (node (node (lf 385041) (lf 1026906483658850332) (lf 385041) (lf 385041)) (node (lf 1098979476296319124) (lf 1035945568885194816) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701911) (lf 93465468026888) (lf 69825498701911) (lf 69825498701911)) (lf 3408153)) (node (node (lf 118209782161559) (lf 9150548925446248644652) (lf 118209782161559) (lf 118209782161559)) (node (lf 5033730115) (lf 9150666042126304673878) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 101165002719252) (lf 56631493189671) (lf 56631493189671)) (lf 3342673)) (node (node (lf 53328528777241) (lf 9371927873127721943092) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388872717) (lf 1103478675661520916) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363537) (lf 828753601907441700) (lf 141303419363537) (lf 141303419363537)) (lf 98960341893131)) (node (node (lf 11812520100) (lf 125351036977210) (lf 11812520100) (lf 11812520100)) (node (lf 9003002017000365523092) (lf 1103503966308384816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753864851676) (lf 1071965575314260038) (lf 140753864851676) (lf 140753864851676)) (lf 8265096191712208519192))))) (node (node (node (node (node (lf 548869) (lf 8043744270026546003992) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 963882476215304250) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641372183) (lf 134703463465030) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563509310) (lf 1071971072872398928) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3288473613) (lf 9150503880653881835548) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680279) (lf 1035947767908483136) (lf 34638307680279) (lf 34638307680279)) (node (lf 12913288357932669026382) (lf 104465953177608) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3277083)) (node (node (lf 1253401) (lf 8855464070661142249516) (lf 1253401) (lf 1253401)) (node (lf 13624713411) (lf 9150593986731289870426) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 8781370837496880168982) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490133)) (node (node (lf 10625612834976674545680) (lf 8855464075059188760628) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 121510062301387) (lf 1103503964429336596) (lf 121510062301387) (lf 121510062301387)) (node (lf 1153054011731837136) (lf 7010555471708161441828) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 117653516009483))) (node (node (node (lf 872488965) (lf 9371981900930087698456) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 1008923970718318650) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798001593970114710) (lf 134703462809670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249067233)) (node (node (lf 14161191059) (lf 8855473069064303984668) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 1117024657037197376) (lf 12416639157) (lf 12416639157)) (node (lf 17248821471) (lf 6272559594774731063308) (lf 17248821471) (lf 17248821471)) (lf 3162411)) (node (node (lf 1269787) (lf 9150404814656219037748) (lf 1269787) (lf 1269787)) (node (lf 11953940565911115702276) (lf 9150666047623862812768) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 66528037642341) (lf 891813891356016662) (lf 66528037642341) (lf 66528037642341)) (lf 3391845)) (node (node (lf 15235063971) (lf 1116992771199549494) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 1103490770692259866) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 855785095410728998) (lf 2023603) (lf 2023603)) (lf 8486204919017992585240))) (node (node (node (lf 882795696851353733) (lf 7896017197248293535772) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 62126769446959) (lf 1117018059967332410) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232909905947) (lf 765694402843820040) (lf 52232909905947) (lf 52232909905947)) (lf 3547567)) (node (node (lf 117108525670547) (lf 9371765739143089799212) (lf 117108525670547) (lf 117108525670547)) (node (lf 532525) (lf 8043744303011894837332) (lf 532525) (lf 532525)) (node (lf 6913024035) (lf 7453160222693544607756) (lf 6913024035) (lf 6913024035)) (lf 3391803)) (node (node (lf 2214830093) (lf 981883680853590068) (lf 2214830093) (lf 2214830093)) (node (lf 56630687948871) (lf 134700912082952) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941677) (lf 7674638252865355120666) (lf 1941677) (lf 1941677)) (lf 3457393)) (node (node (lf 125906229436579) (lf 9150539923744552026166) (lf 125906229436579) (lf 125906229436579)) (node (lf 131956429430988) (lf 1103473179177041956) (lf 131956429430988) (lf 131956429430988)) (node (lf 8523800631) (lf 999900284157935664) (lf 8523800631) (lf 8523800631)) (lf 819738699360550936))) (node (node (node (lf 81000833945388945089052676) (lf 1008892084880883740) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 963886874261880896) (lf 12148170899) (lf 12148170899)) (node (lf 14832853149) (lf 765702099425329160) (lf 14832853149) (lf 14832853149)) (lf 3260687)) (node (node (lf 7822230220957885309060) (lf 1008900880973955116) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11732696719620923899950) (lf 9150566962934502342742) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1603338648727093284) (lf 6493929535256949604372) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3227975)) (node (node (lf 1564833) (lf 9150539922645040398388) (lf 1564833) (lf 1564833)) (node (lf 12175202411205714526218) (lf 1103472078054785036) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718439) (lf 8781442900588476366880) (lf 17114718439) (lf 17114718439)) (lf 3416479)) (node (node (lf 10847144912193109417990) (lf 9371972910223507357750) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043744303020015894674) (lf 134701315325990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161192) (lf 999903583229689918) (lf 206716307161192) (lf 206716307161192)) (lf 981868287690801176)))) (node (node (node (node (lf 286739) (lf 9150548914451132366872) (lf 286739) (lf 286739)) (node (lf 11544125602) (lf 1035940071326974010) (lf 11544125602) (lf 11544125602)) (node (lf 12618104419007622332438) (lf 16443179112) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304358953151) (lf 7674728344649111994430) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5435957257) (lf 9371900838335818137628) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 1026943867054456896) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202699612375) (lf 114361557975048) (lf 140202699612375) (lf 140202699612375)) (lf 3244321)) (node (node (lf 18143619751945) (lf 9150620983040286703660) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 9150612001129799385178) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 7010501420816051503126) (lf 135805726941351) (lf 135805726941351)) (lf 3490135)) (node (node (lf 15100813469) (lf 9150620987438333214772) (lf 15100813469) (lf 15100813469)) (node (lf 114912724033677) (lf 1103472078725873686) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153054011597390000) (lf 7453340379872779288612) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 123151745286155))) (node (node (node (lf 1409392645) (lf 774704901707366428) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693858444) (lf 1117010363385823290) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 2040023) (lf 134703731245130) (lf 2040023) (lf 2040023)) (lf 1157564758855909600)) (node (node (lf 7748434236364146507923) (lf 810742494819418156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 9150548943038434689100) (lf 16711622839) (lf 16711622839)) (node (lf 15101305041) (lf 7231790286609372577804) (lf 15101305041) (lf 15101305041)) (lf 3309867)) (node (node (lf 10404369013426366930954) (lf 954862082686664756) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 117111747289283) (lf 9150621013826612281444) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040878283) (lf 855766399552307222) (lf 16040878283) (lf 16040878283)) (lf 3408231)) (node (node (lf 12013887651) (lf 963870381587300406) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 1103473178908606496) (lf 7449731143) (lf 7449731143)) (node (lf 1108019663920054450) (lf 936849888703545382) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 774702702684110872))) (node (node (node (lf 581639) (lf 8855247889082935050268) (lf 581639) (lf 581639)) (node (lf 11216124826914795126800) (lf 1144040757645852730) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558295504352788506) (lf 936831191234035720) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227913)) (node (node (lf 117108525703317) (lf 963864884029112364) (lf 117108525703317) (lf 117108525703317)) (node (lf 368669) (lf 9150566961834990714964) (lf 368669) (lf 368669)) (node (lf 15369789603) (lf 828753600296828940) (lf 15369789603) (lf 15369789603)) (lf 3211583)) (node (node (lf 121506572230797) (lf 1080962874132135988) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511622) (lf 134701985955848) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906676941) (lf 828752502127362080) (lf 15906676941) (lf 15906676941)) (lf 3424627)) (node (node (lf 12148056197) (lf 8855401025763917086774) (lf 12148056197) (lf 12148056197)) (node (lf 5704933443) (lf 1103486373316771876) (lf 5704933443) (lf 5704933443)) (node (lf 17114800375) (lf 7674701315354766327856) (lf 17114800375) (lf 17114800375)) (lf 8855256894083166552088))) (node (node (node (lf 112710479093893) (lf 1116978477548388380) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557072917) (lf 1035944469373550656) (lf 3557072917) (lf 3557072917)) (node (lf 14832804045) (lf 909817289648668680) (lf 14832804045) (lf 14832804045)) (lf 3195157)) (node (node (lf 47832446984211) (lf 1116987273641459756) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592305) (lf 9371954913417183887446) (lf 4362592305) (lf 4362592305)) (node (lf 9003074083391570215076) (lf 828750302298767380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162443)) (node (node (lf 1826971) (lf 8412679166894570913844) (lf 1826971) (lf 1826971)) (node (lf 14698520779) (lf 1103486371706159116) (lf 14698520779) (lf 14698520779)) (node (lf 62129856913457) (lf 999900283084193824) (lf 62129856913457) (lf 62129856913457)) (lf 3441023)) (node (node (lf 126456052375714) (lf 9372026953419035902006) (lf 126456052375714) (lf 126456052375714)) (node (lf 186922681647124) (lf 134701583761450) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153058410315284664) (lf 936856486981271620) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1080947480969347096)))) (node (node (node (node (lf 1204357) (lf 8412724187497681911832) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 963886874261880890) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134423) (lf 1103496270666399806) (lf 14430134423) (lf 14430134423)) (node (lf 140203773386943) (lf 936853183077679166) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1204243) (lf 8486511165991677591580) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 1144037459110920256) (lf 105015642841255) (lf 105015642841255)) (node (lf 1144037465621479638) (lf 936853181466918920) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227941)) (node (node (lf 88520954929301) (lf 819754092120686644) (lf 88520954929301) (lf 88520954929301)) (node (lf 8338874188302428700867) (lf 9372026973210245202010) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846502) (lf 828755799991205910) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277151)) (node (node (lf 2617548835) (lf 918834384642457654) (lf 2617548835) (lf 2617548835)) (node (lf 8117504253868195217548) (lf 134702523662358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 7453367401470543560740) (lf 679987) (lf 679987)) (lf 6346382606463792283672))) (node (node (node (lf 4630683653) (lf 8412490002516081475612) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 1117012562409111610) (lf 7449485359) (lf 7449485359)) (node (lf 2040021) (lf 134706147213416) (lf 2040021) (lf 2040021)) (lf 3252619)) (node (node (lf 46732801155093) (lf 8412526040109193527340) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341803) (lf 9150593979034708475980) (lf 4228341803) (lf 4228341803)) (node (lf 15101206689) (lf 8191020978444014092300) (lf 15101206689) (lf 15101206689)) (lf 3309873)) (node (node (lf 120407060603027) (lf 1026919677798334516) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369674949) (lf 9372063007504822370404) (lf 15369674949) (lf 15369674949)) (node (lf 130857723248842) (lf 7674755344256643710998) (lf 130857723248842) (lf 130857723248842)) (lf 3211625)) (node (node (lf 55528894341157) (lf 1035927976698970166) (lf 55528894341157) (lf 55528894341157)) (node (lf 62128917192781) (lf 1103486373048336416) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007221) (lf 7231916403891613597738) (lf 2007221) (lf 2007221)) (lf 810731500105793560))) (node (node (node (lf 1188963496369373188) (lf 819740898383806492) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16107577516) (lf 963882476215304256) (lf 16107577516) (lf 16107577516)) (node (lf 120410684874907) (lf 909811792090447880) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 117108525670533) (lf 1035922479140782124) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244527) (lf 9150611997831264501844) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859779) (lf 7674638245168773726220) (lf 1859779) (lf 1859779)) (lf 3522881)) (node (node (lf 121506572181645) (lf 8412634130898297126964) (lf 121506572181645) (lf 121506572181645)) (node (lf 126458200121538) (lf 134703462531080) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826572574823) (lf 828753601639006240) (lf 69826572574823) (lf 69826572574823)) (lf 3408249)) (node (node (lf 125906229502117) (lf 8855419040162426601526) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698586323) (lf 1103512761596231716) (lf 14698586323) (lf 14698586323)) (node (lf 17114783959) (lf 7674755358550294872112) (lf 17114783959) (lf 17114783959)) (lf 963853888912834584))) (node (node (node (lf 112160656171140) (lf 963856087936139292) (lf 112160656171140) (lf 112160656171140)) (node (lf 99517816152213) (lf 981902372551442496) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 882798990016725000) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 10256777044238822162438) (lf 9371900847131911159852) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047604256) (lf 9371972927815693402198) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616103) (lf 855785094202769428) (lf 61029942616103) (lf 61029942616103)) (lf 3178833)) (node (node (lf 999903581619568790) (lf 9371909858729212428340) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 44535388921925) (lf 1103469879568367636) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662138928) (lf 7674701306558673305632) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 85765799510027)) (node (node (lf 12416589989) (lf 117653516058682) (lf 12416589989) (lf 12416589989)) (node (lf 117112149942421) (lf 1103490772168654896) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 936857586492899398) (lf 2007277) (lf 2007277)) (lf 8855355973274968883224)))) (node (node (node (node (lf 1597587) (lf 8486529178191163850776) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 1080980466318344250) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430036119) (lf 1103503967650562116) (lf 14430036119) (lf 14430036119)) (lf 1153061708313116862)) (node (node (lf 3422773267) (lf 8486529180390187106332) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925142) (lf 1144039658134208576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818464) (lf 5682263784414951669772) (lf 193520556818464) (lf 193520556818464)) (lf 3227943)) (node (node (lf 10805780629) (lf 7896026217641687826484) (lf 10805780629) (lf 10805780629)) (node (lf 55531042021381) (lf 9150612004428334268512) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870067985174806694) (lf 7453277321781414592534) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440993)) (node (node (lf 6644097059) (lf 1008906378532044854) (lf 6644097059) (lf 6644097059)) (node (lf 8707854109071898083468) (lf 1103503964563554326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 8191291207615796346916) (lf 2007251) (lf 2007251)) (lf 702645109048705048))) (node (node (node (lf 13221601413) (lf 6715425576528734748700) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1117015860944044090) (lf 4228243495) (lf 4228243495)) (node (lf 1843353) (lf 792714901499052040) (lf 1843353) (lf 1843353)) (lf 3350935)) (node (node (lf 83418980732527781374738436) (lf 819749694074175532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483381) (lf 9150611993433217990732) (lf 483381) (lf 483381)) (node (lf 1859683) (lf 6272568601973985820684) (lf 1859683) (lf 1859683)) (lf 3359031)) (node (node (lf 18143888236557) (lf 1144013269854797876) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 134699569741832) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857051963562) (lf 828753601236353050) (lf 130857051963562) (lf 130857051963562)) (lf 3309935)) (node (node (lf 12148056227) (lf 9150503894947532996662) (lf 12148056227) (lf 12148056227)) (node (lf 12396716473473078771728) (lf 1103496268653133856) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147479) (lf 7453367404769078444074) (lf 8121147479) (lf 8121147479)) (lf 8486313005409049673752))) (node (node (node (lf 352267) (lf 85766202408988) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 1035940071326974016) (lf 3959873587) (lf 3959873587)) (node (lf 999919527894007962) (lf 855771894291628040) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326221)) (node (node (lf 7822122132367603810436) (lf 918828887084367916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 69823216705591) (lf 9150666041026793046100) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 936849886958714892) (lf 57731139018789) (lf 57731139018789)) (lf 3227973)) (node (node (lf 990878240020267148) (lf 8265096207105371308084) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1712325) (lf 16442523656) (lf 1712325) (lf 1712325)) (node (lf 110621361578709332299202606) (lf 828759099197227040) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3506553)) (node (node (lf 56628540203047) (lf 9371954895824997842998) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134467) (lf 1103489671985922086) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 882809992917844030) (lf 16577650871) (lf 16577650871)) (lf 1143997876692008984))) (node (node (node (lf 647185) (lf 1035913683047809052) (lf 647185) (lf 647185)) (node (lf 9002839869819446395028) (lf 1117010363385823296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701903) (lf 855780690384781320) (lf 69825498701903) (lf 69825498701903)) (lf 3490073)) (node (node (lf 12282159251) (lf 8412724198492798189612) (lf 12282159251) (lf 12282159251)) (node (lf 5570601027) (lf 9372026971011221946454) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 8191210134026410508308) (lf 61029808136231) (lf 61029808136231)) (lf 3375445)) (node (node (lf 53330676293661) (lf 8412724202890844700724) (lf 53330676293661) (lf 53330676293661)) (node (lf 1495239061920104516) (lf 134702523645972) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 141303419363505) (lf 6494019616045590200356) (lf 141303419363505) (lf 141303419363505)) (lf 1035926877187244039)) (node (node (lf 12349391012) (lf 126450682822714) (lf 12349391012) (lf 12349391012)) (node (lf 1761367) (lf 134701986414640) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 936859785516154954) (lf 2089087) (lf 2089087)) (lf 8412670144302153367576))))))
set_option maxRecDepth 524288 in
private def p25361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6439c46998e321a6231cc73d0c711b7639e87168d231cf434846358eca18d2366c7650db91a563b286948b331d442cc46cb8e961662168c6cb05a118e636682d0802b18e400a46358c6a0052318c63100290146045804900a13a060268e809e230274078c04b01e12b162d88ac489d716cc275427f8b6e09fa140c5b7050113a62d984e889e316cc27844ed8b6613b2277c5b309dd0ff62da83fc84fb16dc13e42838b6e0a0a13dc5b704f517be2d885ee9e1f189c2fe46778cee0822028ced700a13c3602e809b027a04aa752c4d700451b4611a809105e6092a343c05f05721a1c09546a99d4a1aa202cc08d00b11ab624184810da20ba2343c6870415187e2b186250c3d1a1e35686869e173aa4369c7190da51a063b186808d47016c043821b0062019231dc0150c761a8a784c099021203c2749c01f068139ee749820a810302042b88e7a83c701340f14f078582217a333c66701013c1634d80689e07215416e885e830f0bcc0c34f0186ba163a77fc6e30c951cbe3a6872e8cc7020437886629d3b3a740404e8184723a0277ec6e50de31d943784efb80ba08fc330c049010219843b1864b00aa00147414ea3807e01da373c0811d4603ca332c0810cc219943b187530c961b9c029800706913bae04086610cca1d8c3a9864b0dce3bac1a44eb980ba3ae2747c2891d1d3ae604e82891d713be601380689d570e840248eaa9def020433087630dee0ef231bc3ad0c6d3bd6024800700a519ae33580809ddb01247764ef3809204340794ec18092020433087630c9601247604ed989363b62778c64f0df518de02486369ddf19840404e7b9cf60942546c60105e62a32776c0810cc21d8c32580549d073a0c0f146d18da20202775c00700a91d363b3874d0b312a362248a8c9dc701247714ee98c9e1ad2773c08b1dcb012402c4ee380560142770c10d011608cc7474edf809239e276ec049005a014a76dc2f304a10efe24d83be9d1f012475487190d46078400780051d1d3aa602486530cf23aa274ece9d03cd1b46333873d0da11b7e3a986de8ddb1b54376469b8d36020274ac2b901023a5409544b3810212cc1dd4ed981020efc259c4b30cc119be0148049011604f4029866f01793b5e75d81869dab0124041806500a63b4e327865a840f0ae41034ed187a611e42264ecf88f22c82766c05f040d1b1e3b386c68d5b1cf435646af8dfa1b5432f465d8d5e1c6432e4075844601d231dc7190c753b2e1aa84269ce70f3473946458c8a1c1a764ce43093d3b1e2dd85e69d8b1db4389c7670e251d663ad87588cd319a404047018e1e1c8c3b946a78ece1c0233bc6a70cee092a761c5c508fa181a760c02d00a93afe2918e389cd70e3c03c47698ed61da4735466f8cde1d943264e9381023a4c3544ebd8ec61a9a34fc7530d3d3aee347864f8ea6193a75cc04b01023a8c07b4eb78d523a9412746598eca196273ece7d049d3ad671587249d5b138c743c5991d0e1c9203ac03d00e91a7602f804d03363ab4104869d1d431d943544e9d9d421a7a34dc6610ec6195a31fc03f00f118f637680810c7e19aa319c69b0d4618cc31e864b0dd63a72759c665010118de04086610cca18cc31b864b0dce3a7674e80549d631d4c3734eaf8d461c643754ead8336078a755c30306953aa6028800301e13a9e032824b0cb23a963b286b29d3f3a7c04046758ea619d2751c6751d431d4c3324e9f8cce069c07846b78c7a1ada74ec00706953a6e0a887468ce31d8c3384e7980a2020473c864a9d331cf43434e8b9d161a6a74bc7630d351a0e3b286828dc71d8c3714e958d063a4e3b286629d2302440c380811cf21a2a747c0f100a23a363388e8b8ec6192a744c7650cdd3a1e3b5874a9d0b18f43514e838d46020431e86689d03066c0f04e7f849639f60408e7b8d6239e63b186608e8f00ec03a46438c861d1a716ce2d0bc938c62dd8e308d8b18942b2861a8c8f191c3624e77835606b42d74e7583ba0a2a739c3ef1ce31c1c2f486458c8a1d7a324c6490ed139be0be849e9cdb03f41504e6b8b76181a35cc7670d7139a62db8e688c9319243aa85e89cd3098c13e4e659cca2352733c5b10c5217ba732c2bd11d1398e72a849e9cc316ec2f44e5f834a008a72ec185093d396e38183ee9cb3171c30346bf8ed61afa72bc49d1cab1c043b3871c9ca703b4146474f8e9e1662381c75b0e0539462e7861a8cff191433f4e4f8dfe1c463b587108c831904361828c9c9b166438a875b0e9d392e37f87098ed61c22724c5cd01da1032723c54508ca0dbc1ca47438ed21dac3a14e45893a390e3ac875b0e3d2b1631185ee9587171c16e828a95830f2c1f64abf861a0dca55ecabd157e14842938ac2957f2b142918ac0957b2afc55e8525157528365068a130a4e284233bc7630d61069e39e8676834b06940d385ae87cf029c1f34117822e390605080de9c7f11ac1cf44bb8aa617f2259c7630ded12ae25d84b30bf9128e25584a30bf9071e0ec81c7004538f623985fc9c7706a41074e398bce138c71bc7570e4f1d9c3934e3588d617f2719c5111c4138c62f38e2f8c0a38b63aa8e2b8ed61da2714c5bf0bd1389e2e085e890db389c15e82c910d9389e44082c31401389616482cf11d920e644082c71071388e1ec83db004538860d481ee9c3f11e470ec3d30895) (q (ReplayFast.packedGroup 6 0x9c280dc46d097940661548e68a02f164c1f584e4a02b17ec0ae815b202700ec03c501186de0e72807c26701920a02806c47b0895402e2a9807304554026196833b00453a4e00b8e929e9707241414d339e960152664c0b51f611b162ea86c4998734cc6648377198534ce1bc837b1a65401e2e885ee8e33166438383ec873711cc1cd455f8abe1c64334500585be38c2801c5c11ce540061e683ee9ca717347294fff8b9a03b405a840d1c960fba7fec5fb02b93fee39484e09edb0ea47b646478b823fea320c6410edd0a36323828c9ff70a347fcc5e90c8f191c3b04ff78e0e1d7c7134ed3804e014c769873c8c7b18f41a44ff5835e06c42d74ff3809a065c3184ff1813a1b9a7f7c06107561bba7f6c23f1d653fae0cb81b888470344141430f88460c3c1ab4d89811a023c6c44fe98076087c03c4fe78b8618127f2c21d1fc7068c1074fe195320b1c48247698ed21d5271bc52709ce38dc2f34fdf9c4207f27eec6430eb93d763ab86a707dd3b167ae8348889b3b14226434f87463da41a74fdb804e0de40334fd989fe0d3a7ebc44906c93f5602080e29fa714440f7412b813a04aa7e8ced300c93f3e55f85450a713f3604c809d193d0e4e1c980790a9a0f1a7e5c6350c993f2601480528dcf012c3734ecd89a617742d746a98462092c3548ecc9f8f08c40cc821304113f161d784f506953f0e239807302c13f067d8847d1f7f1bfc7dece2b0c053eee162893e9f730edc55a4fb79f6e0af416182c1039220c27dbcfb710be0b1c0e4882e9f6f0b2416781c911913ed643182c913e93ece26084e29f630f2c1f747258a061cb43924fa987963ea2731c3cb08fa398c1f74ead89823ab27d7c47d1d863eb624f8fab8e421dca7d4cec307de1c0e381876e9f4f033413e4fa5839209ea7d1c0cd056209f27d0c2c513fd039e1ee845a81c3039c00b80e09f3f0ccc2744f9d8a8217f27cdc6290bf93e662a4858e9f2f16ac2774f9588f6127a7c9c6a70e4e13842c983ec9f230f2c35383ec9f1f0f5c1fe4f8d8bbe109a7c5c5df053d3e2612d82dd05193e1e2ef80fd053d3e162db85fc9f07132c29b4f8188ca0dbc22c4f7f8e3a1272721c4a11c8617a272dce5b0e291e463ab85e88f171e4415e878a9efb06142504f7b899e13340114f7987de0fb4058831902c20e7c0bc83b309413dde1eb84589eeb03641404f7383a209ea1c0c06100b60edc1c04e858bae1882375c04d0dd63ac47428eb30016078a7b8c46508b91cbe397850285d30ae41744f6f8cb21b9266bc08f0106023466b4f6d86063dae1a58f699dfe0152171c23505e60b8a7b3c02d1ecb023402a4f6389a214da7b0c46d02c13d7e016834b1ebb3bfc0294f5b8aa60e72799c2f300a103c614480f09d6f150c79944ab8426066475b42259d36054401d82250446064c79b85b509553d662c082569d4b13647524f57803e029405383570a13142428685ae9eab11c42fe4f5386ae0d827a8c311061e16ba7a7c05f047639ec33580130dda0d2274ac05f04763a5273dc05f04760ae473d4f4d89f2015c7a5ce8b03c519e634c86789e931cc438a844a9d5f11e40c441e59d5e07927a3c26304f53d161d286ee9e87009c1be80531e833b4c0334f3f8a8a14f279ec4cb09d116162a085630a75160e2c285830bf93cee041802700a53ce623785fc801f0ae411d86811d7a3ce4007820a9e730ae40954f3781be039c052827a9e6b15a4268853c8dab0bec1a4455d8aba1b543524f33899614f2757ceaf069d3cc62a0853c9d773aec0c446178c2e15a2797c37d00cd3cb632580549e57055c1c880769e53101c07b4f27803a076a792c0c5037e008a791c30506ad06960d281da9d0301547458e809e4300ac02a4f1f8b6e16c415a4f1d8bae186278dc54704513c661e2858e9e2f0f0c2c74eb784623adc1044f158a8a17f2054c01d015209f40ed4f1388163c1638785989df3193c0294eef8c9e3b9233bc05f0426066433b4edb9d1a014a76ac1b9059a019275cc30b061216ba753c0531d1a3c4274ec08d046200ac109819904121d8c3554e838e4212723adc0870062086c3ad4e2580ca1d8c32d48398ec61ad23b5c10d1e211d9e15f80bc85473a14329805485370a6c2d382a28ecb079c757834a8ec7193c02a40598092016233bc2310ced1d6e02d8ea68ea7016c7824751809a3a0a3a7c04d1d3918ce02786328d0f08ec343420780be081a3a5c08f07750efe1d283be8e9308d476d4741847e3ae2337c09b0cdd1cfe02d8ed48e7b016c77c469d84721a7202ac04900a9015e024805680a70124029412b80ba04aa0f0c04d03c101a602d806880d7016c035420980be0822096c05d025904c602e8130869b013c1a6434b809e0d2a032c05b00c90d9e03083668693013c1a4434f809e0d3a097c05d025d079602681e483cf01340f340f7809603da079c04b01e503d602580f486cb01841b2406780b6019a1bfc3b706fd082e02f820a86d301841b4473b9c4a20e2398c75b0e9d1c8e3ad87308e1b1d6c38646c38eb61b0a37ac7670de91a5e3a986968ddf1d8c77746318ec618c236cc7630ddd1b5e36c86d68e431c8c390470f8e461c3a383c7230e0d1cce3a487328e531d2439446cb8ed61b2a396c76b0e591b5636a87408e731b5439d46fd8daa1bf2370c6d50dc11c6638c873e8e2f) (ReplayFast.packedGroup 6 0x44dc4155129a252179245cc94d058e22e28b3c0b707dd450630191410939458e1629162a26744cc45d48b5916a25228b2c31b1f25458e16588ee916b0b1c45a48bd917a0b1416588f0917b22f41638952a2c30b14547515f858a2a5a8aec0b50f85456e2cd859d0a2945662038cb6a2af0ecc2c55133858e2542395d1330e55455623e86028e5b1cb43aa4ebf898216f475f515384b6172c36551518bba0a828a7c2cb11d1453616388b6a29718a48a351498786161a8a3c5d3055e17ba8a2c5cf0c31450e1658830a2830ecc2aa8586905720ac1638842a0530c4c814513f8bde07d42c4513d878a161a89bc2c9226d44ee1e483eea2730b241669137859e22c2810c523204144d60f6851aa2671c1c1f95131858a298a80bd01707d944be18d8ac0a25b176c28a4ae3879a0f2c5714b2f8b76170c597512b8bae16ba894c7570e26387a893c17f02f6205a869d0d310f9449623e8ae2a18f188c86341f98442087c0fc4f7f8e263dfa872c2bf21c9448e00f801b01c544867bc85eaa23f0af449c511d926a0af44a4511ba1c2438e15f90e2a2330b1415f89faa22f0b1415f89f8a22b24cc15e8946a2270b145385111858a2a12887c2c5153944361628aa6a217096c13850898b624222884c3df0045441e05b8e72a20b095411751038b8e0b743024f7988e61d5c3af86a70e423de287cc7070e55214687c88508eb3149487a87590edd44062929020a1ff0c6427450fd8aae149471850fb8b2e0fba727ce1f1c9e3ec287cc2cd058a220a2bbc5270aed214642882c912a143de3ab85eaa1eb170c2ab8602a1e711e481d4dc7840208740ff4dc58ba214526afcdc51abe126c6e34ac788f611f456350f1817202dc3d650ef87c216ba876cf930ead43ae05c80b70f3d43a604a8ef69f3716c47cd50e78c5a12f2738ce7107e543961628a02a1c70b144fa50e1925e0af44a147698ed217a2324c5bb0c923b0a3acc7591d8d437e45480b915bd43765c38b810c022e2a86dc5571fcd1e8e05b80b90f4543660e684f0a1af073427550d58eae1792860d0c32181434e0be87eaa1a3252c164884aa19f211416682c510e9211642282c9128543360c28798a1970d7428c50c9857e28ba863c5cf0c3943165a582891685430e16282cd057e217a860d0c105920af442050c190860b0c4954763811e1d8a792c1cf1e4902a605080a88e4b148439250258a464092280c5c30a013bd60478ef49fdb01347f64fc18b8a3f021a7c08f069d0ba611d82e880d300c40345075809a41d2808c46520213fae0158fea9fb30ebc7ec4f2f81123cba7ffc3cb1ffd3c663168f189e2f152c78b4f4381123d0a103c23b040d0efe04983be8e9302443a4466f821e19ba1b2c3a106c902160178084a0af11cc82b4fb38a423eca85fc2dd1cb13c260258f088e7b020c39e4f838a863e0a80cc0cd2031159631285649e5700ec7954e518c46394285ec03d03b542ee27f8632a1730edc24e50b7858a0afc3c246458c8a38a285ac5bf1ce240e2332c6650002003476250b38b56146a858c4cb0a8613aa857c10d0a3942b62bd8fdd0bd542ae2d682a09e67043c0148f32869b0bec1a650a984261b42319cf6b0c65429e24780e6a14b0afc15e87b6a147189c30e50a1808203927dacfb5057a0b0c43a509f857a0b0c43b509d8a4e1494521509b8b9216fc2e28b3aa133088c12b473f804e1cfa0f0c197047e078284bc3d708b542562d78eb9212713540114e2d8b7638b4301436585fa0ddc1b250918072137c191508f8a8a135c1b68536a0cf11b43169066a11b06840f7472589823ecc2ab8724a1173ac41a450258b7a130481285e6a06313fc81850898c5617f2843c47302c1421623783fca107167c2cd8426a10311ac787507f879a0fb283ec6490c0541ee0a281888317062c1648188a0e3158428c44b5811600a483844af896a12bc2fe5079880e03ca34fc21b032e08cc83c865b0d2e1a7c7f581e104da0a1415a507984360192747c233011a3a3a83bc08b20e13be677c868e810b050c042507580be066c31a4085810a019a839c5df05493b861448ee0a0e30434837cebb00a501a610d8068a0db1d742f5506b832e0782280c5570a0141a63b48ec68d671a5435950678a9a17f2832c19f033a1b2a831c5e50d961d52830c4c909d5417e2db8e3ca0bb0434753451d847e3a3a28cc51d0b46146282dc5bb0c0541661b78536a0af154c039839ea0ab0c0c1b247678ece3c32829c721093d3dae00980051ed541462a484e8a09f0c8c826c6cd0c99412e26084e09edf3dbc03350498aa217f27afc2fb1ebd093e774824ea08f1b341904c4b8212312a674d047021a043c674504799de042c6815045821a35ba67dcc911a56042c67d4fbd9f7a1c6a741c6071d061dca821d03d1c9133ae086810f19d5410623385fc9c97103472583ec958b173c5624f978aa2075c7cb827aa07f132428d503d8e121c6a81dc3cb2072392c7245039816e3ec277ac6510dd23bd41a450378a6614d428a46338c66078a81ac5a90b5a06ca819c197206309040f1476387761bce3b186fa8dbf1b7c379502f871640b61838372a057027407b5029862a16ba813c455157d163602183fb0681162e2c585f30b1912ee2db84baa04b1d5c39384e08acb1594811c5d50c3140862de85e4a03f177c2d7501d8b2a))) (q (ReplayFast.packedGroup 6 0x3b1e2928ec69d6b436c75a8fb2a4bf02541d28e7ea4bb011469c525b87120f1a911d2231cc13166046809518b149662248d3e9bf713fc27b8dfa8c83171c3208e58802b0bf401c8014a45b00a404d813d011604b49168052a4af0ea418183488363083c0d88536a4ab0e2403b801b06e5339e087810d19cd494e2658538a4a3158c2c4524f8ac614e284bc463212d49361378fb2a497020c7b6524981163c240148edaa08b17143208ec29a5734ac8228c90a48f0d8c29b42e5857e0b927eecfdd0bcd4916085810918c93fce12e86ca9e5b00ac7f98f2c9f973f2c02a524384b63fe41474f5d9eba1792914c5b50b5e0fd414052239f221d5a392c5c30e493bd61d18ef4a3f7042490e51f388ce488a808c5412451021e03991fa80d3021c0344ef38a8a404274fc46723e507162a881c48d3f020c34f439980963a7a1cbc3990bf60e5a762c10d1dea069c779801100063b12920c2550392080a91fc4e922da402291ec5bf0f2148ee23d8e58a4730a7c0f982a4a42b482c90a5237821e0424624523582b205ac092523383ea0a92918c5ab0b460a7a917c1e9036548b6341864ca4570b643e251ab82de1172267c5dd0a35071626781c509d52c1e0b0815d01463f52576c04301c52b1e5768ac7160d466e8cd8aaaa137059c0ac4ce987be0c5a57dc5df2355076684d8afa838f07640e34c4ba4220582457c2bd115d31066748c5d18963102914c5610a7143be2ed90eea44f1524275522585ba0b6445f5223818a04dc0af522185aa24a28f9c13723e5407e1ee901ea43f0af446e4f2f80663cba69cc3070045341e69c849b1a0d487604c80f2a4370c4c1b95219854205c414e4ff1880e3fc28cdca5505aa27c289bc263203d26c64d8847b13652b3e8cd9137159d485e09a845a851b16ec1468e60869f00ac1a7520185820b1c50241c7838e483c90b4ae7a4022b9a381c70307e5485e062827ca42b177c8775213841e14f2266c4eb0b561334267828124230314011520f84ca099c011520b84d2482a735c03f1cd5483621084170b5d482e13580229c5f16ec717507d8b7641f2573ca0305be26ea563c47d15cd20265638808a41304dc22e5207940a0afc4a95103a01e0a04132802295c30fb483f83cb15c141ce06c82829fcf177c1f0826b0b5d2c4e3028b130c052c8e0ba849702e641ca589d10305b2267c23d899c8c1318247f38b1308f62c8a736c5df1cd90e6e039839aa40b03341414acd8b5a0a7240ac2d905ba266a409c2d50fbd202656484831599201e403881309062022408c81508f22042332c04f0cc9480e4fa82df1359480616e82d9134d47fe51182bd14e93e360818f8ca3fb2a2c23d8a94a11311b484440a5814a029c2d751df8b76477a731c0b71cc547ee2398f5aa3f317d40ad51f78996435e2a390d6a3eb373c15c8d46a3e70f9422d4afb8b7a2bea8f8c91905be24aa8f7c5bb0b8227ba8f6c16b02b526362918527131947ae0f482a0a3d346342f251e7858a264a8f2d1d904f529de1e683cb14ed478e48881b7132147862e287010c05477e2e285c713a11be637886f8889b171424183d3089a180a743ce871f65466e1e683d31595424e2ed85af09a6424a26ac4d5233547761aa84d30a350cbe19783fca17f171407690bf0e031c0420651db8d4e45023b4c5bb0ed141b683684e2a3b306fc0e78022a3af17740f684d306a6146a8eac47f239d3b361ef8ecca3a70b1449046af8d5e0eea2b2c1750ac9195e36c8656a0db1ca483651d188ee155431051cf812a15c411b8e7ca39b0b2c47e517d8eae461a47dc2c711f516662e6825b0b31181e2e283d30906113430348b5a2fa22d2398c25b0b9a1cc27d6cfad0c0d3c9e0208f26a39706d41404907858e241a7decfbd093d2b9623d847d15c947260588fb0a38f2a7c162898aa38b17142e3891e900f11ec23e8806a30311ec8c051c3858a2a6a8e0c2c5059623b28dfc2b31589453e12b81fca29b453c162914ca29f453c4a551bd88f2127a8bbc3d308f245dc7684f519ea20d5a8ddc15b02ba46e601d80e2a36f17248dac3cb0e3138be71785e8a367410c24e51b187be44aa8d7c2c7120546b61ef8351062d450638e876d22813dfe7bf844a89db074427651ab87be16ba8d4c0d503b20a0247cca77058e23e272bce5720fd45062e2847d2281469e23e90f4a34b11dc16990c6a347464c01f815e9c930f4c23c8e48a3430c6483f519f83e6146a880d17f1fba44028cec3b308ee12728cac5db2329466e0f5851aa3330d5489651978bba4652278c54909e146561aa851a9c8b39142f4519380f2057a8b1c1d309e144ce8b19132a32329cc1628966a31f11f481d518d8b7617042de89eaa3170744140497d858e22b2459c8b3058e25124b5c96b12fa11e44bb496b88fa11ec4b5518982ce056a8c3c5e90b8216fc4d751858be6186a480c2cb1201460e23c8f7f1c3d13262ee81ed0992145a8c0c47d14ed45fe2ab85250ae945f616582c511cd113e093844ea2f70f347bc50958baa42528bcc47d1cdd45de38a870d1c9145163119144a2eb0b1454c512588f644928b9c2dd1d85228e54e82c911452bb6241847b15d945be0c2916ea2e3120c574516f9d9217a28b6c4cf038213aa8b5c46307ae01148b4c04107f9450e7228ec6a26f0f2c573482b90560b1416691429057) (q (ReplayFast.packedGroup 6 0x82c1ad8d96841700ac02a864b1d7a082c7e3835b1b7d082e1ad8dd281ef31e4626820b18dd03d618885ab0b520ffc07a80f70956082c1ad8c7684170ffc0cc8687189240ac3398ea11f8e31fc11d82b904151a1e0b1835b18c112ae3438c4681ef018401580f7011e0e8402a8eed0caa1bf41de837506f212ac118823519a618fc6dd44ab895618fc6db823b1b9512ae668823b19a903de07b808d19ae37546b28e9b007e058c98040f78056015436f84ab01ee08ec6e746df8ca61adc3258671189e36e46de8d1b02d205bc3a4902b1a7503de01580550c963af40cc8c530956082c0b791f481eb0ffc07a8d890dbe03dc1ad8d9881ef01841d080f68dbf1b7c6bf82351b011b7e118823b1b0d03de02486671dda3bdc0d380250006009c1ba807901ee32f207ac06118d2319c6228c7118da08c402583a1012a3bdc73e83750c7e30ea00ac3ff083203d403080150dbe31a46398c67188a31c411883ab00960ddc87446df80c200b43798d891b3e313c6c883ab04763bb200ac0390dbe1bcc627819918a602346b28d2102c600546a34c5380920154255864b1bb6373c11d8fee989f01846dc8dc31b7a02341d582351dd91bce04786f324c91b7e01c8c4f18fa31ec26f83a106ee1b7a627c06103321a1c02580151892058c6318c7f18b6321411d809306ee0e8477b4c4998a6316425546879892347c62740f59aa603d40b181930276320401c8c8318f2313464a8c57033202743434c838092344402a8c830c9634646a0867120553446046808f1bad320e0cc84ab1bae35146e683a51cf532066378d3d1b36360c6888d8f1b1201241d292f081eb320401c8d5b18c6358c07a8c8298c7318c2554d5b9ab603d463c4d539bb237046ce8e1b1a3f02542554d0f8a2214f42d581ad03de040c7c581f51e0132066a98c6f005a320207ac08b00aa192c75e867101ea347c7e38d189903022c02a864b0ca619c435b80f51a161d2468740f5821a03d2630cc812616318200ac0610096027481581a700294c2e04884aaa44f00840d6922706814c2617d8fc4a60f107c0858b96a5930d84218901106ad3b4e0418ed2a4e300fc2d985b5060e4b22932c37724e148ae12086609d5f069c74c869101e63abc0964c29a45613dc27c8c28a4572fa427a8be0a2bb04845a850f18ba222262b09264909b00441a447a78f4e222405b884c8f8f48ac3e34853a1e245744294e5b879a396c225530585b20b744cf49c99392288c16a8a74a60728c44e982d515014c060578022a5ff07b410052fd876e128297dc3cd016a0fba97cc2a71cd14bde2368f0ea5eb09540ed52f38c4a0f0c2a58586a5e3027474a52ef84aa162271ec5531c794bb60138eff25254bae2d385ab0a294ba66b4810d1a454b9e0858cf6987b0f4c8a94c3ba5ce30ec1098c3ca5cf085410b8c68a167169c85952e59946137c65752e38bba07b428d85ab05394ad62ea84d125694b861ee845e89d3153c27452058392481296fc54d1f354b76440888521b621fa96dc07704594b660e48228a5a7123c78e47cb8ae62f0a3d9d2d312cd1e6e3d987cb01721e6a89ac59d0b360d5489a52d78be217dc2c752d5931a26142928986a5a70c6c4ac52d1811e02345fd52cf84aa3c5a966c1970466078a965ceff00ad45868b0897ea5930e2c1a052c7871e3a8a962c96d058a29e2961c08f1db9226e05c889aa58316cc2d885b515ad2b76292882095af2b5c56f852115b920762d985b5103a2b6e292852715a520762d985b510232b542918ada900f201c408881c8103025404052bf8bba0a9295ec54709a214e2952c56325493d562da8f549ee33dc495dc16f08b143567c990d4a573134495bc3550ace44b23ddc2c50f754ad62b38514a56715440eb9060a42b485401151458ace4512958c5d7092a1872957c5d50ace145a956c3dd24354aae66b80271dd9318e0468091012a318a359c24b0d6606e26b2c08f01163592954c049011a08c4333475b85e608d43ad4ee99dd23b8a953c527113d4a968a281751ca1416e23d905a8e030f2c2e28ec308fa1c0236fc2fd06ce1b7c19152a3807a01e2808c4d12021404e1c49012a543028c053845aa53f11c41fe529d854e3d1a94dc5611ec54a662fc815aa52f378427c8da6959b1694566476589f208fc3b251dd8bb613548ee8022a52b2a944ff82df136d42ee1d790baa09f00b417e837b209e4a4e0418054a523165c2074fdd9fba15ea947c09d01e54a3604e812ca51711548165289888a40b2943c10d00a148de01390769feb3fd41074ee99dd2092a673c4f90c6530fe18183a906951b866739237187d020611b80808d53066410986a88cef32a46518677194d197e370865ea113151c8444897912e1e9c0c2887ea50b05940ad46eb861a0d5a006c6eb06960034009875090ef21dc0c2817f0f4121de3f2817d10ed227644e8a970fe605f4442489da50a22740bd881ca50b06140bf87aca5070ec41d3849ca4a7150c929528180960134147527f8a46141293ec36f1ee149ee230848908b5046608c92798142041293bc6a7207149d60698282a4e7023412780548c8b1914560527187420ef2022c04503b549be15981d104f6169c2d585ef0be613aa936d20f0046030c13e526b85ba38ba934c0d91cd1499e237839ea4cb134428b5263890a199a930c37108b1) (ReplayFast.packedGroup 6 0xb6c16a80f300ba04c42408eb2965f05c40b68175193a3f3483c8cb68e9f192c22f8c388d6b08dc622445f80b219da105c20b1946117c33b46a182ca058c64e8f11193d117e61c802b050a0234029864b0ce20b8c655829519723274753825108be327a171c16702e205b465082e3193919961d28eec847b05cc0ba8169193a094465041e78cca32e411e8ca5048213dc35a8c9d021a32840b1816902ce327c7e68cb7195a017414481e70e9e1a8404781a7196a3ca4391c35d19611ad612081651942022c005423d80920b9c11e8c3b193a32b40b58165193e328402e808b0dde32ac3588c488ccb0ebc1d3872319610b9e332816719420b9c343c10d1871199661c868700ba327c0b18ca1021a1992343cc39195a090c343810d195632840fa81f302d232a46518cb7011a00ac1d88eec8d0f30e465682430cca32840b18169193e32dc1d886b50056328c0f88687011a32a235ac169196e0ec4121804b1cf2023433bcc4b195119961288cb885cf05d465b83b102da327c02e8c3901162cbc11e8cb884a3312c12842e38ed6327a128c6b5197630e40458cad195208d41798c4d050a0b9c75485ff0da61adc17186d104a208442b58e3b0ad2329c28882b9196219dc64f866502de32da626cc39195a0bcc11a808b0416328c0158ee90426329c7198e21196213cc2998f6d19651ad661c808b195a312c654856f0e921ad4105864f1dc6328a625c1f519550b9e04582f31e160b9a332c08b080e0eb4332823503e232a2624c1f519520bcc622c56f04a11a1e02e86871dbd30ee0b3817102da05d46508c9d193e32dc045810d00ba2cbe7f88b2f196108f661c807d047a090c11b8ca7195a32a40d4816702e205b40ba8ca1193a327c7e68cb7021a07c4651802b00a63a9c3258653050a19c438b81ef20f213cc658835b25ca14a41ae856d19692cbe02e8edf005a0d6c6574ab3811e3bb2297cab30a2214ba559c3ff00420d5c297c52f19611a1e015868693d71bf433d483d87420bf41b347ab874a3b62391c35d19691a1e65581f31945182611a86ee8b23017c11d8eb28b1f3a2c0f3457f8056141a297c17522b1141e047805488bf058c650441d81f60a7a20ac2412175002e27b922b0002002c699420b83e632aa073c2231cd503962a59014802b144400a83570dd61a1a00ac42f08561054288801502ea0d44072842905d61504149829702da059c1698555068607741ad835d1e7a039c22f81a103e2163c96b85f5083a12fc297839504160c3c0e78e6900f2312c0588507240220f416488f08a0f15fc3b6876f0d4e1c8c7da860907de0fcc2c883cd0636141c559420b836a1cb41058e2f22622562396d207057a3eea105c57f0eda1dbc39387230c12139418d90e304151826597850714860af454c457f8c0a16ec304445f802a0394149857f0405039e22f80e70a5e17e480f457f802a0394175829305a6155412a8f47117a38bc89944eb91de109615e88da861f153412a92d8852312ac16082c7125506ae810872d188903962b182ed002b144400a830d0dd610bc36f85410a5e13ac07285f10bea18b42bf857d0356040c18784251cee3f4a0d5c5110a5e1bac3d581ab052210720d5c5110a5e1bac7e981ab0839268e94a8a4f05aa27aa4b0c9e7153e0b5452448dd91ba26d416f89fc91bb0b7416c89a0918f4a5416e82d91345107620e84150b5d204e40988c111920b7c4784813a44a231c16a88dc8f571444375830d0f5605a40b180e7157e204c3e847bb8f761f1a409cf8b12c206ac131833508620e7c0c9820300da42f23d5c5110dd60c343d5881312c21064101803d18ba35646b48d6d1ade332c02f823b074a4aaa409c5110fa11eee40987f28f571444375830d0aaa1f447c5896104c6080c20c8431085200f40208b07188222745e68c3b0f5605fc3dd47ab9c5e1eaa61dc2d905e6357c3ed4bcd8f6e0b343cf47d1a11a080a072c511002a1bac21480e48f8f1f1c3e840e58a22005437580e5179a00640f782a70206098c7c54bcd8a22005418686eb0a5e03949078bcd211a30ec13d4ae795ce466a623c9b305be27ea622c4c124fd30ee28880150dd614bc18680e5179a42349078fd3003a0ac40fa8f17157e4ab424886f301be0a025e6c5b7082a44da275c4eb20a20cec84681f3179923365c7821716c52016402821704263302402ccbd042a342a072c511002a1bac20c80e48dcf0af4466438d90a62012072c015061a1444375854107fe039455f83c31e2e07c40fa835b083a1054218841f071a3f4c00c801d1cee038c6018bed18162dfc5a88b97181a08ec02f808f0132042c1d286e6871b3e2c2d0920b18760e342fe4c3b873e011c23980e0979b040c4b0d20b1f1503962a080e504aa3c02072c511002a1bac1ee86f31f02150403d8f010a22005437583dd0de63e04186858103e207d44b08fd30032007491380e525921074215841f1cee064c5f68b6d179a2ed45bf8b511882085c0a1873e92c30f7437981031f1610c4905835b01c2011a379c467242d1b7e31292b0802b144400a83570d0f0c4479844ab858a0b2c15f88c88417258c4b08967098216f428341ad88e60e5207bd0a50fa60b143da40f5805a1bca00ac5410a2215ac687862d0afe15f429e85ab0b4606b40f7828502063e2c91c82ad0452005407a80f71a22)))) (q (q (ReplayFast.packedGroup 6 0xaa4068827e8e83098c1548f868e4717ac088867f0ebd1bde13182a91cd91bc612a854d1e311b760e4929c8d6b154c11746a193f20b0c43c469d803e006c06e46998d3202d405b884e8d33222c05989648cef0f0471f46379a5233e40858c8e8b2b28b415f89728a2711e457f44ef960a2b9458b44e58b4a16b414f44c58aa213ba240c2b1248103be07786370a26176c2408a2704be0b7c27280d9098913962dc85a5253e0d6c7308e2f0eaa155435f8e750a31120607786370a2616e42d284f3090219dc3ed80ed1c521d5c3af87270d7219fc3508319066e28ec34e84e50b2a1a64146469d836a13cc2d285b90a2618dc07784810cee1f6c0768e290eae1ae43af867f0d421d5435f85a70d3a1ad414089348d6b3e244fd46a1a53e02c406c8111022624d4045825b248609c4146823f032e00ac699469d87f603ba33bc43901dd120631b85130bb6175416f866509021a743b484830cee0afc4bc469d85be201c3b444818c6e144c16f876901de11dc84b81270a2618dc16f825f0b7213cc73087570eaa1b1c35f82c105761a7414540ef81de1a1c2408a19058223d415f92b312bd1a6616e89fa8903144c24080ef0d0e168c2a190ff24451a1e51d82bd151d198651d82c111fd18ce15f897e8903176c53c80ef15d2120447d44c5857e25b2077c5b90f2218dc289813b0bb616e436386a70cc21a1c319825f05be1a641e586651cc20a343b48e2f0e9a1d540778483098a1afc1458241057e3ec4911831f017a19b475e8681041204b415d46998c66176c15e8a788c67176c28986370cc21a1c51386a70c66234c353912f0e26144c1e58a331416120c83f844b06320d8c04346338bb6289c897863314151a1e5648a190cca1ff433b82bf12bd19de2d38fa28ccb0b7c12f80ed0519198616082c713f518de2ee89b3057a267a319c5a50cc914be8f681248a27175429789830a26176c57785b90b4e17a43ab86a7231602c406c8fb115a1144e2ea85db15de48f42ea8b210c662b4431b89830a260b2c481866106320c6c55c80731de5198635385db0baa2bbc5608ad08c6f17542ee89df1c4e1754590863315a2144c2d285db15de16e42d387570c6e2ca43308e3706362ae4332c13524f9198629383cb036a0a040588f5c8c6f176c2ea8aef15a20f2c31b8b2106320c6c55c83c31c8d18de35383ed15a118ce2ea85b90b4a169c289915f1306036414081b5253e0c6471b8b2922d640442a0929b034618cc69c81c90c7e47ca289c5d50a26260c297c5d522bd144e2ea85130eae1a9c2978a970b4e0a040e491ae8c671694198929e8a5f2c2405880d920022b42289c5db0baa38a4577450b86de3cfa243c1d501b60a021cdc553073512062a881cd20c1117e08380e118810e663e387bb05ba0b7c3e9436982861d6a1b3c16d21350b9e0498f4485c700fc69c407b871201ea151c2111c7509460168506847b0dd41b341e78c961b641b341bb832e00ac28381bb0d32194a0f2c02b0545077e2a3822e8283194477241318a16144c2d740f38de20da2006c6190b4614da005c3a704863aca004c6a51d2e1bb4325834b000e015a000c00d196a077c00083a5196e04c461c400198720794650800d196a077c0798ca5001601740008009193e05ac0b68c9d195a043476d80f080170794650800d196a077c00580f3194a04c43308cb7047e32b40b8816d047a327464f8fcd1dca19440a08eae83cb003465a81df001603cc652816302ce30e464f8efb1959077e0478c38801730e400580f3194a08fc0ef8cad047a0944171400b83ca32c40798ca506b632e4657800b005a32ec776805f00c2329c2998cb283cb03cc65281e5193a05c4656823f001a32d40b28ca1012630e41d1863309fe32ec0068cb503ca32740b28ca101260e8c0b58c9f00ba03cc652804d02e232b411f86ef0dee05cc65b849b18720eec1ba87ab0ad6199c36e84f30ad217fc2438445089232cc776902d005a32ba0f2c00d196a0e8c0798ca503ca328404981e7080e32dc0ba816f195a327c7e6823f05120174343839883cf003465a81e519420e8c0498ec5187107960068cb5074603cc652816302d2059c61c8c9f196e32b404784070e81003661c8cb901e632940f3800d011632840b28c9d02d232dc0b38cad0e460a2427c84070eca004c0f2400d83ce03cc652835d196213e4006823f195a08f459782519d1a3b9211ec16702e232840868c9c80170904005420b89a214cc28b41e780fe04c465b83ad0e4504c60798ca502e605d40b48c9d195a42bc65040f381e632840b1816902ce30e464f8cb7195a017465581f503e632a4651808d046a00ac332813081e703cc61c4131996a0d7465883ad1dd903ce079810d193a32ac14a81f3194600ac0b58c9f00ba07d46548171195a08d40b98cb703ce32ec04588392152329c7108e3309e618dc65840f38cee03cc0468c3881e71d3c65581f3187232e4651804908be08f43298cb70d6e03cc65682351fde32cc0988c9d02ca328417990a90d6a329c2998cba826332ac0798cad046a30e422f86530d6e32e411e8cb70c9e012410581f319461d3c340867105ce094465d8ca102c604c47e6824b20f2084c6588e33194d03ce3a78671041605c40b68b2f193a3f3465882e701e632ec2978fd2826305940b181670d42327464f8fcd195a) (q (ReplayFast.packedGroup 6 0x3a860b69188900320041404e8d86ee3912745c4d72361325623c8c948c3f158c312861f0c3216940b6845a9d0f13042e48e869d0b149c71a4e838b56099473dc20f19a139e61b18cbc9cef189471e859b1ceb158c736c7ab02ea1862227c073010e057c1b1844e870f158c2a58625001a0e1c2c34e5f8aa601cc1164e5983da335271fc1b124363fd2418c54d106138de2c28dd919a100362a085630c4a003429b81750b461eaa71ad16521ed38ce95a8cd5157e31ca70dc3e324c2008a6fdcea50b5d376e0df91d909ae331a6ecc4d706e534f62a08d3c9baf159c8114dd58a8e17f232ec4d10ace14e42f99022840f058c0b041998062085c0cc80650cba081a6e9c0d52421373e03984731f8637360b1815e9b9718b489e4dc385f60c826cfcd9f0501370606c8f750b5a4a7a61dc0ed187536fe0d38ef49b7b151c29c4dbb821a04245a04db988d23c3a3b1c3a50ec536de2318f8e9b3f16b41fe4d9d83923dd26cdc1d12161366623c90b88d6b01cc35a4d918e0a14846c84d979fee0fca6c8c4c11ff5363e06c929f0b5a09f26c4c54d1f09360e47a85a91f011386260852109c136067fa853c9aff0d8c70f4d6f82e605c4863497985d61b7a4b6c5f70be2161a4b5c96b12da25e2040c3a7010119ce4048a74864719cc366832293a716fc4e94d379c460ff257dc2df14011b3e57d921485d30ba415c86cf0d0604ba534c3d314d1331e2d783e387ca0f8c0114cc393da2a9c16a8a509877330c61d8cc706fa34da4cfc5530ced08e62e1899e8413066c11c82089acb151c26c820d0a71358e9738c869abf015466980290001260e1f280ae925f0174377476380561d8a127c08d049e3d9a3eac92f0faa21c24b6c983090625b2590d1711641356e723919d1f0124462da8f38921f38346fd8db29213242448889151d6a243a624c5fb0a791ea634c87a901721f0241dcc4910de0b0441d4b3b96762cf42908b369ab3243c48885211211354e0b4861c9a8f05ac0ac4d458052022c087805284630eb46a0405f80be08c47594d418daa00b49654d0b9a163bf492b4d3d8c4a494269dc5ad07b20f6c8ec8f748e570c6c395874e9a67169c2d58516898b07342624d31841a13649174d25841a06ca690c47723fa1874555488f876e15ea429c5671ec50e36429838d111e02cc4b4492f8faa3c0a42ec1bd0396008a3eac85d110a0b7c42b47b5925e1f543da492f816602d44974d1f85ba0b6448b4d0da44224fa0d5c5bd03553416045851c99e734b468684df1a49217616c82d510b925fe67992451a09212e4bf884b02fe252a68dccb7094134660c2817b10cd1f563ea8863016e1e723eac0b901661f5268aca9b12c30af4522423b847e08ec6d0481b90361fbc0bf87a891bb23744b048698ac64b4a30dc9fd059221a214bc5ab0b4e145c14b861a988b311422e40ad815a04e2688c2df1d8523f616f8e58912723f4167889293a717042dd89d293e3477c2e689f096332b1c58c4c7389a231ca687c5c522a91b1602f92a88acb15943624d0b8752415241ec377107932062a98c809a130e8c36a47ab8c4a1eaa148c21105210cbe237832e99af0ac49024cd589a24aba40ec81d2581334e013929299a3150492741d98bc60762659c54b1965332e2318f76998305445644cbf8a863cf265ec541253532ee0278f4e997315049094cb7874e473a65ac08d1ed902a600b80a883b316ec0ec4cb38c5245223e8c7d1040132c60208e5e8df305cc742810486cb0eac1bb849b06ca1be43a54caf8b4a42aa2afc6010abd32b618d90d48897127422583b306c606b2655d0ed0bd532a62c98f78994f09141d9857a994b1304897852121f21d3a651c47d1d0532862a68f54993f0b546414c9d8d860a2a391c0ed0e4532160768c84992b3b247144c8585be097c8224c8384be394a640c33321b11d0e30287430af131ee2d9904898f34ba4643461186de17d42f9853d0a7616a4308845898ef12443794c738ace3d8c29f85471c7531c62ec82eb053931be1e2844298db0dbc7b883e501be010c01d8ef2987315a429b48059872201465f4c69855a0a9c0704c6781da0a3a631cd571a26043463a42ab85563d1a630c1b51d7d236e16f88da98bb097c3a6448f891e0f747c0465f80660c8432f8066822b012c024811498b744344c84c59879616fc7ae4c578b1a0d82629c3a31d89313e087922c989b16ac135826920124142625c0b3016e21d2418c62925dd20be6258831057a20ba625c2c71e0d312616782c311b5311695d81389877330c6984c3980c62014684821b1a292cbe04480271ede3aaa400c019003a037a3dfc2791fa91e9e3d38801016a02e43df4801900202cc4b14b178baa1872354c09105e60ae43544b0989be015c8268324960b0eac7eb4aff82ba00ec0ad4aef808200f40af4ad1814e4422564c03b00ed2ae63168f9c946716dc90785ae944f20544d7499f88f63ef2481c53d205e08b247fcac7165523ee24586f291eb151482c488b8042083a285c4d90a1503962a680e4909f17148aa91e11f821dcc08490529073125c0ba86c48ffb0edc2ba47db8e4e1ae480e84e28f8f152c3168e348f7715340e591048f57158c30d47918a824a6c8088abf206d1d9691f916d1ef640248b1475ba41e0a023a7c31b09c10cfe19f9084855317d41cf427f84c6) (ReplayFast.packedGroup 6 0x2916525852314893fbe29382969fcf26e47bcc2bd1349113e18c844e8c373de430d4fd7857a2a82788d17525a9370689d85ae9b3b36746e0900f04ca0ce47884f79857a3de2626c18d18993f3e936801d23c92ce659a852316713f362d5826504ce40242764fc7844601e257cca9b0a462a82453caf30a462be2450c8a10a4a4a9a450c8a70a4622824f4c0c113c6148c4f44fbd86aa176c970816b084d3c3e18d8644939716fc2e089ca8f833c3c3e04fbb92de0b1453d4fa188e203640e18f9186720cac0e491029f0f0bb40c981769e3b148c4634eb786aa4772581d125160524de24a8f1c8383070449b4e65857e3e8269dc06d0f75268e12a830f1c4207240fe48c7918e268a657c2bd1261202e291880a91af235c7c84a6d857a29b2415c5bd1055313615880cd24692c9616089fa956303646c7827d139b0ce4195920e92cb036469d47fb8ff62ac464f8a1491e324440e781bf11e1244613d828301aa483a478cdd3241e09f2475c3531ba522fe900921f11e122be45782c7057a22fa457c99505822302255c4ab052222bc45848d991b223822afc3b10abd236616089f491ab0b044f9480184ca2002415c5bf0b822732316c55312211226244816d214515264da82bd1341150e2a182bd058e23622a1c8ed05822802274c2c512510a5e73282c711a9074e8e989b483830af44a540c18182176414b85b30996150c8588cbf21ae45b40e981c1003e09ac663820f1d6e0ccc1b941c18a86132c2d981c0883b0bac20e44c9814a037a055c0ab053d0cde01e804102c10c16101829303f903e619e84e88183030414b8337197d030606082970c5a42c40e880f912ca25a42928963052e42c40e98cbf0a8617740f684c9207e15541828e2f0a92482c16980ff257d03e614b8cbf063242c40e884cb21ae18b407c88bd244622ca35cc55121b118b63168525052e0b2c16284cb21ae23ac5928cbe8c5b0a5c26590d70182470207cc2970bbe16cc2658543216232fc07c90d722da07060e0925d061236020e0c1d30382008a2a4d06122da074c01142718bd21d5c35386b921f609c2053c0a715d9030614b8f87052e15240608f19078a1d94626862d087e10cc85881f703e203fc657829b02da059c0ba80af20360382060c2970a9245b43b2801701820cdc711882b018e4a7a7d1c2ad040503062f180c108860a5c2a4876501f316cc2658fe6818320ac14b85490eca0ab407c80c1024b0634092482b852e47dc14b882b1f0f074494e4b258bba07b41ad903e82ff225c0bd817f1031202623c8b248e071c0c4044f018bb20bac246861c929b0b144ab4837906e3c0245cc8b91f0e253245cc2c511713e4647582c113fd290e15e8a429f1f1b744174f8990fe0b0c4ff4f87857e27fa41bc2c9058e20da7bcc2c310f927f615e8a2891ab0b044fe4297852e2352639ca49057a2a7a46acc73058a0af449b86dd058e2352639c9fd057e252c36e8c72852f3de42918297058a447c36e88d7857a0b1c46b4f798a460a5c4ff82bf129a1b7416088ea92e30b144b84f77954a0af45274f7185920af44354b2188c217f2581cb21160531de1ee8c76836306c429d446387ae118c62280a308b93dbe21983fd0852118c24b4865859221927aec48315053d3e7c8876c9e8f0c645604f3d88b217e42d7482f905e0b2416782c31191234e16388d2914b036c4524f399a5204346474f318b7611ec7224f298bf617d42c44f258592211a14bc2971e2f17740f68888942f0af450b4f0190fa0b3c47442979e020a5c29385231542149c29182c5131a1b74486c2c712193c4619580229e17148c7854139814604e2787c2c50fdd3c2e1628aa09e030a5c2938f011e053c1e88989649e073c0c49dc2c5057a24ea781ca01057e253a68ac2c512e5227e8f38aa8852f227c2158296914b0324011489f913e2a6c78182c91141227e2928d151e06227c16689850dba2292781cd151e062bcc71487570d4e470c4c392f9054e49a40588fb115a93c0e29286329a2b0a5c68a8f03086629b2781c2971a2a10cc15e8a1a9df70b143f54d159a2a3c0477d894b216a29ea77dcf011df5345614b8d15087e1faa68acf011a2a0b143de4d15887e0a5e14b8d14930704dc4c14f018bba098c153890583da486214bc2971dfa149497c86dd253a3c948eb890505824272267c4d1099d3bf63308efb858a0af449b4ef5818e34da330c66113f931ce16088e8914b0b3c482489182024762330c2bf129510461a18410899f07b48cb427f839e09fa229c47d20f90a5e14b84530cc2133c14b84528c672a6415e909c899f28ec36e863288a7186c43685251dea13440f68453099e229443e835505b2192444844538586186a14bc5d91df63bf466a92b50ace13446398e3b1f9e197429c84530be617dc14b85ae9dfb21b42928ef49df71b7477bc61b057e434277aca990592227a774c3df21253b6e05180de9a7734ec94f4ed986e214da764c07308e60572762c54b20bd38fe0769044897711ac25d444f88e6113a71bc02b20ed367e2b185411c7e38da094c12922ed07560768d2c83870ff46cf83db07b207540e180228c4317542b386209a1711246854cdd9d8a33741bc837719b533766f6837d19b93b1666f8dff06f637ba103c20702bd329e65390569d7b061464a4ea982e2109a753c16b2509))) (q (q (ReplayFast.packedGroup 6 0x2b9a189c5a7028e23c41838d8f0626006c44380791eb2289c21384431cce0f1a513c1651a8e09dc1014a1b8b8e181464e876e902b289c16f881513ed221e0a388f1060e0d8243ac51909033d6410041d786e20c5a0a3c82f03ae051c2208481087e051a439ca4d057a2a8a276ccd9190e362c6f08de30062492a240c82f028e12040a38423105e13b42a98fcf1f4a0ca42d585ad1f2e0c5c1a98c3889db20bc0e49077028e108c41785471f9e3d2c05881c924ea3e942d585ad0c5e3e1423a83711872151c29b855506a6080c18b8245063210c4276861a906b23744e9860518e516fe5368a1a89db20d482c84ed1f6a219443083f30b7e1c1437f86431c5615e43028b2a906b2b9c4e483f30e0a190c2bb886c9023204456f4423839e108a414c1ef03fd1cee1078f3e89631cec41b88331d0a12a641a8872828f1e740a39061087a20bc0e488751e962bac01d899f16523e942d682ed10522b9c215927918f212dc25484b102c6116c1b988869053051c4178f4b0a8e10ac93c82ed115620a463c48ab897212c47c24829828e20bc2a38fa50b6e12bc7a586f120c2072443a8aeb0076267c2159279045a075c13285ab11ba371c1b08fd30a6e2afc59084b9211a23fa054c0a902091eee59c8b3a8e071c0c302474386a2109a276cadf164e2bf47d48b3c88cb1484414434d9c2a35ec64d8d2f01163b94244864b1c2e1b8c1af834d1c21051e7db9061050609ec400887515d616b42d385ab04ce00ec41787bb03fe07bc0a3842f0bde49e42f985f5045a13b462284650a660f1c3ce82ed032631e43ea8fb510ca2c9416182c91ffe03b4502887b0c02341a276d2790272125c7c3414789da080c122844306aa44b41b085550766051c57388ab15ca1d0c2e38b24828f0bb40a39085211a064c718901c828f064c3ea88dd028e4236293886ca10b0bb40c987a51ad13c7646e8f1d15cd41867db8283086610dc1fc882f20c241de12a8202a0c318bc2a38f84a0b321b47da8ecf9d0a21823eec7f1057a1f723cfd20f11163b3a3cbc7970f3d1f9e3f3847b0fd141560bf87eca0a735842b98d7688c70dc42314ecf8b5639cc9074cdd86a64baa59ccb390a4a149c5984b119d9e2c42443ccdd14260b0c44348ab91560b0c52a4ea98b4e16b40ba8ea8a09b496c1b04e7386da3cfa58cc4d70a7d2c0648a82cf11552b1e293852515a639cc58548ff992635c40868d2c91532b1c47f8b1908f22c02094c8a915fa20a44f68a51164e04a458a4b2b876e2caa765c5a70b5a3b2a6b1cd631a4540f6197828099db011c3ad497f92fe043c0868cec9dd313448778ee9004531469228c50900b03b44024fcd88de0e727cbc36d1f9d37f67cb84f709f237f27cbcdab09ea36d279bc5690a713a4675285389b83010c26446158c2a1782594c01f0036037a575cf370505144e2db80b104ea3702000c029004e0002277c51309dd2b9645482c314a113be5758b29090613ba289cae50a2613ba0a3cd71028e3382720c27b04fa01047204ca1a07a392243ac8750505320605a872b8a4213043954c4b8ba20acc2f74917858a245a592cca1209926864cc89a11c6a265a473c7271f26239c2714a77876e1ff497e857b250608dc748444fa00241fc058844e91cf0c6459248d391ce0af4469433b990212aa196c071066a011a0ebc1d71f2e09ec196833b241d299e53b8a66979b2b241174b25836a25f2473cb2511cd1d964fc82c111c915462a88764889711e422549ad9f9a26b23cccbcd05920b143cc495f858a257a2c9c593224105ee0bd888094c329c46568a608fc743ac62587e29ef7035c0638f7a994f415c69c839a92fb329c35a482d905a414a424c97d109224623d4c2c910e11a663d486991005235612f892a9197235415e82c711953b163128ec49b1318946c44f479e8e1ae27e6c2c910b13f2e162891e92fb0b144be44cd8aa23f34266483585920b1c41a44cda3521332780c9191dd70afc4ca4eaf85961ec2650c2c9057a2152416c2c9058e20b2636c2c5059220fa629c31912c927c61628cae8f2f0b2416387969133189465048819102061444c47a58f4a449c8698a8e867f16b419f45bf8b7e27c2244c08b18a50fde2d38488814f0fdc05348698c4a21a2597c6271e012c260278eea929301247e5469f804e1a7a232c46518d924460158b0891bf027475748d986f22cba304c0910c11071e0e38910912b49e47534849859623023d2c87d0f4a061444a47b79092210c3db817d1291212616490cd109121d60218f3690cb427c43288748f5f0b1c15e87ae8dcf236416386e68f3b237c16482bd0f391e7e3cf82cf0f61414e42b82cf118141364ca82c310ad237e3cf82c30fa521ee43d82c313f521d684f89f690e723841678874906720cc43982cf11bd20ce16382c91065412615e899a90c321844f982c310e5411650f82bd14e1218616482bd10c140fe257839e865f16b413a832e8ff71fec53244898b5a122493d502d80860d0280fc18f02b5407644e8d7aa0370ce4195900f0b6e273488183f72129235646a88dea02b01bc02349c993923fee90182dd057a2662519c329066a28ca7fbc4d323613fd613185dd054e07b415085b702023b348ec4ff1839e010c141432f865e0cfe13288a5067e483a534c0ed2522394a533ca6914cd3f3e158920f1f9d) (ReplayFast.packedGroup 6 0x9e426882b10b6e176c1aa84c90a3600ec0fa8468826302a409882b30b6e0c4621983f90c5e0c42098c2ed0152134415982b10b6e2ca409880431b820d0406f8edb0bb61514050882f088622ac20484ba87bf27243e8864515cd04c605482b116520acc176827504f202c42db836106aa110c93c84990262151c45584b107ce118459084a72542037c01d817708ba178457384570a120f7c436861b0e0a218222bc4570f3a2c944308c3b10c917864e985e90eae1a9c2f08fb110c917862df852720891176176845d13921f4462c8ae688bb385c6c98c9b08ba1d8c70c43e787ce2afc2848f628963151c4558e47097604e4204c4a702ed04c605482b305620d841aa84430b6e10242588ae702622c02204c747081104c61a180a904ea09e426882b3056216dc2f08131229d1c16382831b0ada383a2f0d1df0b4a1e5c41684a90a261bfc35f870914d2224a1efc3df11190d361a68c9b021a34ba234c1df105d070e23481c28a7f151c96c450f89a207ac69244eb94e60af4510448189a207ac71d850f1a7214fa235cfb51d9e186a13ec27d095d10262358545207d0f7e1648a72869f25fc6288c42862713b401f8206862317f413ec547105d09de24084ea83f7317c6bb8d51069e35d20e8c3610dd60d5c01083111971051e67f8d791a9a19bc64c4125824a0b7c16e89f2824b265c16c89aa8153051c092846d0b6e2ae405440cd87c6116a054c125087a051c13b827d015207ec47880c50bc2036413d81d10162073c0da8fa50b6e3ae48148ddb07be03342048312819b03345734277828e23c4092846d003609dc054857984ca20a2066d18d1e3a0332297c9bb0fe223bc4028a7e84ef09dc0e484ed840e1e7c03c44d3865215141b683c1035902a60a380a911e1120616082c7140502a61a980a8880b3fbc2a1419195ce237429780cd8bca10143ab40a9828e04940c78125032207ec0a380cd04fa03647d384d31ee602c47d2827b01520bb424c813b090238ec73984ed07324a8c6438d691a4648dc66c44ed85da23fc2bc8c7889030bb4279813b0402146443a82450aaa0d8484c8319060e12041cc8c871bc237946f188d919b10336092814708da03340a388f109da3d2c092814700361c0e3cf862b831e01e47b044b5993635ec69784b51a0113b61a984ec8af32b9c46e852f8a4e150a276c277040609140fd8267028e0364092819125d6063c85885550162041417684f308da16dc12b85471f0a12bc253836102ee0c64183814d09020e64276448185da120463c41918c56312a066c0cd032214ba0fdc42b024905665388a7321fa29ba092c14711e204940ac801b003e00842a08e91041e3e940e4825519ba07bc0fd4159824a423c2bc8311028e04940ac87028e0b384c26f8d948af3049426b85790e0714dc2a3888b163119ce55382bd14a115e618384ef878e0d8222ecce51c2e0df47084409a31a0a0c5638542880b1a9c46e89c922ca400452c8a0905b22ad2141d1e90eae0a5c3739165119504960a388f1028e04940ac802106223f4c1418cb9039209540fd4283824a0d4c2b44159861a23c2092c147024a056414183df810e0c2e47884d70613222c7394283865223c20acc125028e0db4478412582b204941418e670b4e168c7d2827b037e32e2141c125088204949378159028e2ac41ef8ff106820c2418582830ad207242db8c4b0ba217cc6c04283824a10bc9378147156205641ef8e93020a3fc41a0830b06120c642db828304f6169c2f785f30bea080c6c08211048a02c42aa82ed0a7a087c2028409029205a422e8de709de15e438185c50b8e41244d745798c0619cc1f987050c8615e444384791f71221e52082bd152d19ce33982bd1445180e51882bd1501102609d815d18f204d40b7880719321cfc671440581620e644e487d107960fc438286ff0d4e190c71587110e3a10140bc814908ba180c2e284088c071f4422684a1093e11e47dc84ee88133f045898f5d0c0510163e889c902ba049c09a816f1a5613bc2bc8405081211341db8ed1156911365208a9705aa277a204cfc1089a2c4c54144058b8a10242e68405198a34d41bc89c087bf221c13d827d039e031475283df0b4a17bc2f98fa50847108c28d8c38884738ec29e43139212150c14b88d71d6a4802092c31302b2051c7d385ab0b4e16b40668cd7084616dc6c081250bf605ac8c94a6d89ae32e2443c5ad0b560f7e18b88f086270bb40ac8555028e23c4010801f07be3e940e48f4b0b5a16ac83980b1062e0c6480488290406490427982450c5e151c189821f09da120646e8ae713920fcc38287070c861d7c2bb8e271fcd0f7e0a38ab108860f7c0ac84810042221c1858cb8910f135c18b44818ad2006c00f8159028e16dc2698ab108860f7c67490930bb636042fd848104ee468c753816f084d120612b820282b3051c0ac8cd711e2006c03c8c4c82b312040ac8fa50b4e3d2c0e4814711e214cc176842f24f229b42f785f3045a054440ac14d02ed12060ac81470a660c3c7a581c90a6618bc2a38313845a055c7c24159828e23c41838d8f0b6e0564814831300420c1c22185d109011f4640a930289030d840f78480862716dc0a388f102b240a42ed830706c23d643e84159828e23c400d831302de221c03c81691eb2080c13b815894db0dc424b4a27a0fa)) (q (ReplayFast.packedGroup 6 0x291c51084c10a42412c164874f063221bc4be8a1284b329cc54e8a030982148482582c30e9e0c64441897d14c505560ac81c901520acc056918d02aa1eec7bb825914a60af455442598bce1d74321875704b20af45118a49204a32b41648319142a25f443842598e4e281454f8a7505861304442874f11ce29920aac0ad231a05640e480a9056609b40aa825904e60bbc291896085df0c4c2f3875712c21c9c177431385b20b744d242ef857a38c42aa8d650982072450f874f142221b4847904b00e6374c18c8cec84e72be44dc8a0114e22a6c2f3900505be097c26087550aaa41a43658a6108ee0f346c18a8884b33f5c5254155a31a08440aa85251d8e155c3ae8e310e66190c46e85771d7e13048128235220200e4281809505de065c359415582aa149c3194155918e46342f387570eba1d543218e2b02aa290c16482bd143a21ac6568cab03f6283a0aaca9914de27fc0aa82c31f264b740fdc31912f9056605482b304ee053e056814f117d05560ac8cad14bd053e0aa918d0bce1d5c3ae87550e4e1ccc3218e2b0a860a5c46b814f1f6505560aa85270a46243457c41559fc214944838af8829f13043ac85570a0245fc86d85770a06013c11f821905de1de492f4147948e0af454e413194aa0af455540ad81520acc1588131015a09cc0e482811b3a16b42d38313028e2b9c46e89c907ce09cc0a388dd015202b409881c9050216b42d382b3056236744e48ae70722155412c854709a216dc1aa842b0a3618bc0ee81f51f0a41040ef853f02aa01b4299875b062e0c640a780e91956149c8f785e90eae1d5435386bf20fe0a3c4eb414f91ba0e645738ecb069e11dc5138527089a47bc8b78aa8828f02a4056813104e6072414083910aaa0bb42d685a70a8e0acc1588d9d04ce096409d84d10b6e051c0828443093211b445584af203e3e147b08127094e01b4379875b06a6146c1b081f50632240c25a820507be274c71785e90eae180c36386a705762b045114147815202b4098827303920a041c8855505da16b42d383130a8e0acc158825909a213cc2db826d07fe0d54215851b0c5e07740fa8f852082077c0aa814f078e07ec1a680e902e6051c2048d210fba0af40c28a3e88130bb471784090c8e374417a89bc869b0d541ff825905da13cc1a6840907bf19cc1ef87dc881338bc20485c11ff20a2a204c5490a4e27ba1f3c7d113a617a43ab87550d4e1afc89781250ff627021c8c26704ca169c0e484d10a2e33740fa802300da077a189c1c909a211cc35a8e5f00e628cc0fa820b1eb509ce09880ad062609cc4b2847106560cc48d1813323b109ce2db8313037e02a41398131015a073c77482b30562110c1c8862a87bf414c1ef8468872302b405482b3056216dc18981bf04e604c40e78ee9088611b426883091e2a476425c813302b50c4e09880ad05020c4c4e68964862704c405682810b4e134413e80a905660ac4189920f06a6146c71d83910e06110a1efd0530ae61b821c8c281241e10ac27783070a7a17ec2764313826202b414082670b5a04ec05482b305620c4c0828443093211b480f818f024e23ec1c88ae7073210141a7439185da0f9c202842508110c4e056813105020994107801b09a209f41aa842b09de31dc1898373189109f6140826704ca11cc1848313202a008a056c13101520ac441781c905020bb42d6826704fa10a44e68433020a36dc7b78193015a05da13ec82f0a8e072409882810b4e16b426880a905660ac42db83df0722110c257827d0a220d84519846088d333ac64b427d905e02a415981c902620a04133826509a242cc1a9802304fa118622b845d88ba0af4161888288af11ac436439187be20bc2a381c902620a042d385ad09a202a415983550856146c31781f51f0a077c29f8533072211d42488fbc872328cc1c8836087bf20bc2a381c902620a042d3826704ca09642d684d101520acc15892bd2332145c7b18cdd040a110c08281dd004622ac13e83730916118422d812708ae0e6446e87d513920f7c1a7831b0586283222bc45708ba0aec36486c30f3a2c94729886488bb21bc1648a0288af274c2f487570eaa1b1c35386bf05760a2c4cd89990f8a332442a4311857a0b24437427d8502169c2d68a3300e2011a0c8c4d10bb60d5426a851b0e7607cc0c8833506c20e2402341918b6e1e7c774413181520ac415985b704f209d409880d901aa06442a3850f1dd20bb493c844308da22ac7c284a704fa07d440a81de84fb04c405482b3056216dc13a80d504f2064428785471dd20364221846d018a3e142538e1b115612bc6e9835324f20bb405884d10a32146c2aa85b902ee049c0a681df048a0d8418c827d15ce102415e831088132aac53f860715150c4651b8a550c0e28ba13ec5e90eae1d743aa86a70c8638ac41a857707e641120c8c27d0262031406a80d9015209d413c82b1056616dc20481eb03ea23ac107831101b2031406a813b01620d8403c845724f2110c24c846d094a12dc70d81910a5e1096163842483230bb44e98191080a0f9a22bc5b71dd110260548279229d0f9e64d8d7b1b2638dc69743118682120475c427d826202a413a8279056616dc2398f150c5e134c6e9850f04f904c62db80a905660c44098427d83d6453a098c0a905620f9c15981310b6e09f422143e78152) (ReplayFast.packedGroup 6 0x147c010830d041e2c62126c4d10ace175471d865d0a7205d48c241ad93c614944f04159a13a2912092c0eb156220ba08ac3d50b6e09d406480db022903ae07582a7015a20bc4b28159024a406a0acc0eb105e259418c8297204a235a0aac96501b20cac4e691d905010456752912a81d70a9c05682b101d606b408a824d0a8218942db882f2082367c2d385b90bae0a04058815914ce05542f487570d4e0b041f789f482b317a43ab86a7057a0b1c46981590f5e3af4468424d854e02b40758ec5105d045608a80ea83c72a1c53787ed25f621fa0c8c5411b9503ae15380ad01d616dc2a182970dce078c74288ca81d70a9c158882f040a150c20288d3052e22bc37385eb0b8232ac3ab87550ebe0c6435387130e121c8412682c1057a097c3d882730eca055472480eb0162238c260819111ad09ce2a282a7015a417c3088d5b111616942d483e50a26476413e424d99560c6415388af0a8a02b4158824d0fa62324139876520020f3472480b1224227dc0c8806f11ae1e7c8e58ebe84e715141b78e4710a60ecc46b90ad04323afa126c4730a8a0ac416387af030a12841d98e47072a0e7c468836300de400470f879f0162233c0c8828118c2235a102c405052e1b9c71a88ca83c7151484041ad83ee34f20acc8f9200223ca0aac8c111ca400c47041318c16423a092c1f319a902b66cd80ac81d70f3483140ad815a03ac37880ad022b20bc23685b7157103ae05482b3015a04c40e4825501d62b9c46e8259022a1d5c3af8721024a0bc415e82c90942127c3ea83b30d6a055450a8d9d0b1627242b08f1d22c9055616e8f9508fa05544ce4125815202b41598131039209540ef80eb15ce237408a87570dea018c0928a0505861f5435a8a65035a40941c18e79118d049605482b1015a0acc09881c904aa0c3c0758ae704b209b42dd812505be2c940ac907d1c8a15548ab415984b211f44d8815598ee1f42092cae704b20e6408a875f0e42078c10889950f0a1e0c0aa82e102761ad431c82d1024a199c0c1815883c74a0c23f907c82b3128424f83b91e8905564ca82e10f061e1457385bb11ba09641cc81150ebe1c840c987d502fa45e473784a11f2a1f4423b860124be27e46b383dd0ac214cc7c08f1d1996049465689c8822b17a48c6820b13a503ae05482b3022a03ac51f82bd152903ae08a80ad026209540e481df00c60c3c10280a9056203ac15e82c9147629044338e610d6a1d5c50586f502aa40941c18e791479055618c831b12ca2862075c1df00c62a3c54b89fb13661e3c3c687e910f6199435a8a7914b631dc541825f0b761da47178e61051a1d5c3aa80eb0d8e1bd435f82bb0516111c224824118ba41941c184c10986078c18e863a822b04c40e480a905660ac408a87dd02aa0af41648185134e295443785c71f5a11f423d8a2f18ee28da0aac7dd13762aac501825f058638fc4418a7f18ee2a2c8fe8641137648ec3b686a70b8e3eb408490011b3a29ca08ac0a9056204c405682550392077c0aa82ed02b20af416481150fbe28544388a491352061471387570ebe1c8425083b31b3a162c8ff856122ca148c5274115857a08443b48e2f0c92398423d875f0ec219fc39086d7049a09cc0c2811509420bdc65b878918ee1e1a139c7d918ee1f5a126c2c9057a064c3ce87770eea061468d8d6082b302a41588131015a09540e481df02aa018c0ac8a9f14ca28144de82c31c4e22143ab86f5035a40941c18e79154906b618c831b12ca29d20acc7690c92056459289af18ee26c20acc0a9056204c40568255061e07243b4864902b239843af87210eaa1afc3ab86c708f616ec717820504220bb42b5826d035a04ec139825f051a0aec14580eb048204b434286890d2e1adc1268d871fd631fa139c9f718ee27e20d6c193035a097c14581dd03f906b642f87850f0605f46b08081094105663ce87e518ee1f9a0aac21105da01cc0c9879d164a389c3aa875f1c561c840aa82bd059206143bb88710eea358424f84a123aa38ba0aac1590ed238bc91d84770aaa360c350413181520acc05682b1105e04c40d68ae70732096445788bf02aa170471390110ac2082c3aa8e3b0fa21c2428c80ed08fa104212cc44d260a311a0d6c0a9056606b413b420b8ac213448cc41ad826220bc05688bf11a61da4717864908ee11ec2aa8155202232f42688e3b041646642d286f311f1055614b88d70a4640946298282826302a415982770262204c46e882f015a15042398155231a231c2f48ebf204a1d5c0da83190d4e25944e483c3035a391c1cf836d00de483c14080b120020b1c3b24155815a404465e856109a238ec10591991a6616e43e885e91fc61d5c7ba827d0d4e47244e44131852e02a405682ed105e04c48c685e90eaa1d8471586d7078622bc46b88bf11a6148c81287691c5e48ec70b83190aaa126c723858b0eca091417b413185620acc808856109a238ec8cc8d331fc604c20a7c54b07860cc493341319eea110a056cd9b01520acc09880ad04ee07246ce845c815b04c4056814f03923674436815502b20af43d44159940a0b0c44241558422055429285571d8e1d64718875d11ba1f543218577058645fc16482350f061e1492f41559ee23e22098c0ad01520acc0ac81c902aa21cc0988ae70ce6436c3b687710e4e190c12c82bd0e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x45406482a7015a16dc08c82751d16070c13a81c901aa03146e98ea5041a07640d94119822a151c0e480c9054e02b415980150b6e0a042d5812908ba4bdc07e81d103920a042d680ad0bae077c03684950e861d6a064c0c90232036413c80b1054e02b41598015022a13340928255040904960a3867303c6049208cc0c905620acc08a81c90502099c08c8155088504a612a8d3c8233032408a82a7015a16dc2a392f6819304a40648275016204c410481c90566005485882650a8e121c139820d25b503261538129023202c40988209039202b415980150b6e42c409c826d04ca0ac40c9854704ea072415380ad0b6e121c06492db1d4a083471185af039e0fe47c2426d816242c42a38db904cb0c4409241298262072414082a7015a082409483f705620acc22189cd1b6d082615389a282530acc09881c9002a0a9c158828104ce04142d590d7015a16dc2a38265032604a4104834f0fb909962d590d71b72030a116c5a319a104960928aa68413051c2908872840b36242a68157045d078e15e8a4d14261cac51040c381862b9207ecea702e203f20e1c2b30373005422e40c391460c44061419b8c4a3e72098c015056620ea092ca9d1546298c3958a72822b0acc06dc01504ed034619c8db68187220c3f88aa314c6320453940a58a72376429d407182e6187200ac5b70bc6005436e81c9015a151c061856709a201c413d8f4b014a4204847833f241e03448cc8442814b00540e4807104f616b436e80ad0186159c06d8e3280e3005436e80ad0186159c6b284d10baa151c0e485b7022a423c66a81f5045e01c43ad80a50045045600a86dd015a030c0e480eb99aa38cc07581f503bd03ae2b38d6509a217542db80eb04ea00ec66340eb8ace0a042d680db89261884811816d0bea116a061c0150392030c13d82650dba20a2061c0db022a03ac0614115802a1b7405683871b1103ae00a80d3839201cc72f820d01a6374c1b68329010d034e2398dcd210d030e2db80150dba02b4061854701b60ac407585d7039204540698495026209d40cd801700e20cd411681c3037204942f541c382e2483429886f8837306e42d481c306ba109a0dcc7570d4e144c7da419b8b6e005436e80ad0186151c06d9081056203ac2eb81c9022a034c0c9848f092a04c459481f5048a20041ff821104da008c56884c91db6028425f842706860d6c1ae817705a6070c09281930bd61d5c3ae87270e6608140f185bd0a0a066c10486ab0d2e09f43d28fb51c72412c18f81b884fb31947f58d5483c71d8436b87570d4e078c0bf82f6840b34746c28da318fa35746a1810d251e19e47f541c3843e14d41cb4131865a04c208ac115207903ae2db80150dba151c05680db21020ac42f18443002a1b7405680db0392403c19784871d4a070c0fa8d2501d5070e00a80db0dba0cbc24380ad039214fc10680ea82630a043ad85ab06da0ca48d640eb8c5a403c1978ea5004604c491440db802a1b740e480db0af209ea06dc0150dba02b406d8d890ac6095479440db81b6005436e80ad039216dc07581c304ea03540628e8b1d4a374c895820d206a07660fa853e838703ac06d80150dba02b42db854725ee072414085ab038631dc0e8c54703a2087c481853d157e41320e8c2070bea0d9c95841c3802a072414085ad0dba02b42eb8547045e01b43ad849506a23aa421380fd1d4d03ae00a86dd015a16dc2a380db25ee178c15884431f42005206dc0150a8e072407580db04aa2f3206dc0db0186115a06dc5b7002a1b7405685471b720ac407581c901b64b6c10688a508c6045441580b1018604942f487550e12070a0e7c60d0c1e05da0e1cb250f3a219439181c310f605f4724887883870af468c40eb802a1b7405681c90502169c07585630c4a39b207ec5f5256103ae0618457002a072414085a70b5a1b7405680eb07fa17d473a82b1002a1b7407581c3032607241408267018610a408280fd024b2284161815881fb0d3c3ce40eb9f220052069c0150dba07247ef853e818747dc00acd9b01d6081400a85651e2e02a200ac0d301860a0c0e781bf040a09f413180eb0b6e03f436784d7002a2294734401583a207c41858e3b0b6e073c13181bf0d9e16a400a40fd81a60a0c0e781bf04fa03ac07e8309019239a207ec0d3018608142f185b70f8e110a069c12501d609f414180d301fa07460e781bf04c616dc2ef86cf0542135c44840fd840a0a0c0df81cf061e030c2f18c6f03a1034e09285b70506073c13e8263037e034c36784d70b5238ec0f880c3040a03ac47880158bbe098c7208f8b02ea109c1ae80150b15034e102828303e2030c2f185411e32110a061c0d304fa0a0c07581cf037e39a4061830881a709f407e80eb01a6076207ec2630e8203f413f80c307c205b405741d9857609f480c81d9018217943ab88370952459441941d787c6075a187ce930682497453643099d4a0c24011427f84fe098c2db86f703d20bc675286ce85df05b40ba845a85a33a9476c80228577081413e82978bb20bac3d54283a53a09f61028283015a158c9798297037e02b42db827c852f02b431285630b6e3e747f18cd10b0a168c22886188507081405680eb1d0609ea13ecd9f0b4639ea139c4631149034e0698e68840b03ac417812506160812126c0ad0baa159c268824d11e2) (q (ReplayFast.packedGroup 6 0x3aec79d43dd82e6318a1eacb890bf90f0e1f1920900450f0609b83e524f908b62a3822f1e3601b411640cf819e206a1dec0ef20a90ee6573811911b90e6e7108f36872f1f343e483b70f9d0e4622a8372870f0bf41bd8b050cae019a1c1c5a90b5602ba1c0c3fb15d90dfe7cc835f09e10db61498e2084f709ec4c44367802a0a0a009c0150e5900262f180c1056900161d784ff001240c4009800525960d2a1a8c08b1dae3b9a1a7c56d07790d362228496868b008c90591ea86870ecc7bf433f830a398a000c00100a50cbe2d185ab246648c2168c8db11890aa67f2858883c70eb41974191899641420c5c093031505fe027806107523aca0bdc5f3055103be083889702fe05f454840cf910205f40bd8a92818b107c08240c3818603042689011197a15842b280c5111214540d4830d019e04643c840cf87ae0a0401181d706b6031c7b740c5818615842a085e30182404406280d901ae031c06782b501de0b440d481e281df16e406185610322159406080c5019e03642f4875f0e42046407785db197a404455f85191c7609542c583b31c861cb407b849d030a4602062c5a5253e1584808835b018a1462061cf17002a158480885e301860314865858b08723f9415a81fe818b38ec12a835f0b15030e2b282ed0416274c0628015197a0d8c2b090110bc610e415a8de91c1a09641cc87d1048644a40f181a91c7609542c58dc91a760d746f985611c1a10e410580c50a8211c469b80c724f20b44696883901da324c18787810185078e2b090112196078c2c54339991a32442248c54863b0c745818af6814b0294249861f08ce0352052c00d0a82158c1b9888b01490c8e1e585c308fa343c13a91e10eda1dbc3b986a70e1a1c847d8840b093e00dc784834506450cd623e83cb109d089e9518227094504c63ab87550e2638ac098432f811a08cc673432d87420ddc3a5431f8ce21b8c20383ad109a41e218ecb0316210c4e0b38169218d0c460b2816709c90c3e1d883af1bf10c2e63584df19110bde2fa91ba84ff169413f42f1803a005c0ed42d39b560eb46d842c3818238c2141c28321ca24f215dc5b1057502ae05585ae839f073c82b42bb8c4638f2159c49d1f5643d2158c94b030a1ef2155c1db008a45a2153c5dd24310a867d88e5522f10a0e15e82bf12a109f60f6801504fa3f540ff41bd84d206f2140c0d706724a7a037c33500de3bca068c0d701a109fe2d6921881fb05ac07e41259b6e035c0638ea5024909f613580a104cd09ee4c88521131d09d67a78d0e84e71c1c1f84223844607fa0dec1bd1a6109b62a2836f1871099e0f6915084cb01040ed424d994e15f4847422d841a075a023c06d03960ce406b804683d309a40f49218823304641e180db0232035412a900b073614cc2c542059de23b920e7c07308e63f0c0e7815c8233046421980d50232036c0c78015087e01cc2398fc302ba028c576899e83c73f940ff4119802a04642938f0283bf0db4011411981aa12ac03981df06de046477941df83be035425585e3056a151423981e31eaa0cc4317808720ae0db4104820506ba4ad2104c1bd03963bd442e41e38bc617ac0ef80d5095601cc15a8545041208140da81e31d7e41b48708ca9130108262688c0f1c7a110c95b862e840b397c106882883c701cc16282bf21c644648bd89f883bf03540ef84ab024604847e141df820e0dd406a84ab042201cc6498ed319c1076618d901707e5075e2338e9f1c3507461b6832909ae46b20e7c0a315d9072605091ba83871d7c390875d0c861d5c37a838114ed06fe2b192f28263416c098900c8373111455f41ad818206b20d9c7c3059a1eb2066c4670199069600a81a482ab090c2af41478b8a328a09cc13b0f6904c62aa92468253255415f8a06822b0f2c7f941018b523dec94f40fd82e6425a06dc0150955034e3ae86430eae1bd406940d5802a4302069c37f0ffa0d8c2aa8f82818b15042b08dca8187023476040ad8b9a02b201ec03d1f8d02b67828e4881530f041b940158152030c00a8c4b0c4602b47fa82aa802b005406180a904c616dc15381ed22a23b3408091e4802b005405681b9022a23c200ac0ad0152030c00a85b701a609d47fb845d018a03546e981eb1d6d034e05480c3015a036c0e48281037203f424a8eca818702a406182b31896174431180ad04c62412061c0c301a606e406d8cd7088504560548567049a33747d240d381a62ac40dc40c3818602a405680eb8c4e12346eb40d38372034c06d81c901520a9c07580ac8153045415980a9026204a436e830a82633e3c094c115237e02b208cc35f073504560dc80a901a7034c06d40c98bb21072061c6dd01b502a608a80c30b6e032408c80a904c64be494e80d5018a06fc17841198186051c36e81c91f4a030c2bc40c9822a030c00a85b7019202a436e826325f203540628ea511e204648a58276823309dc2e9914720523d442f984228193045406185b7023218942a0904102523a0c064827a823304e400a8d9b237e046415e8130828f00548df8276827304540618ab0822b030c08a8f8f015104c65268a2f1426291c5288ca5144104960eb802282332a9c54e8aa314c629fc6528a72822b46fc0dc40c99b3e3f8c11640c38232032463b8015022a072485882b3054e02b4064811910d20ac421480c28233) (ReplayFast.packedGroup 6 0x24c24484071b6205bc69f80e50d0a00440ff8075027603cc1a840e598ea004477740c59b5e039463a80c5022d03361ba837d1592333a062c011028236a496186550dfa1944348864b0d0219c46ab8093007a02c409d8f43199e05340ab8d3f00ba062424d8db107c605cc2218d13018a4a3c94680cd1006499472741419aae045c0a081f91a2505061ad8dab18ea024c01e801109120ffc20384431b622b140a08497088a04ec74c928d02de34fa08bc03d025d03966d7803d002203946d4804306b631d46d5819b02d2037c08b8db1012e344c2038dbf20f1066e6d78c75011e004409d81510292333c69f80271e76192c32686810cb2019c7ed83751b5a0c1c2c681c70702025c944812c81cb31d40c98011027605447a18cce819b024c0088c75009200b496180510c9619443488189076a1bbc1238da5213207fa062c0e51f3500f601e8daf07d20fec1fa8da9085203141ba80cd18e905560aa8add104505562918464819b00445ed808f005a4b0c32686550d9a1bf46e18321064e36ac17c82fd1b5a36cc375834f09be36d46be8f570a1a32c2062c3fb1b5200f46d783e9002203346d582fb02aa31d401680c5258505561fd8da906fa333c6608ac91aae04ec0a68d3f18ea024c008802d2586014432586510d021a440c4849b1b6205cc68980f3857a04aa066c43708720fec6d483e9002231d46d9808f005a4b0c325864d0caa1a0436686fd019a0df41bb8ccf1b5a2b2455f813b029a111469f909702e60fca066c0110ff20c9c1a785230a4e36d43fa85610fed0316823864c807b0fec6d480f31b5a0bf406283e900220fd41fc8439085210dc63a8db3122235f40668cbf1b6636b40068cd5157a08041bd803d199d033606691ab199503ce1fd80c500222f6c1e383f9087210a41ae8437032236cc6d5815506e641c4079819b002203f468984071b6205d46d3829b0731055663a801107d20fec6d480c51b660d746d582fb122235f41e38191085210e41fc83f5062a00841b880cd002a33446e382aa819b004424b88071b6103161ba80c5019a355a079c80d1016203a066c3e907f631d46d4808b005a00441ae80531b5619343668dc2818b0dd41f48011066236a40b28d1306ba31d46d5802d1b861b6c02dc31f018900460798ccf18ea016c6d780111aae05a40b28db11a260d741af8dab05a636a420380cc81e700446ab80f318ea012402d8daf258e36a40088d57020e058c0b4816702ca34fc6d88da71a2601740858cf5044a33046d283750712023411a8dad05fa0eac3318b0480b7068c0088d5702ca344c0aa805b020e31d408584b919ea330474d84bb086603820d1c1550022355c083819282ab016c0088d5701e7054467a8c750216066202dc1a31b520d6c66780111aae058c69f81691b6236ac1318d13080e09a46d681671b4e03cc025808900b636cc0aa8da71a7e14cc65d8da084d30de468541559b6a37f42b6815484c700440b28d5683f300540d7c0a10701068e6678c7506fa094432686591e5e0b3c39e419982ca344a079c3a5018b05a46d84011802231d204fc21f041d00460bc8107021e318c67a80a107ba36c4008809f083e03140b582a71a7e3c8c3758da91b5a0d7422483651b5d027e008817907ba36c40878cf518c6028404581071b5603cc69f809f025e0fa41fd90971b5200b417d801501ba1a7401d8ccf027e0e1c32f8dad06ea0dca097c01501c1027e00a8171027634fc6d880a1011605e41c08da9005a06bc0828c71050a2b3414e86f30b72174c04f91232372110c6678ffd0cee0e1c1b98dac813f34fc1698db102f20fe40ae83e9027605c46d38dab011601240cc8401025e07e417d802d02e2369c02e808b0092098c1a5809f0c9a015204fc1a31afa065401082fb1b4e017436686351b860c9404f837509ba137c1b98fe90e5e36b45468da484c71b9475886cd1d66370c11a83751fd236920cccdab005a022c0cc41af9b520b4c6d580a117b60ffc20b8421019a333c01d8dfa83333da436a40f382f205ac631401182f20f746d8810f19ea318c050808b020e16b42d385ab0022333c01381af050a0a6413482631b4e0e046d481991b560b4c07981d182d634fa079c0271b62022c09f83871b5a049c6d380271b62012407981d1025f368411d812e83a3016c1078533042236d403282430d3506660508bdb083e05ac69f813f070e36b418686eb1962145c6be8533033236820d7c011199e05e41ee810f19ea318c050810702d649e406283ff1b560b4c079cd3f1b6203346d4804307f6038c90782f9060e0d246d686e5089203ca066c2fb25da0d22008c5ab0b4e05e41ee810f19ea318c050808b0092041c5ed803b02e205ac69f80cd24f203140088429099100461698dab07fe01746d3803b027600440d7802305f20d247588eb3046a36940e88fe8802336ac6d08e950b22004484540cd82d634fc02e81711b4e00ec6d880a1050a09a4131920b0206037417c813b019a07e46d0823b057204bc51284491b5a0c346d582d30c7904be15c805d0d5a0ae402e812f05d23a6493141f983f2083a202c049074a017c3278ee687ef0df43578f2e87cf1a3c32783e687e704b404e8d1287e3313c69f43e79dce31d21f1c41907c636aa1f2c3a11b590f8e1ff841b0912344a1a7c3a7069d0f862998db487bf))) (q (ReplayFast.packedGroup 6 0xbe00b8cf5028600ba01ec03f007901460628c74807f005c67a835f1b5e31d4049802901ca1a140b781731a7e344c09e8f0d057a4a1a01ec0011b5a00f46d583a900c2005c67a8da918ea05bc0b98d3f1a2604f4065403d800236b4008835b1b520bf41ae8daf07420ddc63a81e72585003e8d584968003005c67a803f1aae003c6678143005e0d740078ccf007e355c00b8cf5028600bc0008da9006e004401e837501bd003e02883891b5e00fc6ab800f1b62126c1d2809306ea018a007c05b1b5600fc6ab8051071236bc049801719ea10640b786eb1a7e31d46278445001e126466a849680b700fc6ab8051071236bc049801719ea00046d480370022013c1d180771a7e017404d813d00b61bbc333866d1d321d9a02dc07502ea016c6d3407782de01d602883891b5e0e8c01f8d5701260dd46d8849b00c70eec03a8c7480a3014401f8d57002e33d40318dab157e409c2228d3f189e31d2031cc7500c636bc1d180011b520bec027805108ee00fc6ab8093002e33d401b836300224b0c7af864b0dc61a0468485c902de34fc02e809b027a19bc0968f0d0c6238741e9825d098e3932028c03f1aae018c6d78093002e33d40088db1093641ec0008da900220142031c03f1aae0d7401e403f80c60d746d580011b52005c67a801102d2058c0b28db105a634fc6898407013600fc83c4063800236a40088daf18ea012404792c30c9605a40b181671b6234fc6d383a5125e016e12183e1047500fe33d86ed0da9000600b8cf5002200fc667835b1b560d7c6d7802f0112050c6ab8c750002192c0b2805b1a2500fe183801719ea00441c5803f00ee04ec63a802906be36bc04780530c9a3a24042834107d2018c05f4085807e0e2c03b902f08ce0e2c31f81c505c600fc03b902f1d3e04dc00b816902b5003e55f8375002e33d4073816f02d205d4346868b0d2634fc6ab8da70cb21bf409e8085001e36bc6d0853307760e9c6da411f802e33d40b2816b07e2355a017c01719ea00bc031c0991a26026c0e8402f98ea36bc044801719ea00bc031801100021cfc3268e89059602f208bc629200d00f663a81171b56005c67a80110116047c32586510dc61a4401e813b0286333c92a84551b620c7c0b58d12807b00441af8da902560f1c6d993091b6a16046d280f3007904ae00884990311047e00b8d4519e9045e00b8cf5002231d4014808b1df236ac63a808b002e33d40148d3f027a0ecc1b1801103120d7c0298c4f1b52192c8c186e30ce24a3c36a8d1302e60b4a042c01719ea0dd41c48085199d03ce048818681cf005c67a801102d205bc6ab8d3f027a0622062d2c31de20cb202bc06107420ddc259403d82da369a00bc017086600f421f812e80a31a3c32792c318e900f60288da9007a333c0a88d57002e04ec24c801118ea00b4045906e80a300f466781511aae04ec00b805106b231d424c80110116062434786910c9e015c7718d7c80af39ac1c78bdb01ce08841138da51b420b4c3624051807a333c0a88d570276005c24c80111b5e024c1f3818880830dd41c583e5077500f600b813b093231d401e8d57010600441ef403d807a36a409d8017029234fc0cc84b718ea36bc013801100ae3cec1ba83790c9636b43409289251900f601e808318e900f600b813b0932004463a8f431b5e12dc1ef8d56802f004402880c51b52010400b813b007a0dd41c48ccf0066037e63a80579e76020c7a0403d9b6601441e3803d199e005c09d80c51b5200441ae8dab05f631d479d873f0c9608443718fc51b6a16046d2821b042a35f47f18da0807b15ac0288041018a36a45ed803b1e56404c1c982110bfa160c2be8da51b6a08dc1278c74802f0104028801707122b2200bcc75199e0144062803d00ae007400b80a31a7e07fc00a820101c2037c1e3819125e9037e0088f3b0c9a196404180c51b5200cc1ba8067027e047c6ab4057807a07fc00a90a0808303146d4803d1b5a015c0508c75023636cc08b80df007601040798cce822f03146d48c75005a36b4008813b022e333c79d808306f63d0208bc0570142046c01e80152371015e68980571b5903ce6be84df209d015e0628da900a200441ae8c751b560ea46a0805106ba36ac025840700ae36c2066c1691aad032e016804b0022022c9438edd0c961a0437781751b4e0b5c0b7812b1a7d015e028835d1b560ea40628da918ea00b46d982fd00c2015c32586e30db230fc6fe81751b4e05a46ab86091b4a160411e83c680af31d40088056818b0d7c02840758126004410240519b5e00440628431023e046c6ab8c751a2601446d5835b1b5236cc96186530d6e032c6d8816f1a7e01d46d285730e9203ca065c0112586195437e86510d22024c24d83a503121d2c09d80cc80eb0044961864d0d9a192c338802d1b5601240498bdb00ba0274947876b0b9a01d417386ef1b620e9c1d08db51b5a05d47ab830d1b4e0a1c08b8635032a008c02080cb1afa0334848411785fe0c04789407580224b0c32586710ed61944348802d00ea369c0c5849b02ea36c203ac2db04764a1c09d813f199e087c3a34051818a047c6ab811b1a2631d40248daf012600441d18489080e36c40b78d3f00ba039475981171b4a01d46678027027e1cfc1638050822f08d4079c1751b4d01d60628c75023e355c08d8d131b5e) (q (ReplayFast.packedGroup 6 0x76465b42cf83b23fb2161c1d90c690ae60ec866a856f076433442b583b21d42159c1d91cf90aae0ec8e7e827b04f446f42a995f62aa2153c16d02de431a10dd117002a445210bc2a7042e086c5f542a7979208545e5429da376038214cc285030d09e63df82791e4d0a4609d80d4851f10bc0c3425d8b9e09da11ece0909f237e205fc5630c4a02fa116c61502ed082e06085ea840b02dc00b4079871201e20ecc015216e1df415e877a826302d407b40d1830a3e52030c3db07ae0f641028047004500d601a8061026204641168f0f13ea0afc00a894280c300d408c80d50bc6018421c818713e62ac415f894080c300d4009918701aa178c0308439030e2ac40f34061826200d400980d503b208ec06d875f0e421d5438486bf1c5611c42f185471eaa10e40c388951562246407b8d1101da3924641872d128e0adc31280d11a2e3c0c10680612171076606a84710262004c01a85e3057e265421c8187019a22540768d2d057e035429185271cca030c5004131802600d4094c9f7057e00544a24035806a004c06a85e302520af421c818715620b144984129857a00d406a85e3025210e40c38ab1122d04a6095812901aa00d400982390bc604c40ec85270872061c55882c51276030c49c41d988e2178c21c8187019a22540ea41319c521d5471591730ebe1c8438480d50a46409418c8439019a061472492fd0e4602c46db88d11472226451a412982320af400a82c5125900d60098119026200d40ec80150251076671487551c560af408c852309b6178c4cb812b141a283c8b98565142900d62938523006a3c3c1434035942e0af418d899b0f0e28ac51685c1006a00542b2872c831300544594131802a0af41628119125a38d488d4013826210a40098e35050d004e09884290312004c105827a8313409418d8286802710a412e8131047a004c18d82c50311004e00981d9058a005449141d98f1646341628189006b365c730926b0eae1d5439386a70d7e07641f680350b2e0f441e78ac3250240cc0cb863a84bb10a4098823d04ba29d471a85230a4e2a941058aa884bb0974143c01522350976098831b204a0974548820b1d0a2a4a12ec31b204a16ec71a85271cc21d5c3aa8e710e4e1a9c71586bf03b20fb41378597047609744db820b1371097612e847f11f9097616f8605051609042ae903282630464098822d93e60afc00a8940826304c411e8119045a0af450a422d823208b415e899683af35940eb422d9cc21d5471580d502320b7491d825c83af119c116833703ad09ee293819084bb0af463b8a08847b08f421492b9002a097413d82bf047a0a1c4fa8e350a46149c5504287802a08f4162827b931a38d4870425d8232005412e826992820af44964263858a26aa12ec119048f0afc16289f2847b18942b18936847700544954239802a0a42113c57523a21272112c55706690816010854709b208340e341f99ad635c426f8d4e83cf446488e41d1988203320e3c3730a79071659b8b1f04722c3a0d7c5f515dd06b65bf85fc80c71e6c0318859016e20fa0d1c47d21ea155c159876d076e1c9c92683228337059c6a94191802a3c0a059c0b3002a00dc88788730a4219ca059c19b02aa005401b80b7032202c421481990166068c4f485270359068e21481a3035e229c2928af0835f068c00a8037035e14948ba41af8852068c00a803704b605540cc80c110562cb40c3816508662c742f48c950eaa2c3435f8db7051e0d6c27c8d268347005401b85271e1506660d18527033227a20d1c1a3035a03b457841a38a4614940d6819981da229a059c0b102aa005401b80b7032202cc4508199033600540048d028337055400a8037016e064405980b101ce22840bc819902aa310400a8008833311c48f6419190222b6c56b415582aa209440f852710e5062e162911c831300544b14187802a0ad20abc36f001e3e020a1c7070b3104be2b0812e8283042c924413f9c7e165c85f411b839a046a05fc0bf216104de353871300a104c615e812a825f174431490f10a8244fa095c015126a0b144fd411b8c5209541bf408981120fda080c0c1006e040408d8872823f020c7e88d5e823702dc0aa410181822b5a07cc7e31085039e21b836681cb32848de40df9afe14da06ec439019b005407b40cb9de60f5c6db803b24f903163f082c50f7102fe2a082a924a5026e6fe890e810b046c0d7407182e201c203ec015123d01de07c833d020101d64f6852113c9018e05a80b31239018623b81d680bb0f34098405b8146008a029c33d197d00ee01d80a3029a0372028c3cd089d0106010801b03b500de96a827a802f005c535402f85b20b0a00bc01512bd004694b8de8800331d400b80011b5a00441ae835b1b5e01446d44017805e355c0b28d131b5600046d6801719ea0044020803724ad01066898dab080e01046d84051a586192c36c883c808300bc066403d8daa00de37481a7243900be01b802f1b5100de0008dad007a00dc6d7849b00220142017c037005e333c01e8daf0936024c00880e50d1e1bec0208188806f00046d6801719ea00441af8da9006e016c1ae8c751b56022c029864f02fd016e63a807d002e33d41af8da9006e00f400880530c960d746d5831f1a2600046d6816b24b2047a020c13b00823a8a01ec03d1b6100fe3a486090d61) (ReplayFast.packedGroup 6 0x1bf41df412781d616842cd84310b62010443980cd017e06d40ff8f1f054a043409381671789049e07585a10b3610c42d8804110e6033405f81b503fe3c7c152897904aa17e42d9859f1eb205d40b382ef21ce0d6c0e284df177102fe12a859b0b42056405f8f1f03ee2d240818b8f054a04340b38bac817f17e42d985f10b6a17dc2db81ff16a2000417884f91faa301c98381ac808303ac21881270b6a00342d882550bf216cc2ce85f70b6e0564060818703fe01041788fd501aa3f8c63b8ea1017e071a0accbd503ee303a093c43101d606d40ff8f1f01822f9c142825507fe049c2c08c37048241ac35286ed06ba3f64613412796be16d400685b712da30c42aa808f1e42192c74b81e11c6222f208ac5b70b6244ca075c43103ea17e42f885b50bee16dc5a880eb03de006400e80e3035a035408a8b970216033208ac5f91d4d03ae0fa8b51020603342d08f8b172e04340b38bb4817f0ee460140ad88ce154c039836b06520e72028c0b50541003606a80db23ee0144006803500e3005477e400d801a036c73b80bf002a02b2006c015001a0cec00a911b001a014400a854500e206d4105875d0c86030477e84ab1e0607ec655407184161d5c39380c103ce3bf425584e300e6164a006c01500e2005402881e7001a082c3af87210eba190c06080151e060edc175822681bf005403840d3929a2972056cefd014b030488d8e3500e3091c1344051965e035406d8051001a01c4313846d1baa178c21f8187181d01c6313846d1baa03ac63d85e3085610fc0c3815500e206645cb4051801a189c2b1848d0c31003600686270b36036c06a846d1ba9003614385d9001a00d42ea85d70b72005402880a50ad617a43ae875f0c861c8405680d325aa44744b7894b12ae1ff444790b925fa1554122824908ee11e40bc884b0436075c45b40d3802a00342ec8035015a458400685d9006a02b415f85d7145200342ec8035015a0b3405285b90bd2014406982bf0ad642d408a89a10eaa1afc12d928101bd04562ea815881bf0b140e140d3858a2972056c0150b72175400680a50bd201442d180ad223a037c069826881bf149486b88b881a7037c06940ad80a2003400a85b90baa02942f487570d4e175c05683ed01bf0c6465f40ada16206d41e582ff04e214941f592c5058a034c52b40a58bb2003401a80150bae02b405283cb01be02fc2ca40df802a175c1e58fba815b005478180bf0381029600685d9006a014405682c50bb2175c8be859b0d4e0fbc05c80df150a2a6c43e862508ce375405240df817e0afc50040ad802a02b41e685d70b7200542f487570d4e1c4c1f68687022a037c2a08f0281bf175c2d18015058a3c0c4b7856301bd045652e8a7b08f23a3470f40ad817e3c0a028c5d9001a15141938035002a175c2dc80510bd21d5c3af86a70e261c840568ae307da0c6408a8fbb08963bda08ac5d9001a00d400a911112f502b62dc800d0bd21d5c3538327197e0c6483f821a80a300342ec83270bae16e400a85e90eae1a9c5708319015a00542d18050815b00d48b04051898a22d2006c00d064e097c2e785d90b4601444e389bf015a0c844f240ad8bae173c2ec89d10baa21cc260912f0dfe04544d34051801a097c02886250b9e166c16282cd04ba1534820888280a3014412f85cf0baa21cc00a8323015a0f2c15f8c5b062a291a056c5cf09d5014613b825e801b097c2e785d510e617642eb85b9159e01440068acb13a2096c00a80ad0e32130457a91f7239902b6557831906362bd435c9132801b01442e785d7159e176405689c713ba27644df8479024e0fb437f86a70e221c7470f90b906c600344f6412786320c6c65f89e4815b086c2e785d510e6049c26080ad04be096c02885d7159e00542dc8479187a3d2438d818d058a127462d83b714c506361b1800c824f097c2e78323221d02b612f80510b9e175c56785d510e616e400b8ab7015a130458f85cf04be47dc48040ad84b61c6418c831b197e2c7a028c5a30a8a3e7c02885450b9e175c567825f0baa21cc2ec85b90b460cb40df8b2713da2bf45998b1504b6130423c87310b3202b47a487150e0e1c3c06683631da23ec42068537024e437c0748613031a08b2196c0510b9e06fc56f40518b9e00548c8825f00a209de2eb85cf219109be75686ff04de0fba028c5cf0bb21754439825f0bae2b3c028854504be168c7cf85cf221d0146260832504360c6413b805108f20b3418a885b010e415c1b18342862b130412d85991d0e1c1c1378fb080a3277439885990e2a1c1c1f780511135097e2e785d5002a259c12f8f03064600dc18a9132864f168c2d288f50c263e0218ac5cf0baa21cc2eb801512ea26242ec89270b720c52192cd9115810c8e2d18321a1ae097212fc0150b9e44cc31285cf002a259c2eb89750bb2249c2ea88730b72168c86b898909824b3c3d991b504be24f218ac93d04be0f2c2608ca51d0e317438c8959036a21443a281fa81cf039c22141158b920452180c20b23d103d607a8c86805f0304716911d08f6251c017893285ff29f400a89708237046c06d42fd8b9a03b435f87091ca6469420641d988f246ca01fc1d9007d0be60ec8b0885d307647a242e783b23b7a005c1d900150b7e0ec8ab28103076404042db83b2252216cc1d91dd90b5e0ec8f2c85a7)))) (q (q (ReplayFast.packedGroup 6 0x30a41758568800b0d7404f85f90be217dc5af8c21184e00b417d806507aa00145d0811d02ca2f0c04bc10f019901960188bff011a16cc2da85b703e6048413c80e117ce1efc108813b1eca025c32690750cb22fbc032822116e5001661380c9000a07cc5f34005821600c45ff808d1f92192c18f8c350ce2026400280f1186e185c60d40c98b3a166c8cf409f813e0d7c60240bf8466163c7b2409f813e00c45f88b511822303c7b3864b0dc64c24051c35d180d027e01882010b6616742fb85b70342027c85e82210a7a496c21f84b70359027e0d0835d006216cc2db809f0146076c2998265004a2fc45a88b6d17da085489c811e814700c42fb85330455027e04f81ef09e600c45f88b51180e30240168cb4813f0c642fc85f7073a16cc2d881ed181e2db4604837b1579024e016802b17a1022608780f680af0b14943403181aa03240cd81c3038a02fc0fa80310bf217c42d885b50bee16dc09d809f168e015c0b58b431b76028c0a6844307022cfc33b849903022d541b08b5b097a022481383a116b1015e0e181f5013e2d2c026819b168e07dc5a480c9038a02fc01885f90b6616742cd85a10be216c42da85b70b3e4a64058912303822d0c2218499012606045ad84bd08ee066428d835b02ea2d541528b5309be23ec144823f1386275402b8e5a833316c42db835716ae13e4004887283032d2c2d9859d0b3616c41ae83c503322d5a049cb4b0b6616742cd818101262d6c1ae835f16ae146c5aa84f909be2a6204fc0c90336070c0e280bf03ee07d401885f90b6616742cd85b10b6a16dc0e38bad175e075c0e08b8d088607848dd815d003a027c0478bbf06ba0f145dd81998a3613e40cc8872813f00ac2d88187050a3a0404f8bb083c300c42d885b5088616dc891802b027617e42f885f7014605341c08b650cee2ee4669808309be413c3268bbd0cb20e4403284bd04220f1412b41d78bf22ddc0ad810b02d62e320e3c0c9033607142fc810d021e071c0ad816b16e9071e064819b03860714086808b027607dc0fa85b50b6e07045c7802b1e42193432c81c7014605340718b630032019410888cd041e2e4a0e3cb91011617e42d885b50b6e46ec0ae801d030e0a14740809f172507062fc85b50b6e05ac0e440bf8bf217c42da85f70b6e2f0c5af80bf021e2e841ea816b038107162db80f68387066c06481ad819a2d445da85f90be216d42fb85b7024e043c0b581ad0383028414e419b838200c42fc859b0b4217c42cf816702d205940b1819b053e303422d80d5031e06320e0c0c903ea16c40c3859b0b4205940b382a4819310fc06441bb8b6e12aa07dc0352299032601885f90b3616842d8859f03760ab407d80c9181e0a7c060817505de22a460641bb837616c42db82830b6a003417641bb8b6a16dc0dd8041001a00d40e087690e5907062d988dc837f16cc2d88a4705aa2a72020c5b1008106ee018859b0be2167c23b861d031a1bcc06a418d8b6616c40c641978b6616c40bc8c02831b22a401a831c824f049c5cb40bf821a2d7a018c031017e05c40ba8355210502fe05f80310b3a07d48ca417995ce056601a88dc817f00c42f8817902b2300c2d88ae7180616cc05f88dc82f3125458b4159a26a00c2093cb51021a2ed202ec5b7226500c62d88031008316dc1414031808200c4093805d085616dc781803504161d74321817917ce09142bb857b0482063401a405d808200c409385b5001a09142d9859d0bee2cc45698b2d06021d74321842b163601744478b0b04da2aea093c5b30082030405f85b71e2100c62ce85b5001a01042fb8f370b6616c4018812701821eec71081bb185205645f480010ab615640fb8bc7169600ac16f835d17c5056602084f702b2065a0ddc0410b6a00342b441978b6e16cc96a8c11186607dc5eb8b61059606ea0acc59d0b6a003402085f71e6e0304710856906ba30a2093c0310b3a16d400680410bee3cdc0938533186e05e45f384ff184e0d7461885b5001a14cc61b82410b6616f42f38755037e07040ac84fb0b6616d42db81970386155c4c38ad522a60f3c1e88b5f011e0b5a0e1c5b30b6a16dc4c58ad922a62d7c1e783d1011e00ac16d41c193ce155c4f141bf98620636142815920d62d7c74b802b0c96141a0bcc1f5181d049e2da800d008203ae2ce85f7187100c62da800d0082148c0188569186d00c629185bd0b3a16d400680410bee3cdc12285f90b6e00c481087570eba1c9c32180eb0206155c7ee84e112d22ab41d9831905960e7c10f88f6820716dc78140eb8b6a16dc2158017111e3c1a018c5230b7a32b429185f70b3a16d40068f3704ae087c10e8b7317aa00c42918b5f0106015432686590522019a05fc42b00690106075859b0b4216c4218804110e6033405f81b503fe3c7c0938b5f02062e84152810d02ce2f0a093c43101d616c40208873019a02fc0da81ff1e3e049c5a5859b0b42040c1528b9102ce04345d74127886203ac2d8804110e6033405f81b503fe3c7c08185b1008221cc27b80eb0862033405f81b503fe3c7c14282550ad60ffc2cd85a1054a05e40938b6116863d640ba8b5b16ba059c0b68b47168a0efc4f5902a82f305d4841412781d616842cd84310b62010443980cd017e06d40ff8f1f054a09542b5812717463d640ba8b9d173e059c2bf8b8d0caa) (q (ReplayFast.packedGroup 6 0x306c015823505a630dc2998c2f07420b6203dc031001217dc022822900f22ffc5f7803b1d3a2f5203cc5b30b6200646ac4075808a00c4101406d858a094a034c5b30b6216dc04f8a9c808b002401881f317e207cc60780190ae616dc2d88c5a807700ec0f98b50807700245af80190b6216cc0188b4f000a2d6c2b98b330f2a16dc01b80950bee2d2403d91e3036e08bc11492711c422d6418283a116a608d4159400980122d7c0188005008a00ec00484f30bee30c403a8c370a22309c1b08c0f03e601a2022c03b0012001403680450a2230c461b807580ea2f540f98c0e80eb00ac2b88237043249ca022c00500da07ac01d800909e616cc2db8c2722b60d840228bd500563d9432586e3187e30bc2998e9d17dd01b60048b5e80d308bc5ea927100563d946178eff1d5500ee004803117fd00260048031007607cc5f8400980d200c401d8b4f000a2fec2798bcb0afe194c0f682030e2e0022034c03100762d3c0028bfb011e13cc2b68c010a222fdc1b083a300d207cc7b58bcb0afe00ac3268f6d0cb21a545fc927116d614cc0498ed480d300c45f8803b89e6001401d81030ade15cc6198511000a308c1b0803125a201740158f211eda1934615865924e22dc414886a2801314b429485b7006a10fc00440658e72195402c8107030d01765e981f3181500ee2db800516b615cc78140198b3a16d42fb800d01820e6a002c069000a00c42ce859b0b4217dc2cf835d06be00e403a806500760064279805d045206a495a85331e7a0c5c03c80a9096e10fc05d806d02d603542fc81c102b501b62fb8031045e03540bb806d0266008a05dc07502e203341768293024d01ee5a484df16a901761ae807500ca00ec00c84f3000a0d7c01c80310b3a166c2d0859f00ba40dc95a8f3d00f202ec0f6807a817701d4032803b00320014018843f040607b478f40a98b62167c05480c11f1a22a2054c03100f716c40c682030862061a03cc03116ba30945fe8cb51859017603a8065007600642aa80050bf217dc02e8f350176024c03d925b00f212dc00d8aff026a02a205dc0690b6602ec06080c91216149c48940c9902638ba05dc5b103ba16dc48a88bb03da231412d82d1143501762d885b5001a0172049c031012500660348005006216cc2ce859b0be216c42da85f70ad2080c006861d052638840f782290a7a00646ac80790127085c5b580c916cd00ee032835d00ea01a400280310b6616742cd85f10b6216d42fb85b70a2a18643dd8203012608bc1148e211f460c14080829521ba038401d815102ed024e03a859d0bee02ea032c075000a1294032859d0bee024c05dce3b0a71024e018859d0bee08bc92d853680cb12941ae80750b6216d40ba80930886019495a85f90b3e0f1c0ab849680cb01a400280310b6616742d885b50bee15a41018fa3001a388443982290a7a3564032925b042e2dba03ac00500e9024e0ba85f1256215a40188431000a080c267828e80d32d7c002835f007200c45ff8f650c961b8c034817506ba309c1af8c2105f630d41d68349080e05c45d0406996be01a427980310b3a166c049835d06be146c6138c2117fe0bec0468f210c96194c37186b706960eb461a816901762f0a049c00517a901a6002806916be2f540158c1b096e2f0c1ae809280d317c42cd80690c3a001401885f7037608bc92d80ea81932cfc74e8b6880eb00c40fe4069800a00c403a803916be2ffc5ea8c1b011a08d406484ad078e0dd402a864d0c9e19640348b7324b630bc1ae817f184d03260188bff16be00145ea808d00ea00e45e180550ca61adc0fe80bb80622ffc60d90a90da20a8c5f7409380622ffc11a808d184e015416c8653075e0ea435b8c37185e42a42998bee8073024c5aa80391691027e0db895080eb0d640028bd51836309c0b48b5f005600c45ff82350bf216cc2f885b50bee2f0c03a83a9185e49c4183838516e640b41b483d480eb2d7c0188bff011a0b62032c2ad023d00161af800500ca027c15680bb0b6a00342d9843f02b10016032809f055a03c405d80c9020e00142d9859d0b3616c42db835d023a048c28d8037103a21cc05c807501e6431203ac5b30b6201d208fc5b30b62330c29081bf13c903c60f9809e8177027c0f98065013e047403280050176041c0188bd917be2d2c5c88bdd00b2192c371811f06ba2f8418f930917ca185c5f440bb81920194002859d0b3602ec0788031172a08cc5a18029020e16c41ae8b9b09f23d3443980bf033a191a08fc59d0b3603c205dc59d0b3602ec078c35d0a3502ee0648065000a027c2d985b10b6a16dc01b881d055a0d740918431087e02ec43982ff001a00d43dd8649163502ee05c80bb006213e45fb8b5717760bd494340c9813e07cc03280c901e103ce01880f3172a2ecc6828bd881e7023402c86510d2203cc5c6851d175d03c60838031024204745a08b7d16f62e047478b748193019404f80c902422d02064c09f019207cc032803101e2185c1ae812117062df45bd8b8b011a1052078c065013e00140f9803106ba04845c18b7d16f6078c5c340c9813e0d740644065813e16742cd835d233e027c002835d023e16c42da81f3029a030443980f10f7e0284032414d9e3e027a08fc5b30b62032405940f1970613e45bd4065818216742cd85a10b6207cc28d82a510e6) (ReplayFast.packedGroup 6 0x16840208009000a166c01c8019006217e42fb8f19007e429c20d82a5007900fe00285f700623c642d08039003200fc591803c807f001436f8009800a166c02287ab0b4201140028009078a006401c859b02e60a9401e803f16a501160ba8018808305bc00c4039803205bc0248039168a01040188b4f000a00241e280190b3616842f885f702ea05cc0b48b53168e00f414f81f30b1214cc0228b488093010401d803916ae00c45a7800500120f1400c85f90b3e2d6400783a9060605d40b483ff06922d4c5a38eb1046a02440bf4041800a159414b8040808b1aa45a64041800a16740224039800a167401c80410aca01167108cd0808300e4004803f000a00241e28019086205d478f8196807f00141e280190b6216d424b816902ea05bc222803d176e2e946278b8118de04840cb403d8b6616c40bc4039801200642cd85a102ea05cc91c801902d205bc0b98031050a0d7c01c804101822ffc5d08bab1786023482e403b86ba002201bc08b05cd006601b801900920024002856b006217c42d885b50bee0d741af858900762ff460f8c25011a00b417d8f670c961934329864f0ce21adc2b0803d21062e7c637812102462e1c5e0809902821d248fd82c3050a30642e68403032a09840f78be502da08cc0cf8ba902fe3d24627403d80622ff40b88c190e9205945e0403b80620d7c1ae856b0b6216d401d8c6f07fe420c0b8803d17ea2fdc01682fb075a0d24376865500aa022c0b28bb2807b00f41d6803f18261b5477f8f66807f0eb4046823505f100f660e8c15046a08e4127403b806217dc2f8858906be0d742b58107023a0484091803d011a00ec02c86510ca61adc2b0803f17362e0c5dd8749182a05b409e8ba6807f016432986b70c9e192c0468049075a078c18f8b91171a1d2402f8b9906da2e4a01dc5f90be217dc6138c21174200ec1ea403d80622fd45fb8b9516fa00ee1d68407007900de00c8009000a00dc606803b176a00c45f880490ad60d7460383ad02e200fc601403b82ca00de01b8c0d172e002401d8407014500ee0028009003200ec083835d06be301c1188c04807716c42da8c6e80332d7400c8b43001200142d885b5007631bc083835d06be2d5c5aa8407075a1b5437481a7243a015a01dc019006f00241ae908280332d740188b4f001200142d885b5003231bc1ff841f16ae013c1d6835f16aa1b540b886ed16a608d415c809102ca2d1a00cc11d16a10026002803125ad00160348019024600c400481fd007601a400c8005087e0ab40818037001206d402e82f50b6616742d885b50b6e0a1c0228a9d12a226ec88586bb0d7a1ca43838fb31f6221cc8ca8a7e808b16d414385b30b6e003401a8a9f129616ec138403b80d20064002843f055a041c0818045006e00242d985b50b6e00a402e803b001a00d403a8287153e252c4da80b904b63ccc943828c80eb0bd402e403b80ba00c4968811504220bd401d405d8f962efa01dcee50ca61adc2d885b50b6e0a1c4a8824b017208cc1a88bae8033040c0028045006e006401d85b700ba15cc0448bc280bb025c5df403b803201a40818031000a01149688037001216d42db803b00ba2efc5c28fd501422e74036c10d019901762fc85b30be216d42fb85b70ae62f0c1ea8be701c23f5413c8b07014208845d08bef1dc204342028c1b02ea30d201dc031001207f200cc069008a00dc00480050b6216d42db803b17c600645c280e100ba04ec0a88bd30d3e2dc200cc019000a00ec2d985b1016630c200cc005001200ec5f18069008a00dc279801900ba01b45c2405d80624b442d985b50b6e038413c813b02a2084402e8b7080db16c40148299017d00ee01b81030ae600c4002804525a200242fc85f10b6a17dc2db8be700da192c669805516e600a401d83d480db08cc024816905d230d2034c0310012080202ec0271c49015e8ae8b40808b00145ad8037020615cc5af403b82a2038201bc00500622fec5a792d100122f6401d803717e20484066403780622df40028bfb169e00245ec92d1008a0354002803117f62d3c0048bd925a200ec0188bf1027600a401b864d1d1204745ca8099017a048c02b8bb2808b033401dc0370c9a19643258049006200ec5be810f02162ecc5ca817117e608fc174816917f900ee08380310b6616d42db912301c204ec01d8b6b004e3cbc0338bf506ea40b201dc1070b6a16dc0708031237205440508bb3021a2e5201bc0310b6616d42db825117ea3c8466980551dca2f2c5b58029020e2df45f8827922460384039902c80330024002803116b62f8c5fd8bd325a2079496640098012001401885b30b6216dc0228bfb186200dc00c805d007606dc5998249153900ee018800500764b4400485b30b620114618806900ba3c8432986b703e62fec2da85f70b6e01e411782291c420c141568101182e2e1436880e102a22efa034c00518160116004804500da084471d80310b6616c42db8075006e00640348bcb0ae64432034c019058e01a203ac03117fe2f541098bee80db01d40228031000a00ec96880090b6616c42da85f70b6e01ec7108305055a0a540498037003201e40808155045e027c2b9806d154e2de45e782f318d205445d6409f806216d45be8b9518d205440868bb280db15fc32986b70ae601b2049c031000a4b440248bff17aa))) (q (q (ReplayFast.packedGroup 6 0x29400a808d0196011401a8007005e03141e38002818b03c41db80c5076e03cc07a82c514c903d613182c50252463c14340f392aa256c48d804f128103c6078807b01ed03c644f80f11372273c1cb833f138903c61628129050e463c3f74045811a0112075c03503aa04a2074c3cb20863972031c38d00c60b7407c8131050d039e00a82c512ed037e0b3829a81bb00cc01ecd0d12a5003601e800c81b30bf400640d7825e0032068c11b0019033e153800c8197045c00640c985760032063c3130019030e733800c8183371400640bf9ade003205ec831001902ee8a3800c81734b7c00640b3a28a0032056d089001902ae216800c815332cc00640a5958a0032051ce5100190286311800c813f174c006409d8ba2003204cc6290019025e2f7800c812b17b4006409388760032048c435001901fe046911c8067347c8f84027801a10dc217801504fa448c1c08f528043001c07b4003800e000c066400788820032001c00d002a323c083842f087a000c010819302d204ec0038e0302ca34a431b814902a2352c66f843706b6027401391231bde4a4c1ab80330c9617446ff86810bde04b40bd81b88043003400a8c8f020e35b40878f39012233e40b58437228e028417b80e0800700546478361000635b40878f39010a33e2001c00d1bee381400184f51c0e13cc21e8437012e2b142b4811b012605946944007991e020c0458cdf1ada05940a886368007003421e8437012e37dc1b08e05191e025426d833300421cd439c86e30caa000c1a580072526015466f808b0c7e35b42a890d702ca33040a5838280070034702843d086e025c04a84db00421ce432a87370d060d84199813b1bee2b142178c8f00fe0eb41d480551c0637fc001834d251604b46a54097802a323c083819301c235b40878cf8812b0d8400a8c8f012634a40428cf9021e05946b64093801a04ec21b8015191e041c074810d0c6e35b40a8912318ae337c1ba8083004e3d049494091801a041c0878f3919f210bc93c408d887a0032044c2af0019020634c808080cb155c0324087840a4472040c0150326033c0708cee80f725cc4a78993009e249203ccad515e62a6c4c3833f16690046279856b00221bac1ad835d1bc6377c07a8de480e32064413847d05fd01be23c847b12ed01962e28fbf1f6101861e585c50d95017e17f84831011015e1e981d8809f11f416e813e809b116c10d404788ce086a019c033070d00161358004806b10bc006402f886e0032011d2a5001b005400682828043003429540199d3e086a006c0db23ee0032009c2c50251003603880d50032004c006806101b5004e00980650031004e01a80d501b60064238805d037a082c3af8721018210a400a828101ba10cc88e80131132030c12a8023009a086c4b584970e5a3cc46ee802f01a20202009c021002a4474105875f0e421d7432180c101b608442f1862f0322396485c83b70ffa223c02683b11efa004a01ac0d501b6006401080dd086600d2011c43301b610a42388899018603f4023812506560fec9058983004500d6105875f0e421d7432180c10852005410882bf058a27dc095878300be3c0c44c82550e5a114c23e855522ae450a00cc021050e38d400c80d501b600d402b827a8043003406f4019802a0294006c04f01b6373c01080190232082c3ab800d0d4e02c421882c50252016e7d88286801b008400c811904161d5c06080cd001a1f6c021c0b7050d003608c820b0eae030406d804f0042006415f872700b616ec066875d0c8606d472f86b5041a0034883821b00de01e2006c0db001a09540218a1e80f302b410683c10045016e00c811904161d5c06d804f057e0334010800d08e61a9c51180b72002086c03780ad06de016c1e1404180820332027d0c300310136026804f03561dfa02dc20d0a15006600a90c101b604640de801504161d5c02d8191003201e41e0821b026e438203cc2550d6a34ec029824d10b9016e06d8119037a082c3ae86430eae1c9c060804300420032021c56b01b6014c03984730bc618bc03c81b50d6a25f412285770aaa423c0c7816102ba010c02d407980e611cc2a984e7063225f41ce818f0396077c099815c80ef116410d407584e61af2034cdf11bda11246a44065886600d202fd0b90ffa223c1d88013846e004a002c005015501760028dd480b300140d24057800a419a029c0051c79012600285fc808304e443180b71081008621b8020807f1734633402180a60104219803f006a008430d403f802a2144010c43300ee11bc198802107fa0f2406e804904360104214803f006a272c2a285e90eae1d543af87130d7e1c8402b844b13fa29ea02bc12b151e2ba464f89da807f10e401f402180ae0084198846f00b208341048e5e80b30364255405781ae031c198805900ae077c7e640578aa603642a7805680b301cc06b80c70611015e02080fb2265012621c8331002a032a023c3d70dd6003c6654045802a079a020c46f0662005406d81bd2182011c0438d37018e077a01fc42901cd004e00982aa807b174c2f7403b8996435c06d40398796050c81c4031a3b644ba00cc073029d004e04a81830941002600b87a3223900160228009000a00ec2ce859b0072146c2b580310b6217dc00c8b5317e630545ee8f190402306c27c88730182004c03285288033) (ReplayFast.packedGroup 6 0x25bc074894a801b00bc2df8005058a04a43f5903b1369002e2b380b302ea028a004c00b0012155c2aa8005002a26e405e88488013005400580090aae15544a780990a8200d46e581290b0e44741d982850bfe03740a3400b8aaa155c00a84ab017a24ea004c2c5001613fc00484c104b6170c0078601051200343a6870b08260302007c2c5001613dc004800f0d821db412d8011050e0304260825b0b860f2c030826e802310a40948e531d86024c04887e8801f0b1400484c104b6170c007400b858a0024260825b0b86002c14586c1001f1d34006c02f050e0f2c060400b80120b2c260825b0aae170c2ff85550552011401a812907961d34360803f017a001c3d840098596155c2aa82c500122a6c05e88e8801303448fb88ec80030254000400380062502002c089000302940004003876e253a000c08d0006032c00080bb03da4bfc0ff85f3000a099c1358d3321663f9412b8f35061a2172002c001000607b40ff92ff019600040b880ff04ae4b8c1a9885c800700d40038011001a00240028011001a000c00481f9001e01b46794009801206d400080bb0bea027c0f48003001e0034061802f0022136c00a820103ba002c19b8b0703b601cc0e8912306ae13ba005c01501c2020422f80190e4a06ca004c001017617d4001802f0022136c0f8827f0012000404f8015066e2c1c01b8058800b0c2c6494003801e0034000809f018600bc0088285002a064c0b4856901be04ec00d825702ce0cbc0f881630422001467980290096000c1ae83c7061e0dd46e7807301c60094005806b003a196c04186751916324462a84072055002e0058cda803b019c3a9865b0486193c02a8c868017338426f8ccc800700040068011001e027c06f801b03e233cc02580bb0bea058c0b48311009a030c2b4802902ce0cbc002800306c2009c375833900d200b40478055019a193c0058d628037064c000800f013e006c00e826b02ce0a7a00dc001013e003c0618569005e004426d80150036448c0b1801e805338346fa84df1b19007e00080bb0bea064c188809f02ce48c40af820300b208846de401d800202ec04f83450406058c0d7400f82ca05ac0048001005e005405d85f5039247e2004c001013e030c0178011002a038404080190a4233f40178001013e030c00a80810022038400c852103260e346b880150012000414282870f6e068c43b400d8002027c061802f0022005418c800d0bea003c0428ea70326020400c85211ae2324c67e8145219e043c19287a08033064c00a87a70079003e000800d0bea00bc00a800f014e139475080150326117c3cc400f800200342fa85f3013e030c017801109b600542b4800f04d63a4c14f816d02ce02bc0708ec902ba0e2c0d8400f8002027c0f4835f004e00342fa8015001e0b8c10390c0801f000400685f5002a003c03b80cd03ce33ec23d872c802f0edc72b4011807600547dd8019005e000404f80c30022005423b81690ad2471c0008285002a005c00e91a70aae1db46b986a70562007c3ff81a31f61007e81c82868033005400c8c7308fa458200bc017102e021c0328b1c803b01e441040198002004400c8df9013e030c70484f50ad2382a00cc01500021bac1ae835b001a38040018df10be617d41bb839501a5004600a82ff130a2c6c54c8b31103e0cfc0178ad28003001c0198035020a059493c8173005e023401480cb00460054000801100e2017c00c87a701de33ba008c001006605c40b980290196008c4638de68003001c0198035020a007401480cb03de000404b801f06ae05c40b9808d0046004411e8063003211e412c40638052008c0468033000e05cc01a8171020a007c04b801d019607bc0088357000208f404d816524f200bc00a8063113a33ba04dc47d04b1025e01a8033000e00a40658105003a07bc0b8802305fe1f440084029806a001c014403784460802014c033005217d444a80d4805300cc082801f003a05940b89279017e025c04e81ef0ad20d5c000809b118e37ac6438cf71bc235a41d782410052043c01b407b8b8a0f2c23e8e4a806700cc03d81cd01b501ee8588033800e00ca028c8b3059202e40238846806700d4019403d877a33ba019c08d005e014401e8015019a00cc03d8129050e00e4642918f047500e688e8a91151e130401c407b802a02340c580510066013c0624033811a00bc028803d002a00cc078818b011a00f4028802f01e2412400a85ff058a248c48e822500f503c609489b9136e26cc1128286806700bc028808d002a00cc09489b3050e246419a82cb0aaa02f4460403380a2023400a82c5223a247c0c280331f5d039e260809902521fa414383cb236e1d3418d91410a961f82028c051002a029407380eb857a24fa073c2c500a30144060c0350251014602880a5000e1fca028c051014a26f2028c03d014a00545528953153e130401c8045805e0a1a01ec015014a01449038051002a008401a8045014a039c2748185014a03b468181671a460b1400a803c80a300840178035008a014406080c5802a27c2060c1851f5e3fec00a833f0065014601080c5005e00d402280cb014a00541438051025226e48c7807a80a300bc143803502520cd42aa847d00a203ac1ae84d1018103ae00a802f000e000c2b680eb1c12215c4248169039d008600a8020818b)) (q (ReplayFast.packedGroup 5 0xe007800b002a001400682ed01ba006400d8003000201740238035223a01bc1a68cfe8007003c0068019002a002c00282ed01ba006c00e8017223a000401a805d008e000c037834d030a35e200bc547002d007600780150016001417680dd0032006c006800100a5006e017911d020e03840c98cf1030a05f44214019801a005405690c0802f054c000804880230054002891901da04a2006c015006a003c00680051092003c4598011001e013c03f4011801622f2007c2c5001e0014775400f805e002c12d82c5050e003c3c98035025203b42e683cb24ee19f4360870b0222044c729803f081a103c045823f075a0adc36982e4801f003c37f802f058a0a1c7d880c0801f00bc2e382c5050e096c35f8709001e02ac094806101da394c01f83cb24ee10341709065081e19f424284fd0222044c04582b4801f00bc16282872232463c060400b806a0084005800f058a00bc12d8129050e40e41e58010801f00141628eea801700bc0058021014200d40468005002a447400789251232247c48e81851f621a9c38e82c725fa22b448d805318d9003e01780150016008401a800f02520a1c7d883cb0dfe235406c400f802a00d40468caf005e44740c280ed022219f4353805a801700bc0078021002a02c40058007002e211405a8843057a010200bc047018e033c0ad400f805e010c010400b802a001c07b800b014200d40468015001e062c0c2801701ca0b140c480531e49005e0178185000a00547e591bd0e3a1a9c1638017135a03244614017800a005405082c5199222b4029883e801f00bc0468005002a04a414383d3001e44744d9916704b6004606c86fe801f001400a8f01005e11e41438e4920763ffc3858843026e003645882c10475002e0178007000a00d4046801500161f040068129050e253c4dc90f3152500360468015031600540c2800d01ca3452006c0051ef1002e0038035002a002c07b8129011a001400a800d00064472006c02f07a60a1c046800522ce1bfc35387090e3a00346cc89b304b60362006c005011a26ac7248a5a8017023400a818b0016001c01a801501ee00bc0028015030a00348de871d0e3e1a9c3868e49058e0b144568f47123900360c28015058a00bc4ae895525fa22cc38e86b90d4e4682005c007000a00d40468015001a002c07b911d0006061415e8931005e11e48de871f0e1a392448e800f1235000e09489190006015a005c02f006a001c0068005011a00541628129050e00443f489b3001600e2008c02f050e11e400787e1207626aa007c31b002d0036046801522c2005400684791f75003601785bf000a005400680f71242) (ReplayFast.packedGroup 4 0xa803b00160b140018005095600049674005800600bc0008035025219840468007050e0014255854d01ae297c54880311549001e0118002800b0034002800b001200bc00180350b96096c0118007058a1fcc07386f11d5d002601a8005001601140048012801b00bc002803b000e002c01a8efb00260a1c004c0b70b96096c1e580ed24ee19f4360870b02260444729803f081e022c1a382cf0c9e0154015802d00ea442a002c0050076074c0178287000602640028009259e2122004c00b0596000c005800d001e0c6c004400f8046001416289bc8013000c0058009058a00d400288c102521bc413a89b2801b0014131400b8016000c0118035011a03ac005800701ee44740c28005238a003403e82dd1f5a11ec028400d805e002c00380f7223a0014027891d066a0b1c2aa80bd1159002e03f802f0076252c00380f7050e002c18d8941000602a401180350aaa254c19a81288017000c00380f70046254c01a802f050e04a4008807a8007001c0668015005e002c02180028017003c005800c801f00d400780030016023488e8017195e013c0754017805e0a1c4a980170251003e005808d000a003a00bc70102123eba007d11d125224640c28faf006a247a006c00501b9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25361 : (runProg 6 (evenMask 217) (s25361,get4 s25361 0) p25361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h68 h69 h79 h84 h93 h96 h100 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25361 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R Z5518 u93 93) u96 96),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z2200,Z6530,Z2200,Z2200⟩,⟨Z3231,(R Z7756 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4988 u96 96),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1339 u94 94),(R Z5624 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2412,(R Z6831 u68 68),Z2412,Z2412⟩,Z3441⟩,⟨⟨Z535,Z5296,Z535,Z535⟩,⟨(R u1 Z1669 1),Z5816,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2634,(R Z7143 u116 116),Z2634,Z2634⟩,Z3708⟩,⟨⟨Z775,Z5398,Z775,Z775⟩,⟨(R (R Z1948 u46 46) u54 54),Z6134,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2914,Z7503,Z2914,Z2914⟩,Z4339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4891,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z5549 u93 93),Z1108,Z1108⟩,⟨(R u108 Z2225 108),(R Z6622 u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z415 65),Z5044,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R Z5644 u96 96),Z1391,Z1391⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6886,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3503⟩,⟨⟨(R u108 Z588 108),Z5321,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1734 u36 36),Z5842,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2667,Z7243,Z2667,Z2667⟩,Z3762⟩,⟨⟨(R u65 Z840 65),(R Z5425 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),(R Z6226 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R Z7568 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4742⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4938 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5571 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6738 u28 28) u68 68),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3333⟩,⟨⟨Z467,(R Z5209 u96 96),Z467,Z467⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5744,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2509 57),Z6906,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3574⟩,⟨⟨(R u30 Z655 30),(R Z5341 u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1763,(R Z5958 u68 68),Z1763,Z1763⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7337,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3825⟩,⟨⟨(R u84 Z894 84),Z5463,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z2067 100),Z6338,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3022 57),Z7675,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4796⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4968 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5605 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2377 126),(R Z6785 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3382⟩,⟨⟨Z489,(R Z5237 u96 96),Z489,Z489⟩,⟨Z1571,Z5789,Z1571,Z1571⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6999 u28 28) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3641⟩,⟨⟨(R Z704 u94 94),Z5376,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),(R Z6026 u68 68),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨(R u117 Z2852 117),Z7435,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z3864⟩,⟨⟨(R Z938 u20 20),Z5494,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2125 121),Z6422,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3069,(R Z7734 u28 28),Z3069,Z3069⟩,(R Z4827 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4869,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1046 u53 53),(R Z5534 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2208,(R Z6546 u28 28),Z2208,Z2208⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7766 u28 28) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z5016,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5629 u96 96),Z1358,Z1358⟩,⟨Z2430,(R (R Z6840 u28 28) u68 68),Z2430,Z2430⟩,Z3447⟩,⟨⟨Z547,Z5301,Z547,Z547⟩,⟨(R u65 Z1694 65),Z5822,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z7203,Z2651,Z2651⟩,Z3716⟩,⟨⟨(R Z780 u15 15),Z5406,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1954,(R Z6162 u116 116),Z1954,Z1954⟩,⟨(R Z2926 u116 116),Z7517,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4901,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u94 94),(R Z5553 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6650,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z427 65),Z5054,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1423,(R Z5651 u96 96),Z1423,Z1423⟩,⟨(R u108 Z2487 108),Z6890,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3519⟩,⟨⟨Z609,Z5326,Z609,Z609⟩,⟨(R u100 Z1739 100),Z5851,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7252 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3780⟩,⟨⟨(R u65 Z849 65),(R Z5430 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z6282,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4748⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4945,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1197,(R Z5576 u93 93),Z1197,Z1197⟩,⟨Z2310,(R Z6753 u68 68),Z2310,Z2310⟩,Z3341⟩,⟨⟨Z476,(R (R Z5222 u93 93) u96 96),Z476,Z476⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5754,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2535 121),Z6912,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3593⟩,⟨⟨Z679,(R Z5345 u96 96),Z679,Z679⟩,⟨(R Z1787 u36 36),(R Z5974 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2809 126),(R Z7354 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3830⟩,⟨⟨(R u84 Z901 84),Z5472,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2083,Z6354,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R (R Z7695 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4802⟩⟩,⟨⟨⟨Z270,(R Z4973 u93 93),Z270,Z270⟩,⟨(R u121 Z1276 121),(R Z5609 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),(R Z6795 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3388⟩,⟨⟨Z493,(R Z5241 u96 96),Z493,Z493⟩,⟨(R Z1579 u15 15),Z5796,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2607 u116 116),(R Z7043 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3647⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5381,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1897 u53 53),Z6054,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z7444 u28 28),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,Z3880⟩,⟨⟨(R u84 Z945 84),Z5500,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2136,Z6446,Z2136,Z2136⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7739 u28 28) u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4831 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R Z5539 u93 93),Z1076,Z1076⟩,⟨(R Z2214 u44 44),(R Z6566 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3245,(R Z7774 u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u7 Z342 7),Z5023,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,(R Z5633 u96 96),Z1369,Z1369⟩,⟨(R u79 Z2440 79),(R (R Z6845 u28 28) u68 68),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3472⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5310,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),Z5827,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z7209,Z2658,Z2658⟩,Z3733⟩,⟨⟨Z797,Z5415,Z797,Z797⟩,⟨Z1965,Z6182,Z1965,Z1965⟩,⟨(R u57 Z2940 57),Z7534,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4924 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5558 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6682 u116 116),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3317⟩,⟨⟨Z440,(R Z5195 u96 96),Z440,Z440⟩,⟨(R u84 Z1434 84),Z5724,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2493 108),Z6894,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3545⟩,⟨⟨(R Z625 u15 15),(R Z5331 u93 93),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u100 Z1749 100),Z5856,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u117 Z2758 117),Z7266,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3787⟩,⟨⟨(R u65 Z856 65),(R Z5435 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),Z6302,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4771 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4950,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1207 u20 20),(R Z5584 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2323,(R (R Z6762 u68 68) u116 116),Z2323,Z2323⟩,Z3355⟩,⟨⟨Z480,(R Z5227 u93 93),Z480,Z480⟩,⟨(R u30 Z1521 30),Z5773,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6971,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3610⟩,⟨⟨Z689,(R Z5350 u96 96),Z689,Z689⟩,⟨(R u100 Z1793 100),(R (R Z5990 u28 28) u68 68),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2816 126),Z7402,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3840⟩,⟨⟨(R u84 Z905 84),Z5479,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u57 Z2093 57),Z6370,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),(R Z7703 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4812⟩⟩,⟨⟨⟨Z292,(R Z4978 u93 93),Z292,Z292⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5614 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2393 126),(R Z6801 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3422⟩,⟨⟨(R Z514 u15 15),(R Z5246 u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u30 Z1609 30),Z5802,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2612 u116 116),Z7073,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3663⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5385,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u117 Z1914 117),Z6082,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2888,(R (R Z7451 u28 28) u116 116),Z2888,Z2888⟩,Z3884⟩,⟨⟨(R u84 Z997 84),Z5508,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6494 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3200 126),(R Z7745 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4836 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u30 Z1087 30),(R Z5544 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u108 Z2220 108),Z6590,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3258 u125 125),(R Z7794 u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z5039,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,(R Z5638 u96 96),Z1379,Z1379⟩,⟨Z2454,(R Z6853 u68 68),Z2454,Z2454⟩,Z3495⟩,⟨⟨Z575,(R Z5314 u96 96),Z575,Z575⟩,⟨Z1712,Z5837,Z1712,Z1712⟩,⟨(R Z2662 u116 116),Z7232,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3756⟩,⟨⟨(R u1 Z817 1),(R Z5421 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1973,Z6198,Z1973,Z1973⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7541,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4934,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5565 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6713 u68 68),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3323⟩,⟨⟨Z459,Z5203,Z459,Z459⟩,⟨Z1461,Z5737,Z1461,Z1461⟩,⟨(R u108 Z2499 108),(R Z6899 u116 116),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3564⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5335 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u100 Z1753 100),Z5867,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7286,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3799⟩,⟨⟨(R Z885 u20 20),(R Z5440 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2045,Z6318,Z2045,Z2045⟩,⟨Z3018,Z7638,Z3018,Z3018⟩,Z4788⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4956,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1235,(R Z5600 u96 96),Z1235,Z1235⟩,⟨(R Z2342 u125 125),(R Z6774 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3373⟩,⟨⟨Z485,(R Z5232 u93 93),Z485,Z485⟩,⟨Z1557,Z5778,Z1557,Z1557⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6992 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩,⟨⟨(R Z699 u94 94),Z5371,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1845 100),(R Z6006 u68 68),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2842,(R Z7424 u28 28),Z2842,Z2842⟩,Z3860⟩,⟨⟨Z910,Z5486,Z910,Z910⟩,⟨(R u121 Z2117 121),Z6406,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),Z7720,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4818 u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z4983 u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1328,(R Z5618 u96 96),Z1328,Z1328⟩,⟨Z2402,(R Z6823 u68 68),Z2402,Z2402⟩,Z3428⟩,⟨⟨Z522,Z5277,Z522,Z522⟩,⟨Z1659,Z5808,Z1659,Z1659⟩,⟨Z2623,(R Z7132 u28 28),Z2623,Z2623⟩,Z3690⟩,⟨⟨Z758,Z5390,Z758,Z758⟩,⟨Z1928,Z6114,Z1928,Z1928⟩,⟨(R (R Z2902 u54 54) u64 64),Z7458,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4203 u96 96)⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),(R (R Z5513 u93 93) u96 96),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u108 Z2175 108),Z6510,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3205 126),(R Z7751 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4865,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R Z5519 u93 93) u96 96),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z2204,(R Z6534 u28 28),Z2204,Z2204⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7760 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4989 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1340 u94 94),(R Z5625 u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2413,(R Z6833 u68 68),Z2413,Z2413⟩,Z3443⟩,⟨⟨(R u79 Z538 79),Z5297,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u1 Z1672 1),Z5817,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,(R Z7192 u28 28),Z2635,Z2635⟩,Z3710⟩,⟨⟨Z776,Z5402,Z776,Z776⟩,⟨(R (R Z1949 u46 46) u54 54),Z6142,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2920,Z7506,Z2920,Z2920⟩,(R (R Z4369 u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4892,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1114,(R Z5550 u93 93),Z1114,Z1114⟩,⟨Z2230,Z6634,Z2230,Z2230⟩,(R u126 Z3291 126)⟩,⟨⟨(R u65 Z418 65),Z5045,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R Z5645 u96 96),Z1392,Z1392⟩,⟨Z2482,Z6887,Z2482,Z2482⟩,Z3505⟩,⟨⟨(R u108 Z591 108),Z5322,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1735 u36 36),Z5845,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2668,(R Z7248 u28 28),Z2668,Z2668⟩,Z3763⟩,⟨⟨(R u65 Z843 65),(R Z5426 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),Z6230,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z7576 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4744⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4939 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z5572 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2291 108),(R (R Z6746 u68 68) u116 116),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3335⟩,⟨⟨Z469,Z5212,Z469,Z469⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5745,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2515 57),Z6909,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3575⟩,⟨⟨Z663,(R Z5342 u96 96),Z663,Z663⟩,⟨Z1765,(R Z5962 u68 68),Z1765,Z1765⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7341 u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3826⟩,⟨⟨Z895,Z5467,Z895,Z895⟩,⟨(R u100 Z2068 100),(R Z6342 u116 116),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z3029 57),Z7679,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4798⟩⟩,⟨⟨⟨Z247,(R Z4969 u93 93),Z247,Z247⟩,⟨(R u121 Z1265 121),(R Z5606 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2380 126),(R Z6788 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3384⟩,⟨⟨Z490,(R Z5238 u96 96),Z490,Z490⟩,⟨(R Z1574 u15 15),Z5790,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7006,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3642⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5377,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨(R u117 Z2853 117),Z7438,(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z3866⟩,⟨⟨(R Z940 u20 20),Z5496,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2126 121),Z6430,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R Z7735 u28 28),Z3071,Z3071⟩,(R Z4828 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4870,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1049 u53 53),(R Z5535 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2210 u44 44),(R Z6550 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3242,(R Z7767 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u7 Z339 7),Z5018,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R Z5630 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u79 Z2431 79),(R (R Z6841 u28 28) u68 68),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3469⟩,⟨⟨Z548,Z5302,Z548,Z548⟩,⟨(R u65 Z1695 65),Z5823,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z7204,Z2655,Z2655⟩,Z3718⟩,⟨⟨(R Z783 u15 15),Z5407,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1957,Z6166,Z1957,Z1957⟩,⟨(R Z2927 u116 116),(R Z7522 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4921,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),(R Z5554 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6654,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z428 65),Z5056,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1424,(R Z5652 u96 96),Z1424,Z1424⟩,⟨Z2488,(R Z6891 u28 28),Z2488,Z2488⟩,Z3521⟩,⟨⟨(R Z620 u15 15),(R (R Z5327 u93 93) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u100 Z1740 100),Z5852,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7254 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3782⟩,⟨⟨(R u65 Z851 65),(R Z5432 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z6286 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4749⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4946,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5578 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6754 u28 28) u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3351⟩,⟨⟨Z477,(R Z5224 u93 93),Z477,Z477⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5759,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6936 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3598⟩,⟨⟨Z680,(R Z5346 u96 96),Z680,Z680⟩,⟨(R Z1788 u36 36),(R Z5978 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2812 126),(R Z7357 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3833⟩,⟨⟨(R u84 Z902 84),Z5475,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 Z2086 57),Z6358,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z7697,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4803⟩⟩,⟨⟨⟨Z272,(R Z4974 u93 93),Z272,Z272⟩,⟨(R u121 Z1277 121),(R Z5610 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),(R (R Z6796 u28 28) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3390⟩,⟨⟨Z496,(R Z5242 u96 96),Z496,Z496⟩,⟨(R u79 Z1598 79),Z5799,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2608 u116 116),Z7048,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3649⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5382,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1902,Z6058,Z1902,Z1902⟩,⟨Z2878,(R Z7445 u28 28),Z2878,Z2878⟩,Z3881⟩,⟨⟨(R u84 Z947 84),Z5502,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2145,Z6450,Z2145,Z2145⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7740 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4832 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4876,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R Z5540 u93 93),Z1077,Z1077⟩,⟨Z2215,Z6570,Z2215,Z2215⟩,⟨Z3254,Z7775,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z343 7),Z5027,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R Z5635 u96 96),Z1372,Z1372⟩,⟨(R u79 Z2443 79),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3475⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5311,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),Z5830,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z7217 u28 28),Z2659,Z2659⟩,Z3735⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5416,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1966,Z6186,Z1966,Z1966⟩,⟨(R u57 Z2945 57),(R Z7537 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4465 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4926,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5559 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6686,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3318⟩,⟨⟨Z452,Z5199,Z452,Z452⟩,⟨(R u84 Z1435 84),Z5727,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2495,Z6895,Z2495,Z2495⟩,Z3546⟩,⟨⟨(R u79 Z626 79),(R Z5332 u93 93),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u100 Z1750 100),Z5860,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u117 Z2761 117),Z7267,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3789⟩,⟨⟨Z859,(R Z5436 u96 96),Z859,Z859⟩,⟨Z2030,Z6306,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4784⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4951,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1208 u20 20),(R Z5585 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2332,(R Z6768 u68 68),Z2332,Z2332⟩,Z3357⟩,⟨⟨Z482,(R Z5228 u93 93),Z482,Z482⟩,⟨Z1553,Z5774,Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6973,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩,⟨⟨Z691,(R Z5351 u96 96),Z691,Z691⟩,⟨(R u100 Z1794 100),(R Z5994 u68 68),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2818 126),Z7405,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3854⟩,⟨⟨(R u84 Z906 84),Z5480,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 Z2095 57),Z6382,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z7706,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4813 u93 93) u96 96)⟩⟩,⟨⟨⟨Z293,(R Z4980 u96 96),Z293,Z293⟩,⟨Z1316,(R Z5615 u96 96),Z1316,Z1316⟩,⟨(R u126 Z2394 126),(R Z6803 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3424⟩,⟨⟨(R Z515 u15 15),Z5268,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1614,Z5804,Z1614,Z1614⟩,⟨Z2613,(R Z7080 u116 116),Z2613,Z2613⟩,Z3665⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5387,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6094 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2897,(R Z7452 u28 28),Z2897,Z2897⟩,Z3885⟩,⟨⟨(R u84 Z998 84),(R (R Z5510 u93 93) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6498,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3201 126),(R (R Z7746 u28 28) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4837 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5545 u93 93),Z1088,Z1088⟩,⟨(R u108 Z2222 108),(R Z6594 u116 116),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3259 u125 125),Z7834,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z5040,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R Z5640 u96 96),Z1388,Z1388⟩,⟨Z2463,(R (R Z6854 u68 68) u116 116),Z2463,Z2463⟩,Z3498⟩,⟨⟨(R u108 Z576 108),Z5316,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1729,Z5838,Z1729,Z1729⟩,⟨(R Z2663 u116 116),Z7233,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3758⟩,⟨⟨(R u1 Z823 1),(R Z5422 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1974,Z6206,Z1974,Z1974⟩,⟨(R u121 Z2949 121),Z7552,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4736⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4935,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5566 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2284 108),(R Z6717 u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3325⟩,⟨⟨Z460,Z5206,Z460,Z460⟩,⟨(R Z1473 u61 61),Z5738,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2500,Z6900,Z2500,Z2500⟩,Z3568⟩,⟨⟨Z652,(R Z5337 u93 93),Z652,Z652⟩,⟨(R u100 Z1754 100),Z5868,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7295,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3800⟩,⟨⟨(R Z887 u20 20),(R Z5441 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2052 u36 36),Z6322,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3019 57),Z7652,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4792⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4964,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5601 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u125 125),(R Z6782 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3375⟩,⟨⟨Z486,(R Z5233 u93 93),Z486,Z486⟩,⟨Z1558,Z5780,Z1558,Z1558⟩,⟨Z2560,(R Z6993 u28 28),Z2560,Z2560⟩,Z3632⟩,⟨⟨(R Z701 u94 94),Z5372,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6010 u68 68),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2843,Z7428,Z2843,Z2843⟩,Z3861⟩,⟨⟨Z915,Z5488,Z915,Z915⟩,⟨(R u121 Z2119 121),(R Z6410 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),Z7724,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4819 u93 93)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z4984 u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1336 u94 94),(R Z5619 u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2404,(R Z6824 u68 68),Z2404,Z2404⟩,Z3430⟩,⟨⟨(R u79 Z525 79),Z5278,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u1 Z1663 1),Z5810,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,(R Z7134 u28 28),Z2626,Z2626⟩,Z3691⟩,⟨⟨Z770,Z5391,Z770,Z770⟩,⟨Z1931,Z6118,Z1931,Z1931⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7459 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4259 u93 93)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R Z5514 u93 93) u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u108 Z2177 108),Z6514,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3207 126),(R (R Z7752 u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4867,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z5520 u93 93) u96 96),Z1023,Z1023⟩,⟨Z2206,(R Z6538 u28 28),Z2206,Z2206⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7761 u28 28) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4990 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R Z5626 u96 96),Z1341,Z1341⟩,⟨Z2418,(R Z6834 u68 68),Z2418,Z2418⟩,Z3445⟩,⟨⟨(R Z543 u67 67),Z5298,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u65 Z1689 65),Z5820,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2637,(R Z7200 u116 116),Z2637,Z2637⟩,Z3712⟩,⟨⟨Z777,Z5403,Z777,Z777⟩,⟨Z1951,Z6150,Z1951,Z1951⟩,⟨Z2924,(R Z7510 u116 116),Z2924,Z2924⟩,(R (R Z4371 u93 93) u96 96)⟩⟩,⟨⟨⟨Z35,Z4895,Z35,Z35⟩,⟨Z1118,(R Z5551 u93 93),Z1118,Z1118⟩,⟨Z2235,Z6642,Z2235,Z2235⟩,(R u126 Z3292 126)⟩,⟨⟨(R u65 Z421 65),Z5046,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R Z5646 u96 96),Z1393,Z1393⟩,⟨(R u108 Z2485 108),Z6888,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3506⟩,⟨⟨(R Z593 u68 68),Z5324,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R Z1736 u36 36),Z5846,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2671,(R Z7249 u28 28),Z2671,Z2671⟩,Z3775⟩,⟨⟨(R u65 Z845 65),(R Z5428 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),Z6258,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z7578 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4942,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R Z5574 u93 93),Z1182,Z1182⟩,⟨Z2295,(R Z6750 u68 68),Z2295,Z2295⟩,Z3337⟩,⟨⟨Z472,Z5220,Z472,Z472⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5750,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2516 57),Z6910,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3579⟩,⟨⟨(R u30 Z664 30),(R Z5343 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1779,(R Z5966 u68 68),Z1779,Z1779⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7347,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3827⟩,⟨⟨Z897,Z5470,Z897,Z897⟩,⟨(R u100 Z2073 100),Z6346,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3030 57),(R Z7692 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4799 u93 93)⟩⟩,⟨⟨⟨Z268,(R Z4970 u93 93),Z268,Z268⟩,⟨(R u121 Z1270 121),(R Z5607 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2382 126),(R (R Z6791 u68 68) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3385⟩,⟨⟨Z491,(R Z5239 u96 96),Z491,Z491⟩,⟨(R Z1577 u15 15),Z5793,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7007 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3644⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5379,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1893,Z6042,Z1893,Z1893⟩,⟨Z2856,Z7439,Z2856,Z2856⟩,Z3868⟩,⟨⟨(R Z941 u20 20),Z5497,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u121 Z2128 121),Z6438,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7736 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4829 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4871,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z5536 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2212 u44 44),(R Z6558 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3243,(R (R Z7768 u28 28) u116 116),Z3243,Z3243⟩⟩,⟨⟨(R u7 Z340 7),Z5019,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R Z5631 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u79 Z2437 79),(R (R Z6842 u28 28) u68 68),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3470⟩,⟨⟨Z551,Z5304,Z551,Z551⟩,⟨(R u65 Z1698 65),Z5825,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,(R Z7205 u28 28),Z2656,Z2656⟩,Z3719⟩,⟨⟨(R u79 Z785 79),Z5409,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1959,Z6174,Z1959,Z1959⟩,⟨(R Z2929 u116 116),(R Z7530 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4441 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4922,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1127 u94 94),(R Z5556 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2274 108),Z6662,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z430 65),Z5193,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1428 84),Z5716,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2489,Z6892,Z2489,Z2489⟩,Z3522⟩,⟨⟨(R Z621 u15 15),(R Z5329 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u100 Z1741 100),Z5854,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R (R Z7255 u28 28) u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3784⟩,⟨⟨(R u65 Z853 65),(R Z5433 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),Z6294,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4750⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1204 u20 20),(R Z5579 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6758 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3352⟩,⟨⟨Z478,(R Z5225 u93 93),Z478,Z478⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5761,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2541 121),(R Z6949 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3602⟩,⟨⟨Z683,(R Z5347 u96 96),Z683,Z683⟩,⟨(R Z1789 u36 36),(R Z5982 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2813 126),Z7367,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3835⟩,⟨⟨(R u84 Z903 84),Z5476,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z2089 57),(R Z6362 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),Z7699,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4806⟩⟩,⟨⟨⟨Z290,(R Z4976 u93 93),Z290,Z290⟩,⟨Z1288,(R Z5611 u96 96),Z1288,Z1288⟩,⟨(R u126 Z2390 126),(R Z6798 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3412⟩,⟨⟨Z503,(R Z5244 u96 96),Z503,Z503⟩,⟨(R (R (R Z1601 u87 87) u93 93) u96 96),Z5800,(R (R (R Z1601 u87 87) u93 93) u96 96),(R (R (R Z1601 u87 87) u93 93) u96 96)⟩,⟨(R Z2610 u116 116),(R Z7051 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3651⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5383,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u117 Z1903 117),(R Z6062 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2884,(R Z7448 u28 28),Z2884,Z2884⟩,Z3882⟩,⟨⟨(R u84 Z952 84),Z5506,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6454 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3116 108),(R Z7742 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4833 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R Z5541 u93 93),Z1079,Z1079⟩,⟨(R u108 Z2217 108),Z6574,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3255,(R Z7780 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z344 7),Z5036,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,(R Z5636 u96 96),Z1375,Z1375⟩,⟨(R u79 Z2446 79),(R Z6850 u68 68),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3489⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5312,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1704 65),Z5835,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),Z7227,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3737⟩,⟨⟨Z811,(R (R Z5418 u93 93) u96 96),Z811,Z811⟩,⟨Z1971,Z6190,Z1971,Z1971⟩,⟨(R u57 Z2946 57),Z7538,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4721⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4927,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R Z5563 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2280 108),(R Z6702 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3319⟩,⟨⟨Z453,Z5201,Z453,Z453⟩,⟨(R Z1443 u96 96),Z5731,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u108 Z2497 108),Z6896,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3547⟩,⟨⟨(R u79 Z629 79),(R Z5333 u93 93),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u100 Z1751 100),Z5861,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u117 Z2764 117),Z7272,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3793⟩,⟨⟨Z864,(R Z5437 u96 96),Z864,Z864⟩,⟨Z2038,(R Z6310 u28 28),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4952 u93 93),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1221 84),(R Z5586 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,(R (R Z6769 u28 28) u68 68),Z2336,Z2336⟩,Z3359⟩,⟨⟨Z483,(R Z5229 u93 93),Z483,Z483⟩,⟨Z1554,Z5776,Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6983,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩,⟨⟨Z693,Z5364,Z693,Z693⟩,⟨(R u100 Z1799 100),(R Z5998 u68 68),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2825,(R Z7409 u116 116),Z2825,Z2825⟩,Z3858⟩,⟨⟨Z907,Z5482,Z907,Z907⟩,⟨(R u121 Z2112 121),(R Z6394 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3055 121),Z7707,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4816 u93 93)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4981 u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1317,(R Z5616 u96 96),Z1317,Z1317⟩,⟨Z2396,(R (R Z6808 u28 28) u68 68),Z2396,Z2396⟩,Z3425⟩,⟨⟨(R Z518 u15 15),Z5270,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u30 Z1620 30),Z5805,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2619,(R Z7097 u28 28),Z2619,Z2619⟩,Z3672⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5388,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1924,Z6102,Z1924,Z1924⟩,⟨(R (R Z2899 u54 54) u64 64),Z7454,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4065 u93 93)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5511 u93 93) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z2166 108),Z6502,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3202 126),(R Z7747 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4888,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R Z5546 u93 93),Z1103,Z1103⟩,⟨(R u108 Z2223 108),Z6602,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u1 Z398 1),Z5041,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R Z5641 u96 96),Z1389,Z1389⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6884,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3500⟩,⟨⟨(R u108 Z582 108),Z5317,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1731,Z5840,Z1731,Z1731⟩,⟨(R Z2664 u116 116),(R Z7236 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3759⟩,⟨⟨(R u1 Z825 1),(R Z5423 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1975,Z6214,Z1975,Z1975⟩,⟨(R u121 Z2951 121),Z7554,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4936,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R Z5567 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6720 u68 68),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3326⟩,⟨⟨Z461,Z5207,Z461,Z461⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5740,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2504,Z6903,Z2504,Z2504⟩,Z3569⟩,⟨⟨Z653,(R Z5338 u93 93),Z653,Z653⟩,⟨Z1755,Z5872,Z1755,Z1755⟩,⟨(R (R u117 Z2770 117) u125 125),Z7314,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3823⟩,⟨⟨(R u84 Z891 84),(R Z5442 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z2053 u36 36),Z6326,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3020 57),Z7655,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4793⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4965,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5602 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2346 u125 125),(R (R Z6783 u28 28) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3378⟩,⟨⟨Z487,(R Z5234 u93 93),Z487,Z487⟩,⟨Z1560,Z5781,Z1560,Z1560⟩,⟨Z2570,(R Z6995 u28 28),Z2570,Z2570⟩,Z3633⟩,⟨⟨(R Z702 u94 94),Z5373,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6018 u68 68),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2848 u53 53),(R Z7432 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z3862⟩,⟨⟨Z917,Z5492,Z917,Z917⟩,⟨(R u121 Z2121 121),Z6414,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),(R Z7730 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4985 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1337 u94 94),(R Z5620 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2407,(R (R Z6827 u68 68) u116 116),Z2407,Z2407⟩,Z3433⟩,⟨⟨Z529,Z5283,Z529,Z529⟩,⟨(R u1 Z1666 1),Z5814,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,(R (R Z7135 u28 28) u116 116),Z2629,Z2629⟩,Z3696⟩,⟨⟨Z771,Z5396,Z771,Z771⟩,⟨Z1937,Z6126,Z1937,Z1937⟩,⟨Z2912,(R Z7491 u28 28),Z2912,Z2912⟩,(R Z4263 u96 96)⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R Z5515 u93 93) u96 96),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z2187,Z6522,Z2187,Z2187⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7753 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,Z4861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R Z5533 u93 93),Z1044,Z1044⟩,⟨Z2207,(R Z6542 u28 28),Z2207,Z2207⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7762 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z5010,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1353,(R Z5627 u96 96),Z1353,Z1353⟩,⟨(R Z2425 u15 15),(R (R Z6839 u28 28) u68 68),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3446⟩,⟨⟨Z546,Z5300,Z546,Z546⟩,⟨(R u65 Z1692 65),Z5821,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z7201,Z2639,Z2639⟩,Z3713⟩,⟨⟨(R Z779 u15 15),Z5405,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1952,Z6158,Z1952,Z1952⟩,⟨(R Z2925 u116 116),Z7513,(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4897,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1121,(R Z5552 u93 93),Z1121,Z1121⟩,⟨Z2241,(R Z6646 u116 116),Z2241,Z2241⟩,(R u126 Z3293 126)⟩,⟨⟨(R u65 Z422 65),Z5048,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1422 84),(R Z5650 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2486 108),Z6889,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3517⟩,⟨⟨Z599,Z5325,Z599,Z599⟩,⟨(R Z1738 u36 36),Z5850,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2677,(R Z7250 u28 28),Z2677,Z2677⟩,Z3776⟩,⟨⟨(R u65 Z847 65),(R Z5429 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),Z6266,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z7588 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4746⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4943,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1191,(R Z5575 u93 93),Z1191,Z1191⟩,⟨Z2308,(R Z6752 u68 68),Z2308,Z2308⟩,Z3339⟩,⟨⟨Z473,Z5221,Z473,Z473⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5753,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2522 57),Z6911,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3591⟩,⟨⟨(R u30 Z666 30),(R Z5344 u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1782,(R Z5970 u68 68),Z1782,Z1782⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7348,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3829⟩,⟨⟨Z899,Z5471,Z899,Z899⟩,⟨(R (R Z2080 u72 72) u103 103),Z6350,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u57 Z3031 57),(R Z7694 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4800 u96 96)⟩⟩,⟨⟨⟨Z269,(R Z4972 u93 93),Z269,Z269⟩,⟨(R u121 Z1271 121),(R Z5608 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2384 126),(R Z6794 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3386⟩,⟨⟨Z492,(R Z5240 u96 96),Z492,Z492⟩,⟨(R Z1578 u15 15),Z5794,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7042,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3645⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5380,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1894 u53 53),Z6046,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2862 117),Z7443,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3875⟩,⟨⟨(R Z942 u20 20),Z5498,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2131,(R Z6442 u116 116),Z2131,Z2131⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7738 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4830 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5537 u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R Z2213 u44 44),(R (R Z6562 u28 28) u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3244,Z7771,Z3244,Z3244⟩⟩,⟨⟨(R u7 Z341 7),Z5020,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R Z5632 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2439,(R (R Z6843 u28 28) u68 68),Z2439,Z2439⟩,Z3471⟩,⟨⟨Z557,Z5305,Z557,Z557⟩,⟨(R u65 Z1700 65),Z5826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z7206,Z2657,Z2657⟩,Z3722⟩,⟨⟨(R u79 Z788 79),Z5410,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1963,Z6178,Z1963,Z1963⟩,⟨(R Z2930 u116 116),Z7533,(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4923 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1128 u94 94),(R Z5557 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6666 u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R Z3315 u96 96)⟩,⟨⟨Z436,(R Z5194 u93 93),Z436,Z436⟩,⟨(R u84 Z1429 84),Z5723,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2491 108),Z6893,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3524⟩,⟨⟨(R Z623 u15 15),(R Z5330 u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1743,Z5855,Z1743,Z1743⟩,⟨(R u117 Z2757 117),(R Z7263 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3786⟩,⟨⟨(R u65 Z854 65),(R Z5434 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),Z6298,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7592 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5580 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6759 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3353⟩,⟨⟨Z479,(R Z5226 u93 93),Z479,Z479⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5766,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2542 121),(R Z6961 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3608⟩,⟨⟨Z687,(R Z5349 u96 96),Z687,Z687⟩,⟨(R Z1790 u36 36),(R Z5986 u68 68),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2815 126),(R Z7401 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3837⟩,⟨⟨(R u84 Z904 84),Z5478,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u57 Z2091 57),Z6366,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3045 121),Z7700,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4810⟩⟩,⟨⟨⟨Z291,(R Z4977 u93 93),Z291,Z291⟩,⟨(R u30 Z1305 30),(R Z5612 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2391 126),(R Z6800 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3413⟩,⟨⟨Z509,(R Z5245 u96 96),Z509,Z509⟩,⟨(R u30 Z1608 30),Z5801,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2611,(R Z7072 u28 28),Z2611,Z2611⟩,Z3661⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5384,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u117 Z1905 117),Z6066,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2885,(R Z7450 u28 28),Z2885,Z2885⟩,Z3883⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5507,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6486 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3119 u116 116),(R Z7743 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4835 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R Z5542 u93 93),Z1082,Z1082⟩,⟨(R u108 Z2219 108),Z6582,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3257,(R Z7789 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z387,Z5037,Z387,Z387⟩,⟨Z1378,(R Z5637 u96 96),Z1378,Z1378⟩,⟨(R Z2448 u103 103),(R Z6851 u68 68),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3491⟩,⟨⟨Z573,(R Z5313 u93 93),Z573,Z573⟩,⟨Z1706,Z5836,Z1706,Z1706⟩,⟨(R Z2661 u116 116),(R Z7228 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3754⟩,⟨⟨(R u1 Z814 1),(R Z5420 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1972,(R Z6194 u28 28),Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z7540,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4931,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z5564 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6710 u116 116),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3322⟩,⟨⟨Z456,Z5202,Z456,Z456⟩,⟨(R u30 Z1449 30),Z5736,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u108 Z2498 108),Z6898,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3550⟩,⟨⟨Z632,(R Z5334 u93 93),Z632,Z632⟩,⟨(R u100 Z1752 100),Z5862,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7278,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3794⟩,⟨⟨Z882,(R Z5438 u96 96),Z882,Z882⟩,⟨Z2044,Z6314,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7635,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4786 u96 96)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4953 u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5599 u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2339,(R Z6773 u68 68),Z2339,Z2339⟩,Z3372⟩,⟨⟨Z484,(R Z5230 u93 93),Z484,Z484⟩,⟨Z1555,Z5777,Z1555,Z1555⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6987,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3619⟩,⟨⟨Z696,Z5367,Z696,Z696⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6002 u68 68),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2830,(R Z7413 u28 28),Z2830,Z2830⟩,Z3859⟩,⟨⟨Z908,Z5485,Z908,Z908⟩,⟨(R u121 Z2115 121),Z6398,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3056 121),Z7718,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4817 u93 93)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4982 u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1322,(R Z5617 u96 96),Z1322,Z1322⟩,⟨Z2401,(R Z6821 u68 68),Z2401,Z2401⟩,Z3427⟩,⟨⟨(R Z519 u15 15),Z5276,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5806,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2620,(R Z7128 u28 28),Z2620,Z2620⟩,Z3689⟩,⟨⟨(R u79 Z754 79),Z5389,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1925,Z6110,Z1925,Z1925⟩,⟨(R (R Z2900 u54 54) u64 64),Z7456,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5512 u93 93) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2171,Z6506,Z2171,Z2171⟩,⟨(R u126 Z3204 126),(R Z7749 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4889,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z5548 u93 93),Z1105,Z1105⟩,⟨(R u108 Z2224 108),Z6618,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u1 Z404 1),Z5042,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1390,(R Z5642 u96 96),Z1390,Z1390⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6885,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3501⟩,⟨⟨(R u108 Z585 108),Z5318,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1732,Z5841,Z1732,Z1732⟩,⟨Z2665,Z7242,Z2665,Z2665⟩,Z3760⟩,⟨⟨(R u1 Z827 1),(R Z5424 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1976,Z6222,Z1976,Z1976⟩,⟨(R u121 Z2952 121),Z7558,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4738 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4937,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5570 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6737 u68 68),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3328⟩,⟨⟨Z462,(R Z5208 u93 93),Z462,Z462⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5741,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2507,Z6905,Z2507,Z2507⟩,Z3572⟩,⟨⟨Z654,(R Z5339 u93 93),Z654,Z654⟩,⟨Z1756,(R Z5954 u68 68),Z1756,Z1756⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7322 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3824⟩,⟨⟨(R u84 Z892 84),Z5462,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z2055 u36 36),Z6330,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3021 57),Z7661,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4794⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4966 u93 93) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5603 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2347 u125 125),(R Z6784 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3380⟩,⟨⟨Z488,(R Z5236 u96 96),Z488,Z488⟩,⟨Z1566,Z5786,Z1566,Z1566⟩,⟨Z2576,(R Z6996 u28 28),Z2576,Z2576⟩,Z3635⟩,⟨⟨(R Z703 u94 94),Z5375,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z6022 u68 68) u116 116),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2850,(R Z7434 u28 28),Z2850,Z2850⟩,Z3863⟩,⟨⟨Z935,Z5493,Z935,Z935⟩,⟨(R u121 Z2123 121),Z6418,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),(R Z7733 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4825 u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4986 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1338,(R Z5623 u96 96),Z1338,Z1338⟩,⟨Z2409,(R Z6830 u68 68),Z2409,Z2409⟩,Z3437⟩,⟨⟨(R u79 Z531 79),Z5292,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u1 Z1668 1),Z5815,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,Z7142,Z2632,Z2632⟩,Z3707⟩,⟨⟨Z774,Z5397,Z774,Z774⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6130 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2913,Z7501,Z2913,Z2913⟩,Z4293⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R Z5516 u93 93) u96 96),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2189,(R Z6526 u116 116),Z2189,Z2189⟩,⟨Z3211,(R Z7754 u28 28),Z3211,Z3211⟩,Z4862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25361 ok25361)
