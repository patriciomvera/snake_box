import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32838 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 14630469704) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 7674737322161552801800) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 7674737344151785357360) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 221195) (lf 14227767307) (lf 221195) (lf 221195)) (node (lf 12550774955) (lf 864790089333997620) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 7305703363693911605260) (lf 114912724082885) (lf 114912724082885)) (lf 132506722107568)) (node (node (lf 14026940557) (lf 1080987063388209163) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 1080966172667084858) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 8560199058696801173524) (lf 14698569875) (lf 14698569875)) (lf 3178765)) (node (node (lf 48930482233367) (lf 9150404801462079504412) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276699) (lf 9150621008329054142554) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070875) (lf 7969885237237047148570) (lf 14967070875) (lf 14967070875)) (lf 3440955))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 126458467762266) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 7453151215494289850380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044872) (lf 8560262132181328658494) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 95118293049477) (lf 1032199) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 9150503893848021368884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 8781541968785162420236) (lf 6375989319) (lf 6375989319)) (lf 958517)) (node (node (lf 12013756563) (lf 126454038577176) (lf 12013756563) (lf 12013756563)) (node (lf 4094074917) (lf 105561572573248) (lf 4094074917) (lf 4094074917)) (node (lf 16577716441) (lf 7010510428015306260502) (lf 16577716441) (lf 16577716441)) (lf 3293463)) (node (node (lf 118757524684948) (lf 112161729380396) (lf 118757524684948) (lf 118757524684948)) (node (lf 4094009373) (lf 936830094608564244) (lf 4094009373) (lf 4094009373)) (node (lf 1745053) (lf 936853181466918944) (lf 1745053) (lf 1745053)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 918817891967762443) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499043) (lf 7084360466799689891884) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852101) (lf 6125012663782550487052) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574823) (lf 8781623065464292442182) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 864791188308672523) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 8264979114614571089974) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 7305586274501646270484) (lf 62128917192783) (lf 62128917192783)) (lf 13872496543863466164312)) (node (node (lf 99516071190661) (lf 981868287690866712) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841239) (lf 1035933475868033088) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568620961942) (lf 8560145016600784257046) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3277089)) (node (node (lf 8043492070650799079562) (lf 131953475846196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 675614713043927048) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070879) (lf 1044953867785797664) (lf 14967070879) (lf 14967070879)) (lf 3342673))) (node (node (node (lf 1237127) (lf 11543085067) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 9150449846254446313516) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 909804095509102604) (lf 13758980291) (lf 13758980291)) (lf 62129856913457)) (node (node (lf 1695903) (lf 981890277923356683) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 9150539923744552026166) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069898670284) (lf 7010528441314304147476) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 14093884496544365527102)) (node (node (lf 10256632915856673923078) (lf 105563585773596) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8120705079) (lf 136347898544200) (lf 8120705079) (lf 8120705079)) (node (lf 15101272217) (lf 765696601867157530) (lf 15101272217) (lf 15101272217)) (lf 3522861)) (node (node (lf 86322065875085) (lf 112162668904506) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 999873890375434248) (lf 12953567408) (lf 12953567408)) (node (lf 15637979301) (lf 8781587019075087368230) (lf 15637979301) (lf 15637979301)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 14966579351) (lf 16643981384) (lf 14966579351) (lf 14966579351)) (node (lf 11953832472922519257092) (lf 8560226073697495678984) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 8781587024572645507120) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 15033491552) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 8265006135112823734324) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 8560081960708442816524) (lf 112713566560397) (lf 112713566560397)) (lf 974931)) (node (node (lf 936845489248239752) (lf 85772107743256) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959873587) (lf 9150503897146556252218) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 8781587009179482718228) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3326221)) (node (node (lf 2214797333) (lf 954848888547246108) (lf 2214797333) (lf 2214797333)) (node (lf 104466155389082) (lf 9150666047623862812768) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066907) (lf 972868784883023904) (lf 122610245066907) (lf 122610245066907)) (lf 3162431))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 3422904355) (lf 126458870415456) (lf 3422904355) (lf 3422904355)) (node (lf 15503843527) (lf 8559955859918876213260) (lf 15503843527) (lf 15503843527)) (node (lf 16712081641) (lf 8560181070686570725444) (lf 16712081641) (lf 16712081641))) (node (node (lf 7526974222789667537028) (lf 1008900880973791243) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768634421388) (lf 9150539922645040398388) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448519) (lf 7969930265536739541004) (lf 14027448519) (lf 14027448519)) (lf 8121147447)) (node (node (lf 29139004497941) (lf 6641602569237720039448) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 8855355995265201438784) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577667223) (lf 7305676347593705472022) (lf 16577667223) (lf 16577667223)) (lf 3277083)) (node (node (lf 1269787) (lf 131952938975276) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 936845487771353136) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 1071961172301299744) (lf 69825498701915) (lf 69825498701915)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 1008889888475185176) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 9150395803058917769260) (lf 12148121765) (lf 12148121765)) (node (lf 48933166948361) (lf 7231817308207136849932) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361578709332299202606) (lf 8781623070961850581072) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187979) (lf 1080963973643681803) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 8043645207327418089526) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 7231817312605183361044) (lf 62128917192777) (lf 62128917192777)) (lf 136905708339416)) (node (node (lf 117110136348821) (lf 1116976278525247512) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322647) (lf 981896874993221704) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 7674728322658879438870) (lf 66526963769429) (lf 66526963769429)) (lf 3309861)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (node (lf 864796144299327662) (lf 7231799291609604079624) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690018337) (lf 7969786164642314584102) (lf 53332690018337) (lf 53332690018337)) (lf 3473749))) (node (node (node (lf 9739988966106397196292) (lf 12214919222) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981061849222) (lf 9150593961442522431532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698504387) (lf 1071933684510359564) (lf 14698504387) (lf 14698504387)) (lf 13577312605488510992464)) (node (node (lf 1140957193) (lf 1116998269764829248) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 1008906380545622070) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898670224) (lf 7305703368091958116372) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3260675)) (node (node (lf 100615985504407) (lf 123155772080156) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120606745) (lf 8855419052257054507084) (lf 8120606745) (lf 8120606745)) (node (lf 136903762026649) (lf 909811792090497050) (lf 136903762026649) (lf 136903762026649)) (lf 3309873)) (node (node (lf 86321998758028) (lf 12483280954) (lf 86321998758028) (lf 86321998758028)) (node (lf 1581232) (lf 7305658325498614562824) (lf 1581232) (lf 1581232)) (node (lf 1605796) (lf 7305703380186586021930) (lf 1605796) (lf 1605796)) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 53328528777241) (lf 131955086458956) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758931077) (lf 666609712812425228) (lf 13758931077) (lf 13758931077)) (node (lf 1108013067185733798) (lf 7674728344649111994430) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 42334217805837) (lf 15436177510) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 954862082686779444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 7969849200743446724620) (lf 1695823) (lf 1695823)) (lf 811091)) (node (node (lf 1812127763) (lf 98966247473176) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 9150593969139103825978) (lf 12148170899) (lf 12148170899)) (node (lf 14564368533) (lf 792716001010778134) (lf 14564368533) (lf 14564368533)) (lf 3260687)) (node (node (lf 5972959257) (lf 9150620974244193681436) (lf 5972959257) (lf 5972959257)) (node (lf 4094124085) (lf 666609718516678668) (lf 4094124085) (lf 4094124085)) (node (lf 1843419) (lf 882802288551657504) (lf 1843419) (lf 1843419)) (lf 3350935))) (node (node (node (lf 1597603) (lf 9060286475) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 131956831289446) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 7231799293808627335180) (lf 57729259987013) (lf 57729259987013)) (node (lf 1949866) (lf 8191291225207982391364) (lf 1949866) (lf 1949866))) (node (node (lf 139275) (lf 864790088797028363) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 981883683269722164) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 8560262104693537964044) (lf 14966972619) (lf 14966972619)) (lf 16712130791)) (node (node (lf 83417800140907063963435012) (lf 7822230218754297856024) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148048020) (lf 8855392024062220468288) (lf 12148048020) (lf 12148048020)) (node (lf 16577716423) (lf 7674638250666331865110) (lf 16577716423) (lf 16577716423)) (lf 3391773)) (node (node (lf 85232590831888008332066826) (lf 102266661453876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 5682227753418909384712) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756454942) (lf 1071964470836232224) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 83571339624459) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8855256905078282829868) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 7969687071156861091852) (lf 57729796874249) (lf 57729796874249)) (lf 16175194287)) (node (node (lf 1695889) (lf 100064014286859) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 954863182198407222) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 8559982885914686996500) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1007675)) (node (node (lf 7822230220957885309074) (lf 8265096191712208519192) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161174) (lf 1080980466318344264) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426865689) (lf 7969885235038023893014) (lf 66526426865689) (lf 66526426865689)) (lf 3260711)) (node (node (lf 18143888187405) (lf 119858981978166) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 693629111553441800) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457315872) (lf 8781505954281794551846) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391835))) (node (node (node (lf 9740205143287027277830) (lf 12886007872) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 819754093060210740) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 8781397853597086302220) (lf 44535388921869) (lf 44535388921869)) (lf 132507192074449)) (node (node (lf 2214731785) (lf 126452897726536) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 1116992771602710582) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933395) (lf 7305793440084505690132) (lf 5704933395) (lf 5704933395)) (lf 3514795)) (node (node (lf 12282159251) (lf 6862963500321660567580) (lf 12282159251) (lf 12282159251)) (node (lf 1405189058732671000) (lf 981901275455766612) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 52232909905995) (lf 8191120065332397817882) (lf 52232909905995) (lf 52232909905995)) (lf 3506485)) (node (node (lf 4228128799) (lf 119859653066816) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 7231979435594699227144) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 7969885246033140170794) (lf 61029942616103) (lf 61029942616103)) (lf 3244399)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 123159530176596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027628456416746422278) (lf 6493920523659648335884) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129454243913) (lf 7969903271426765963326) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017453136398098442) (lf 16107266160) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 1116991671688036404) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 8781532961585907662860) (lf 7449747535) (lf 7449747535)) (lf 1728691)) (node (node (lf 14161191059) (lf 112160387203096) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 954868679756546112) (lf 12550824099) (lf 12550824099)) (node (lf 14967054547) (lf 936831191234117654) (lf 14967054547) (lf 14967054547)) (lf 3162391)) (node (node (lf 119307280507017) (lf 100067101294636) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 909804098797781004) (lf 4362575917) (lf 4362575917)) (node (lf 1843413) (lf 999895880608120864) (lf 1843413) (lf 1843413)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 774702701744422923) (lf 1409359877) (lf 1409359877)) (node (lf 801734203301724323) (lf 16107159664) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 44535120453641) (lf 7969669056758351577100) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194637) (lf 8560262135479863541828) (lf 7584194637) (lf 7584194637))) (node (node (lf 90119) (lf 98964502642699) (lf 90119) (lf 90119)) (node (lf 7449468971) (lf 1116991672091082804) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 675621310113693716) (lf 16040845519) (lf 16040845519)) (lf 16577781943)) (node (node (lf 99516339626131) (lf 9150404799263056248856) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691307031) (lf 9150566950839874437184) (lf 3691307031) (lf 3691307031)) (node (lf 1108007568621060294) (lf 7231979443291280621590) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3522845)) (node (node (lf 120409073885339) (lf 116560312827956) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405495) (lf 5682263782215928414216) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321435) (lf 1044946171204288544) (lf 15101321435) (lf 15101321435)) (lf 3490125))) (node (node (node (lf 188423) (lf 864776894657298443) (lf 188423) (lf 188423)) (node (lf 10847144912192639614982) (lf 837764097147093036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175202411205714526218) (lf 792710503452639244) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16040911023)) (node (node (lf 1302663) (lf 1080966172666970123) (lf 1302663) (lf 1302663)) (node (lf 62125695688749) (lf 8043699250522946633782) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353741) (lf 936830091722489876) (lf 132506252353741) (lf 132506252353741)) (lf 69826438225983)) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 4362526773) (lf 1117012562409111624) (lf 4362526773) (lf 4362526773)) (node (lf 15101272277) (lf 7969930271034297679894) (lf 15101272277) (lf 15101272277)) (lf 3195179)) (node (node (lf 85835946946058649289785356) (lf 136351656640566) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738356162593) (lf 882780298318970888) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321425) (lf 7674737338654227218470) (lf 15101321425) (lf 15101321425)) (lf 3539291))) (node (node (node (lf 83572078723204) (lf 1138760) (lf 83572078723204) (lf 83572078723204)) (node (lf 96218878664867) (lf 819754096684089396) (lf 96218878664867) (lf 96218878664867)) (node (lf 12249124497688531386436) (lf 8191120057635816423436) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132507124957392)) (node (node (lf 5436088337) (lf 116556688949259) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 8265006138411358617658) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794259) (lf 7969885233938512265236) (lf 1794259) (lf 1794259)) (lf 3227913)) (node (node (lf 18143619768341) (lf 6862999529118679597084) (lf 18143619768341) (lf 18143619768341)) (node (lf 94905178124558541550665754) (lf 9150666041026793046100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844702937114) (lf 7674701303260138422298) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277113)) (node (node (lf 6375596059) (lf 136352327729216) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 7305793433487435923464) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 7969849220534656024624) (lf 131407277777095) (lf 131407277777095)) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 15033172040) (lf 12819095707) (lf 12819095707)) (node (lf 46734412128323) (lf 7969885227341442498568) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805726941383) (lf 7969885249331675054128) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 352267) (lf 14630838362) (lf 352267) (lf 352267)) (node (lf 12550758563) (lf 7527136372163099492404) (lf 12550758563) (lf 12550758563)) (node (lf 14027432139) (lf 7674638245168773726220) (lf 14027432139) (lf 14027432139)) (lf 958547)) (node (node (lf 11879456905) (lf 123153758814219) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 1116994970222919738) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 7969930269934786052116) (lf 1744981) (lf 1744981)) (lf 3195149)) (node (node (lf 1677910025) (lf 7084387479601361141788) (lf 1677910025) (lf 1677910025)) (node (lf 105015911211163) (lf 9150666044325327929434) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698569931) (lf 8191291202118238208026) (lf 14698569931) (lf 14698569931)) (lf 3473723))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 131956025983066) (lf 2617548835) (lf 2617548835)) (node (lf 13893165251) (lf 7674512144379207122956) (lf 13893165251) (lf 13893165251)) (node (lf 16175145191) (lf 8781623061066245931070) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835717) (lf 1106046) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634470564) (lf 918833288486420532) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449731143) (lf 7674755338759085572108) (lf 7449731143) (lf 7449731143)) (lf 2023543)) (node (node (lf 14161240211) (lf 131951596797976) (lf 14161240211) (lf 14161240211)) (node (lf 4094074901) (lf 7822338327135587500096) (lf 4094074901) (lf 4094074901)) (node (lf 14967054487) (lf 7305658333195195957270) (lf 14967054487) (lf 14967054487)) (lf 3326231)) (node (node (lf 972861642219094152) (lf 116559775957036) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 972868786829590566) (lf 1564735) (lf 1564735)) (node (lf 1679517) (lf 972881979022753824) (lf 1679517) (lf 1679517)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 954846689523597323) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 810742495758942252) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874309) (lf 6272586616372495335436) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574767) (lf 8560226109981379395658) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 647199) (lf 100064618414134) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 9150422830154240180278) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 7674521155976508391444) (lf 53331750395977) (lf 53331750395977)) (lf 136905775456473)) (node (node (lf 117108257235077) (lf 1008889885857742872) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 1080969472141819968) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568218308758) (lf 8781505945485701529622) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293473)) (node (node (lf 8043618172539944263818) (lf 136351522422836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309487) (lf 6124994647185017716744) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708908190) (lf 1071975465952673824) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375445))) (node (node (node (lf 1368199) (lf 12080701492) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 864785694911365164) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698520779) (lf 936825693675978764) (lf 14698520779) (lf 14698520779)) (lf 62129856716849)) (node (node (lf 1695919) (lf 1008911876090232839) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 954863185017077814) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008921229322190992) (lf 7305676346494193844244) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3187075)) (node (node (lf 10256632915856606773254) (lf 10469572636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8120623129) (lf 9150539935839179931724) (lf 8120623129) (lf 8120623129)) (node (lf 16711884953) (lf 855768595756744730) (lf 16711884953) (lf 16711884953)) (lf 3178801)) (node (node (lf 10537361557) (lf 123157785346106) (lf 10537361557) (lf 10537361557)) (node (lf 12953567408) (lf 1071931485487104008) (lf 12953567408) (lf 12953567408)) (node (lf 1900740) (lf 8191327237512327004198) (lf 1900740) (lf 1900740)) (lf 3408225)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 14966841503) (lf 1032264) (lf 14966841503) (lf 14966841503)) (node (lf 13758931139) (lf 8560262102494514708488) (lf 13758931139) (lf 13758931139)) (node (lf 1108016365787996358) (lf 8560262124484747264048) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1400971) (lf 15033171979) (lf 1400971) (lf 1400971)) (node (lf 33538393350187) (lf 8855301945472603127860) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724033677) (lf 8781442889593360089100) (lf 114912724033677) (lf 114912724033677)) (lf 974899)) (node (node (lf 1204243) (lf 9150287705672744402968) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 9150539925943575281722) (lf 12282405043) (lf 12282405043)) (node (lf 12544308434414017740820) (lf 8560262109091584475156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162383)) (node (node (lf 1677893641) (lf 9150503880653881835548) (lf 1677893641) (lf 1677893641)) (node (lf 102816283967642) (lf 1117015861346893920) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245001371) (lf 1071947978161569824) (lf 122610245001371) (lf 122610245001371)) (lf 3244351))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 87650737709102135901454371) (lf 131956428636256) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1035941177349128326) (lf 8781316788803793485836) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 8781541999571487998020) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 7527046280383705464964) (lf 94566456066059) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 954862085505450036) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 8191291194421656813580) (lf 14966989007) (lf 14966989007)) (lf 8523800679)) (node (node (lf 46731190542357) (lf 6862999526919656341528) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148162724) (lf 9150503900445091135552) (lf 12148162724) (lf 12148162724)) (node (lf 14967005383) (lf 7010555464011580047382) (lf 14967005383) (lf 14967005383)) (lf 3293467)) (node (node (lf 50031738724379) (lf 136350985551916) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956063) (lf 972891876573773904) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701903) (lf 936856480001851424) (lf 69825498701903) (lf 69825498701903)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 1008889885857349643) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 7527091331768779194412) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 7305604284502109274124) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538181550126) (lf 8560289163674697580624) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187975) (lf 1116992771199516679) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 8265006136212335362102) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 7305604288900155785236) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712007896)) (node (node (lf 117110136283269) (lf 83571340017688) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 1080976068271767624) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 7969876227838769135638) (lf 53332287332377) (lf 53332287332377)) (lf 3162407)) (node (node (lf 18143888236565) (lf 12214403126) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299327646) (lf 7305586267904576503816) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332689952801) (lf 7305766428382346068006) (lf 53332689952801) (lf 53332689952801)) (lf 3490133))) (node (node (node (lf 79791760533807327459983364) (lf 12214255627) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981531652230) (lf 9150620983040286703660) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 7453232280287582666764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13577312605488510992432)) (node (node (lf 2214731789) (lf 105561572507659) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 1035927978309894198) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898653840) (lf 7674638249566820237332) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3318163)) (node (node (lf 10671562903) (lf 131951865233436) (lf 10671562903) (lf 10671562903)) (node (lf 8120705049) (lf 9150593979034708475980) (lf 8120705049) (lf 8120705049)) (node (lf 136904298930329) (lf 936833390257373210) (lf 136904298930329) (lf 136904298930329)) (lf 3326257)) (node (node (lf 1302559) (lf 12885491776) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 7674593206973476683784) (lf 1597507) (lf 1597507)) (node (lf 15570862244) (lf 7969849217236121141290) (lf 15570862244) (lf 15570862244)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 53328528777233) (lf 136353133035596) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295801989) (lf 6051198665889813790732) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720617126) (lf 7969876249829001691198) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 80999653353768227677749252) (lf 16107044871) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651596) (lf 981883680853655604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465227) (lf 8191210129628363997196) (lf 5436465227) (lf 5436465227)) (lf 679987)) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 9150666026733141884986) (lf 12550856883) (lf 12550856883)) (node (lf 119311307415701) (lf 855766396733489174) (lf 119311307415701) (lf 119311307415701)) (lf 3293455)) (node (node (lf 5972893705) (lf 9150666010240467468316) (lf 5972893705) (lf 5972893705)) (node (lf 4094124077) (lf 666609718919331852) (lf 4094124077) (lf 4094124077)) (node (lf 1794261) (lf 891809487940616224) (lf 1794261) (lf 1794261)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 10201653272) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 136354877866086) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 7305586270103599759372) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973564586) (lf 8560226106682844512324) (lf 15973564586) (lf 15973564586))) (node (node (lf 253969) (lf 981883680853491723) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 8855446060660679245876) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 8781623033578455236620) (lf 16040714443) (lf 16040714443)) (lf 2040055)) (node (node (lf 86321931657363) (lf 8264952076524132401176) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 9150539929242110165056) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 7969786155846221561878) (lf 14966907031) (lf 14966907031)) (lf 3440925)) (node (node (lf 85232590957989897410068490) (lf 105565196386356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608856891422) (lf 630578716770140168) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 105785658228184424664121374) (lf 936857579513495584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 10469212171) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 7084387488397454164012) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 8191048000041778364428) (lf 57730333745161) (lf 57730333745161)) (lf 132507192058063)) (node (node (lf 1302667) (lf 864793387331960843) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 1008906378532159542) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 855765297221861396) (lf 123709085573325) (lf 123709085573325)) (lf 1007677)) (node (node (lf 7822230218758660702340) (lf 9150539907251877609496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986125593821334) (lf 1117009263874179144) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769417) (lf 8781541974282720559126) (lf 66526963769417) (lf 66526963769417)) (lf 3309863)) (node (node (lf 33537319477269) (lf 123157516910646) (lf 33537319477269) (lf 33537319477269)) (node (lf 1581121) (lf 7674539163777948139528) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 7305793449980110340134) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440987))) (node (node (node (lf 684626317392527492) (lf 12885426187) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994466657705893576714) (lf 7527091336166825705524) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551710789) (lf 7010528436916257636364) (lf 59928551710789) (lf 59928551710789)) (lf 132507192074417)) (node (node (lf 3288473609) (lf 981896874993221643) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 864793387868880954) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 7674728321559367811092) (lf 1745107) (lf 1745107)) (lf 3383707)) (node (node (lf 12282224791) (lf 7084324429206577840156) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 9150593983432754987092) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 7674638252865355120666) (lf 52232909840411) (lf 52232909840411)) (lf 3522869)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 7305766411889671651336) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 8781541985277836836906) (lf 57731273252903) (lf 57731273252903)) (lf 3260783)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 131955623329876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217785703672605851654) (lf 7010429357724455305228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 7969930293024530235454) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95117487743109) (lf 16644104312) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 7822338320538517733428) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 7674737324360576057356) (lf 5302214727) (lf 5302214727)) (lf 16510501042)) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1008911876090298432) (lf 12550824083) (lf 12550824083)) (node (lf 14564352199) (lf 972859988789952534) (lf 14564352199) (lf 14564352199)) (lf 3211543)) (node (node (lf 119307280490633) (lf 102266124582956) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575901) (lf 936825696159399948) (lf 4362575901) (lf 4362575901)) (node (lf 1843405) (lf 1071953475719790624) (lf 1843405) (lf 1843405)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 819738704125280280) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 16644030584) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 8559964867118130970636) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584194605) (lf 7969930297422576746566) (lf 7584194605) (lf 7584194605))) (node (node (lf 253963) (lf 837769590141796363) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 837769591081353270) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 6493929535256949604372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023607)) (node (node (lf 117110136283283) (lf 819738703521300504) (lf 117110136283283) (lf 117110136283283)) (node (lf 7986405415) (lf 981890280339488832) (lf 7986405415) (lf 7986405415)) (node (lf 999917878626533526) (lf 7305766419586253045782) (lf 999917878626533526) (lf 999917878626533526)) (lf 3178785)) (node (node (lf 120409073901723) (lf 119858847760436) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405487) (lf 666607513789169672) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 972891874627551264) (lf 15101321423) (lf 15101321423)) (lf 3178833))) (node (node (node (lf 319495) (lf 954848888546885643) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 864785691287486508) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175256455500754599946) (lf 855760899175350284) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1080995317645164718)) (node (node (lf 1433735) (lf 102263037575179) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 8855355989767643299894) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 972858889278324756) (lf 123709085556881) (lf 123709085556881)) (lf 14093884496544902529118)) (node (node (lf 84022336846697872777953286) (lf 98966515908636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421721) (lf 1117015860944044104) (lf 3691421721) (lf 3691421721)) (node (lf 16711885013) (lf 8560226081394077073430) (lf 16711885013) (lf 16711885013)) (lf 3244331)) (node (node (lf 10478020867438799962132) (lf 12214845494) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575921) (lf 891787497707929608) (lf 4362575921) (lf 4362575921)) (node (lf 123710025179345) (lf 7969885243834116915238) (lf 123710025179345) (lf 123710025179345)) (lf 3277151))) (node (node (node (lf 83572548509830) (lf 13691314252) (lf 83572548509830) (lf 83572548509830)) (node (lf 11745468587) (lf 7084387492795500675124) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386380) (lf 8781415867995595816972) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 132507124957360)) (node (node (lf 5436219409) (lf 1008926169741606923) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564880016) (lf 9150449853951027707962) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1728707) (lf 8560181044298291658772) (lf 1728707) (lf 1728707)) (lf 3260681)) (node (node (lf 1677910037) (lf 7084360458003596869660) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 1080980467258097748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 7969849208440028119066) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309881)) (node (node (lf 4228112407) (lf 12885934144) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 7674728314962298044424) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 8191210149419573297200) (lf 131407277777063) (lf 131407277777063)) (lf 3375473))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 15435874376) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 8560181037701221892104) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941351) (lf 8781541988576371720240) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 7822284277342989189172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 7969786150348663422988) (lf 114912724082829) (lf 114912724082829)) (lf 958515)) (node (node (lf 14026940553) (lf 1117024658312331376) (lf 14026940553) (lf 14026940553)) (node (lf 3557187619) (lf 102263037689914) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 8191291198819703324692) (lf 48933972254741) (lf 48933972254741)) (lf 3244301)) (node (node (lf 48929945346057) (lf 9150422815860589019164) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155454634) (lf 1117012562812010586) (lf 104466155454634) (lf 104466155454634)) (node (lf 14698569883) (lf 8560226083593100328986) (lf 14698569883) (lf 14698569883)) (lf 3506491))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 136354072559706) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 7969660049559096819724) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712016103) (lf 7674737355146901635140) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552966797) (lf 1032203) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470540) (lf 8265096207105371308084) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449862223) (lf 8191264172823892541452) (lf 7449862223) (lf 7449862223)) (lf 8523817079)) (node (node (lf 7748434236364146507923) (lf 136349643374616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 8043699256020504772672) (lf 3557072917) (lf 3557072917)) (node (lf 16577667271) (lf 7969741119849947774998) (lf 16577667271) (lf 16577667271)) (lf 3195163)) (node (node (lf 118757524684936) (lf 119858310889516) (lf 118757524684936) (lf 118757524684936)) (node (lf 35738356244535) (lf 972868787232243750) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008926177527169180) (lf 999903577189629984) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 981868287690473483) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 8264952087519248678956) (lf 12148056227) (lf 12148056227)) (node (lf 44535120437257) (lf 6493947545257412608012) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503521126143398363182) (lf 8560262138778398425162) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647215) (lf 981884780365135883) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 864791188845625398) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 8781325800401094754324) (lf 62127843418185) (lf 62127843418185)) (lf 16712122600)) (node (node (lf 117110136316053) (lf 1035911484024619032) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642742935) (lf 1116998269160849472) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 7305793441184017317910) (lf 1777753) (lf 1777753)) (lf 3457315)) (node (node (lf 8043618171440365453450) (lf 12080627764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309471) (lf 6493929528659879837704) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 7969849213937586257956) (lf 1843297) (lf 1843297)) (lf 3391829))) (node (node (node (lf 1630343) (lf 12080021515) (lf 1630343) (lf 1630343)) (node (lf 819750800901554310) (lf 9150503889449974857772) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198019) (lf 972854491231813644) (lf 13893198019) (lf 13893198019)) (lf 62129722695729)) (node (node (lf 7600842271574581133446) (lf 1008911876090232843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124835161333678096) (lf 9150566945342316298294) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080978823360118928) (lf 7010555462912068419604) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195139)) (node (node (lf 100615582834835) (lf 112160655638556) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362510361) (lf 954875279644983372) (lf 4362510361) (lf 4362510361)) (node (lf 136904298930389) (lf 882790193923620890) (lf 136904298930389) (lf 136904298930389)) (lf 3211569)) (node (node (lf 10537361549) (lf 131953878499386) (lf 10537361549) (lf 10537361549)) (node (lf 1581246) (lf 7010510420318724866056) (lf 1581246) (lf 1581246)) (node (lf 1900708) (lf 8560262118987189125158) (lf 1900708) (lf 1900708)) (lf 3440993)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 999903581552459926) (lf 119860458373196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14295802051) (lf 5534689831825006821388) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365787996326) (lf 8781623053369664536624) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1663115) (lf 15436144742) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 9150449850652492824628) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 7453340366678639755276) (lf 13758931085) (lf 13758931085)) (lf 1007699)) (node (node (lf 1543675923) (lf 702645113209454616) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 954865384040333370) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486509076) (lf 8560289130689348747284) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3211535)) (node (node (lf 2214797321) (lf 9150539909450900865052) (lf 2214797321) (lf 2214797321)) (node (lf 855786745484361882) (lf 1117019159881777254) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410684874907) (lf 855777391849848864) (lf 120410684874907) (lf 120410684874907)) (lf 3277119))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 5682272791614206427148) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040681643) (lf 7969903274725300846660) (lf 16040681643) (lf 16040681643))) (node (node (lf 7527046286980976582794) (lf 819754097288069172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 8265123228703135580212) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 8560226075896518934540) (lf 16040730831) (lf 16040730831)) (lf 8523800631)) (node (node (lf 46732801155093) (lf 7084360455804573614104) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148162708) (lf 918839885556187200) (lf 12148162708) (lf 12148162708)) (node (lf 14967005335) (lf 7231916392896497319958) (lf 14967005335) (lf 14967005335)) (lf 3326235)) (node (node (lf 50031738740763) (lf 11543756844) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705591) (lf 1044949471014486096) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 972885277557686304) (lf 69825498701855) (lf 69825498701855)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 1080947482513244184) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 7822239236948668891180) (lf 12148056197) (lf 12148056197)) (node (lf 57730333810761) (lf 7453178237092054122508) (lf 57730333810761) (lf 57730333810761)) (lf 16175194343)) (node (node (lf 1302673) (lf 1116992772206690358) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 9150449851752004452406) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 7674539170375017906196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1040507)) (node (node (lf 6641530511650192507012) (lf 8265060162915189489688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855784546461073558) (lf 1117004865827602504) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426865737) (lf 8781532967083465801750) (lf 66526426865737) (lf 66526426865737)) (lf 3211559)) (node (node (lf 18143888236557) (lf 112162400469046) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 7674521149379438624776) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287299617) (lf 7969849215037097885734) (lf 53332287299617) (lf 53332287299617)) (lf 3539285))) (node (node (node (lf 9740205138888510980100) (lf 12482723851) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 9150666019036560490540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 7969741114352389636108) (lf 1679437) (lf 1679437)) (lf 13577312605488510795824)) (node (node (lf 3288473613) (lf 112155286896647) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 9150666024534118629430) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 8781442893991406600212) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 12282175639) (lf 136349911810076) (lf 12282175639) (lf 12282175639)) (node (lf 1405158271735988248) (lf 9150666036628746534988) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1117015867454554264) (lf 972862187813208090) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3375413)) (node (node (lf 2214846491) (lf 112163071557696) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 7969741112153366380552) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 7674728333653995716650) (lf 1892455) (lf 1892455)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 13691240524) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 6124985642184786214924) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 7674737351848366751806) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 16107233392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238057828838834188) (lf 1008905279020531764) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465223) (lf 7674728317161321299980) (lf 5436465223) (lf 5436465223)) (lf 2023635)) (node (node (lf 10403094675) (lf 105563317338136) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1116994970625966138) (lf 12282388643) (lf 12282388643)) (node (lf 14295802005) (lf 882787994900365334) (lf 14295802005) (lf 14295802005)) (lf 3326223)) (node (node (lf 84122774184073) (lf 1116978477951549468) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124061) (lf 792710508083281932) (lf 4094124061) (lf 4094124061)) (node (lf 1794253) (lf 936845484885409824) (lf 1794253) (lf 1794253)) (lf 3408193))) (node (node (node (lf 1089541) (lf 10200743947) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 15436071014) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 7453160222693544607756) (lf 48933703852103) (lf 48933703852103)) (node (lf 1654954) (lf 8781587035567761784900) (lf 1654954) (lf 1654954))) (node (node (lf 385041) (lf 1116991672695062580) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 9150593965840568942644) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 8781650055176219508748) (lf 14966972615) (lf 14966972615)) (lf 16712130743)) (node (node (lf 99516071190675) (lf 9150395792063801491480) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228309031) (lf 954868682575216704) (lf 4228309031) (lf 4228309031)) (node (lf 16577716375) (lf 8560081966206000955414) (lf 16577716375) (lf 16577716375)) (lf 3473693)) (node (node (lf 102815008792731) (lf 12080185396) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251527134608588390430) (lf 8781280757807751200776) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357932668928030) (lf 972886377069330464) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 819740897712504843) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 837764093523214380) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99135754527527676485861384) (lf 8781343810401557757964) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132507192058031)) (node (node (lf 1433739) (lf 918836583665713163) (lf 1433739) (lf 1433739)) (node (lf 8781505959783715651750) (lf 1116992771199664182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595533) (lf 882786895388737556) (lf 132505178595533) (lf 132505178595533)) (lf 892989)) (node (node (lf 7822230220957683957892) (lf 8855446045267516456984) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220062870) (lf 116556688949320) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287234073) (lf 7674755344256643710998) (lf 53332287234073) (lf 53332287234073)) (lf 3326247)) (node (node (lf 33537319477261) (lf 126456051843126) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362592305) (lf 747672307484590088) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401054597152) (lf 7674728331454972461094) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473755))) (node (node (node (lf 684626317392527492) (lf 12886040640) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994520702001000833034) (lf 8264961099116549947444) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 42336231399437) (lf 7305676342096147333132) (lf 42336231399437) (lf 42336231399437)) (lf 132507191877809)) (node (node (lf 5435957257) (lf 1008918473160097803) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564880044) (lf 7822284280641524072506) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916739) (lf 8781532965983954173972) (lf 14295916739) (lf 14295916739)) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 9150359765465805717532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 1008922873220038740) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002698) (lf 8191147086930162090010) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178809)) (node (node (lf 2080595991) (lf 126456722931776) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 7674701293364533772296) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 8781587021274110623786) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 136353669906516) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736542807803314182) (lf 7231790286609372577804) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642313) (lf 8191291221909447508030) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293082253) (lf 16643981323) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 8043699249423435006004) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 7969885229540465754124) (lf 6375989323) (lf 6375989323)) (lf 991349)) (node (node (lf 12013723795) (lf 119856968712216) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 1080969471201968192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564352151) (lf 1044917583901622294) (lf 14564352151) (lf 14564352151)) (lf 3227927)) (node (node (lf 84122707067016) (lf 105564659515436) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094074925) (lf 972854493178429452) (lf 4094074925) (lf 4094074925)) (node (lf 1843357) (lf 882809985133166624) (lf 1843357) (lf 1843357)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 864774700399067160) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 6715425585324827770924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964745) (lf 8781325796003048243212) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 8560226107782356140102) (lf 7315497005) (lf 7315497005))) (node (node (lf 385035) (lf 864791188308672519) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 7822257256844736544822) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 7010438369321756573716) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 86321931657349) (lf 7084387477402337886232) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638307581975) (lf 9150593972437638709312) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621060246) (lf 7674701301061115166742) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3211553)) (node (node (lf 120409073868947) (lf 123157382692916) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 7010429355525432049672) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 1044949469739221024) (lf 15101321375) (lf 15101321375)) (lf 3244369))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 8265006130714777223212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 882782497342226444) (lf 113813212455107) (lf 113813212455107)) (lf 1974385)) (node (node (lf 1695879) (lf 918839882200645643) (lf 1695879) (lf 1695879)) (node (lf 62125695672337) (lf 9150503894947532996662) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579089) (lf 999880487445200916) (lf 132505178579089) (lf 132505178579089)) (lf 14093884496544902529086)) (node (node (lf 10256524826167014998022) (lf 100066027552796) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8120623157) (lf 123153758814280) (lf 8120623157) (lf 8120623157)) (node (lf 14564368537) (lf 8781587010278994346006) (lf 14564368537) (lf 14564368537)) (lf 3309867)) (node (node (lf 10478020867438799962124) (lf 105565599039546) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362477601) (lf 936823494652723208) (lf 4362477601) (lf 4362477601)) (node (lf 15101272273) (lf 7969903258232626429990) (lf 15101272273) (lf 15101272273)) (lf 3318163))) (node (node (node (lf 1138699) (lf 13690830859) (lf 1138699) (lf 1138699)) (node (lf 102815948431523) (lf 837768491569725492) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124496039062568972) (lf 7010555458514021908492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 132507124760752)) (node (node (lf 9731940489) (lf 1080983764853276683) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564863632) (lf 864793391492759610) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728659) (lf 8781541973183208931348) (lf 1728659) (lf 1728659)) (lf 3293449)) (node (node (lf 18143619768329) (lf 810733699665920028) (lf 18143619768329) (lf 18143619768329)) (node (lf 94905178115550791936065562) (lf 1117009264277127252) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 7674728324857902694426) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3359035)) (node (node (lf 6375596055) (lf 13690830920) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 7969876220142187741192) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 7674728336952530599984) (lf 135805324288199) (lf 135805324288199)) (lf 3408241))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 16107044936) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128261) (lf 7969930263337716285448) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407143297191) (lf 8560226095687728234544) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 14630871130) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 8043645206227906461748) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 8191147079233580695564) (lf 13758980293) (lf 13758980293)) (lf 1007735)) (node (node (lf 14027202705) (lf 131949851967499) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 8855355991966666555450) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623812) (lf 8560226080294565445652) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3293453)) (node (node (lf 5972893719) (lf 9150449837458353291292) (lf 5972893719) (lf 5972893719)) (node (lf 104466155454618) (lf 9150621011627589025888) (lf 104466155454618) (lf 104466155454618)) (node (lf 14698504347) (lf 8781650062872800903194) (lf 14698504347) (lf 14698504347)) (lf 3522875))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 14630764634) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 8191020978444014092300) (lf 15503777987) (lf 15503777987)) (node (lf 136905372803303) (lf 7969885260326791331908) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 6346382602072256233604) (lf 864785690750451723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119165653132) (lf 8855392017465150701620) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448523) (lf 8781559983183671934988) (lf 14027448523) (lf 14027448523)) (lf 8121147495)) (node (node (lf 1220629) (lf 10201579544) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 8265060184905422045248) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564253847) (lf 8560036930209727168534) (lf 14564253847) (lf 14564253847)) (lf 3244315)) (node (node (lf 118757524668552) (lf 123156845821996) (lf 118757524668552) (lf 118757524668552)) (node (lf 69823350956091) (lf 936845487368699952) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 1044939574134423584) (lf 1826911) (lf 1826911)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 1008889885857349639) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 8855247897879028072492) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 7010456379322219577356) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503584177088541343790) (lf 8560262142076933308496) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 81605370723245044590002182) (lf 1008906378532012043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 7822284278442500816950) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 7010456383720266088468) (lf 62128917192781) (lf 62128917192781)) (lf 16712122584)) (node (node (lf 99516339626117) (lf 1080947480969412632) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 954875276826345544) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 7453367393773962166294) (lf 53332287332425) (lf 53332287332425)) (lf 3195173)) (node (node (lf 8043618172539877081226) (lf 102266795671606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7084410014100092207262) (lf 7010438362724686807048) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018385) (lf 7969930278730879074340) (lf 53332690018385) (lf 53332690018385)) (lf 3424597))) (node (node (node (lf 1122313) (lf 12080734260) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 9150566939844758159404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 1044912086343483404) (lf 14698537163) (lf 14698537163)) (lf 62129454063665)) (node (node (lf 1187857) (lf 1080969471201902603) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 9150593966940080570422) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855446076609906966672) (lf 7231916391796985692180) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3252619)) (node (node (lf 10268893331) (lf 119857237147676) (lf 10268893331) (lf 10268893331)) (node (lf 8120705077) (lf 8486484170782192386124) (lf 8120705077) (lf 8120705077)) (node (lf 123709622493337) (lf 891797393312579610) (lf 123709622493337) (lf 123709622493337)) (lf 3244337)) (node (node (lf 10537312397) (lf 136351925076026) (lf 10537312397) (lf 10537312397)) (node (lf 12953567408) (lf 7231871349203642138632) (lf 12953567408) (lf 12953567408)) (node (lf 15570862244) (lf 8781623047872106397734) (lf 15570862244) (lf 15570862244)) (lf 3473761)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 123158993305676) (lf 35736342732825) (lf 35736342732825)) (node (lf 14295867589) (lf 5682263784414951669772) (lf 14295867589) (lf 14295867589)) (node (lf 1071984270166769830) (lf 7305793463174249873470) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1155085) (lf 15435874315) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 918833285130944564) (lf 59926672416811) (lf 59926672416811)) (node (lf 936861435992506508) (lf 7674701295563557027852) (lf 936861435992506508) (lf 936861435992506508)) (lf 1007667)) (node (node (lf 1812111379) (lf 94568200896536) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 981886981804605498) (lf 12148170915) (lf 12148170915)) (node (lf 14564368581) (lf 8781695095570539806740) (lf 14564368581) (lf 14564368581)) (lf 3244303)) (node (node (lf 48930482233353) (lf 9150593952646429409308) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362575931) (lf 1117024657439916144) (lf 4362575931) (lf 4362575931)) (node (lf 999919527894007962) (lf 855780690384781344) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309887))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 15033417824) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 6493929530858903093260) (lf 48933166964805) (lf 48933166964805)) (node (lf 1949898) (lf 7969930296323065118788) (lf 1949898) (lf 1949898))) (node (node (lf 7527046286980775231620) (lf 864790093561856052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 8855419039062914973748) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 8781587004781436207116) (lf 13893198023) (lf 13893198023)) (lf 7986798647)) (node (node (lf 46732801187861) (lf 810731500642664472) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517749035156) (lf 8265096213702441074752) (lf 99517749035156) (lf 99517749035156)) (node (lf 14161600663) (lf 7305703369191469744150) (lf 14161600663) (lf 14161600663)) (lf 3375389)) (node (node (lf 85231410240267290920763402) (lf 100067638165556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705567) (lf 5460866824533992112136) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 999906875724562464) (lf 69825364451407) (lf 69825364451407)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 83571944439832) (lf 13221601413) (lf 13221601413)) (node (lf 810742502000967812) (lf 8043600165833586163756) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852041) (lf 7674539165976971395084) (lf 48933703852041) (lf 48933703852041)) (lf 16175194319)) (node (node (lf 1433745) (lf 100064618856502) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 864791192469504054) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 7969687075554907602964) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1007707)) (node (node (lf 7822122132367603810436) (lf 8855355973274968883224) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974220161190) (lf 1008922871206674504) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48933972287513) (lf 7674737329858134196246) (lf 48933972287513) (lf 48933972287513)) (lf 3227943)) (node (node (lf 15944730714125) (lf 116560447045686) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 7969669054559328321544) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315920) (lf 8560145025396877279270) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067))) (node (node (node (lf 9740205143286557491204) (lf 12885426183) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1116987274044571692) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 8191102043237306908684) (lf 44535388921925) (lf 44535388921925)) (lf 13577312604388730732592)) (node (node (lf 5435957261) (lf 123151745351691) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 1080963974583681078) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 7674701299961603538964) (lf 6107603027) (lf 6107603027)) (lf 3482023)) (node (node (lf 100615985488019) (lf 6641602571436743295004) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405189058061565976) (lf 1117004866230616140) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 1794139) (lf 7674611231267590848538) (lf 1794139) (lf 1794139)) (lf 3424565)) (node (node (lf 2214846487) (lf 116561118134336) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 7674611221371986198536) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 7674737340853250474026) (lf 61029942616135) (lf 61029942616135)) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 119860995244116) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 6272559594774731063308) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 7969885257028256448574) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 16107044875) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 1080962874132201524) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6376005711) (lf 7969876222341210996748) (lf 6376005711) (lf 6376005711)) (lf 2023603)) (node (node (lf 12013707411) (lf 10201137176) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 918839882200711232) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 891795194289324054) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227925)) (node (node (lf 119307280507029) (lf 98967589650476) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575925) (lf 909804098395127820) (lf 4362575925) (lf 4362575925)) (node (lf 1794205) (lf 972874282441244704) (lf 1794205) (lf 1794205)) (lf 3522881))) (node (node (node (lf 872488965) (lf 10201686040) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 136355548954736) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 7674521151578461880332) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973564586) (lf 8191327254005001420868) (lf 15973564586) (lf 15973564586))) (node (node (lf 647185) (lf 1116991672963498036) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 9150620987438333214772) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 8781695091172493295628) (lf 16040714439) (lf 16040714439)) (lf 2023655)) (node (node (lf 117108257235091) (lf 7084369463003828371480) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309015) (lf 8855419045659984740416) (lf 4228309015) (lf 4228309015)) (node (lf 16577519767) (lf 8781442895090918227990) (lf 16577519767) (lf 16577519767)) (lf 3490077)) (node (node (lf 102814874558611) (lf 112162266251316) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251522628260181950494) (lf 5534689829625983565832) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357382577569822) (lf 1071965570347876384) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3457357))) (node (node (node (lf 73735) (lf 837755296490422283) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 9150422824656682041388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 765688905285763084) (lf 1663051) (lf 1663051)) (lf 16040911055)) (node (node (lf 1695883) (lf 981886979388424203) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 100064014434358) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 891794094777696276) (lf 132506252353743) (lf 132506252353743)) (lf 1711434936395595836)) (node (node (lf 7822230220957885309060) (lf 9150593950447406153752) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 1080983764853276744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 8781559988681230073878) (lf 66526426767385) (lf 66526426767385)) (lf 3162411)) (node (node (lf 33537050976269) (lf 131953610063926) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592289) (lf 855758700152094728) (lf 4362592289) (lf 4362592289)) (node (lf 15101321433) (lf 7969876236634862157862) (lf 15101321433) (lf 15101321433)) (lf 3490139))) (node (node (node (lf 79174032212100) (lf 1105992) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994520702000933650442) (lf 8855256909476329340980) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388872717) (lf 7453250294686092181516) (lf 44535388872717) (lf 44535388872717)) (lf 132506789224625)) (node (node (lf 3288604689) (lf 112158642372619) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 8043645209526441345082) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 7674737328758622568468) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 1253401) (lf 6715425576528734748700) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 9150621005030519259220) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002650) (lf 7453340374375221149722) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211577)) (node (node (lf 4228112411) (lf 131954281152576) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 7969849198544423469064) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 7674701315354766327856) (lf 135805726957799) (lf 135805726957799)) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972785569808) (lf 14228111444) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12027736546106405347334) (lf 7305577262904345001996) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1621357445551800392) (lf 8191327250706466537534) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 112711552868493) (lf 16644137080) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 8855355988668131672116) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 8191246158425383026700) (lf 7449731147) (lf 7449731147)) (lf 958549)) (node (node (lf 14161207443) (lf 123155503644696) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1116998268757803072) (lf 1482805) (lf 1482805)) (node (lf 14967054535) (lf 1071939182068498454) (lf 14967054535) (lf 14967054535)) (lf 3277079)) (node (node (lf 972861642219094152) (lf 11543314476) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 972854493581082636) (lf 4094074909) (lf 4094074909)) (node (lf 1745101) (lf 891817184522125344) (lf 1745101) (lf 1745101)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 83571943997464) (lf 1409392645) (lf 1409392645)) (node (lf 1315075282931302404) (lf 6862999537914772619308) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729259986953) (lf 693631310576697356) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 8560262136579375169606) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 864791193073483830) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 8043618185729653817398) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412361) (lf 7231799298206673846292) (lf 53331750412361) (lf 53331750412361)) (lf 8121032793)) (node (node (lf 99516339658901) (lf 918817891968155672) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841255) (lf 9150620994035402981440) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004269683425430) (lf 7969849206241004863510) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3244321)) (node (node (lf 6862900449933387776138) (lf 126455917625396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372719) (lf 7674512142180183867400) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070927) (lf 1071971067906097184) (lf 14967070927) (lf 14967070927)) (lf 3293521))) (node (node (node (lf 1122439) (lf 85770362912779) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 8855301941074556616748) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893214411) (lf 891789696731185164) (lf 13893214411) (lf 13893214411)) (lf 62129856913489)) (node (node (lf 1433759) (lf 954868679756480523) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 918834387998048310) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353681) (lf 1071938082556870676) (lf 132506252353681) (lf 132506252353681)) (lf 14093884496544902398014)) (node (node (lf 10256632912558071889926) (lf 102265050841116) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362526745) (lf 1117024657037197384) (lf 4362526745) (lf 4362526745)) (node (lf 16711950553) (lf 8781623039076013375510) (lf 16711950553) (lf 16711950553)) (lf 3457325)) (node (node (lf 10478020865789331144716) (lf 12482838586) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806208975238779502624) (lf 972852292208558088) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123709958062288) (lf 8560226090190170095654) (lf 123709958062288) (lf 123709958062288)) (lf 3342687))) (node (node (node (lf 106507) (lf 14228185172) (lf 106507) (lf 106507)) (node (lf 11611234467) (lf 9150422829054728552500) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531337228) (lf 7231916387398939181068) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1085498367650955440)) (node (node (lf 11879456909) (lf 119855223881739) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 918836583665827898) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 7674755343157132083220) (lf 14698569923) (lf 14698569923)) (lf 3326217)) (node (node (lf 2214797335) (lf 9150395794262824747036) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276715) (lf 9150593986731289870426) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070923) (lf 7674737332057157451802) (lf 14967070923) (lf 14967070923)) (lf 3391803)) (node (node (lf 6375858207) (lf 14227767368) (lf 6375858207) (lf 6375858207)) (node (lf 945866985711370435) (lf 8560172030501967134728) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 135805324288167) (lf 7969876242132420296752) (lf 135805324288167) (lf 135805324288167)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p32838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c8e02b8fc08f43031c791815c8e1f031c385870f1026201437a87a100d6001c20c4fc3818e1c2c3878813100a1bd43d084191f83001c0364fbf868a0f422acc55908293d5603182c301c901c60388f5504393eee0fb80811f753ef619e87529f7704447dcc33d1ea11e6e06882fa8813204c3cd84089f6f0b9474d8ef49f67124c02b83f11f653ed602b8fb38872106a7d8c0c70e1e1be403647158e2a031a7d7c6d9076d3eb602b817d02b93eae1fa85e29cf7172c73d46e780ae1b9a7b9c17d1ee53ea638580c69f4f1d8c7d2c3dd05c93e8e77b82569f43060c3a94f9f874e271a7cec67705f53e4e02b8f929f370dd41d84f998df21d9a7cbc0f11f2b015c0384f93807601a27c8c17d01e20abc3a94f8f80ae00f4225806a9f1b0f641724f8b87ae0ed2780c5cb09a11d4e02b8f2f0fba1d4c12a800f000a3c02797c0570dfa1c847974f219e42096a3c6c7f50f193e2633b82f69e07031c781821c9f0f0a1c17947a79e4a1c9a3aec7dd0eb906be0fb8081035d1cae3c887a6835f0ec40d7878f0fba1caa78ccf19018d3e16117824e8e1b1c340634e7b818e134473d870a9f070b1c33c4f8181fe0bca7bfcf5504313df6116824e9ef703341794f798222056a138c37504e13ba60318ee89eef020c1384f7590521dfe40d877e9ee7015c07881ef0432056c7b8cf250e7d3d1631286c49d03017c0228e80853f021c07f829f1e891bae37587c09edf0b0c1324f6d8dae202440d88189ed70e8c1f24073819a036403946f18de21f2a774c2c31dd13da641487d190361f42406cf250eb5202e406880a8e271c4c06347c590361f123bec13f06591bce379877c9ecf081c1a94f6584060f42413c309075a0de240bc8170dad209641388251da93d8e25680e49ec312e42e14f5f808a01e23a5c0fd0e953c2e1398759818e3c2c3ac475790261d5a7aec04700f13d6e2ed853e9eb3089c2fa825c9eaf20143a74f558e7e1be640286f89ea705f410c4f5180b2031c79181629e9f03ec0634f4d904e1df27a5c0e107a13cae3ac8f2b05c11c0e40a87029e933bc417046df9cca1b7a7a3c69d1daa399636b8e651049207640e86d69e8b01340534f43902a1d62790cf210e9d3cde02d8f369e331c2c40987008e97021c02180a68ddb1e9c375c0c70dda1c52371c74b0ea61b8c37586f50f4a3c627a0c70f018d1b9e063870b0e1e1b8c37386f50f423c6678c806c9e7f0fb479ec0c708361c3c79dc8050f413ce63a987dd0f493cde11382569e6b0fc42104f3383063bba798c0471ce51c7602c80f30306031c385870f0dc61b9c37a871d1e5f01a4001815a9e5b011c73f4f1d9e3a031a795c8150ec901ce02280729e53023425380e49e4f3c8c0634f1f9e3e031a792c8050e393c8e38e8f21900a1c3a78fc7111d26056a78ec7131e370b8c3b4c6eb0ed13c66003841a8eeb1dd438cc8130e313c5e02c803b01e205f4777c069018e3bbc37a47298fea1ca277ecefd0e953c560fa815a9e270f7416f4f1190261d2a787c05f00e51c9640a87249e1b204c3ce4f0b902a1c32784c6e30e76086a783c2191e0b031c781ceef0e75070e04481c28e3f1c7c3fa87509e03056c0348eff8e323bf640986f49df71bac3a94ef9859e0d4a77bc753018e1bac38941c78112071a77ac22704a9071e08d81c69de70b7c778c0c70ec63bbe409870a9ddb033406783d09dd7018c1678ee9845a09923ffc063059e08b413346ef8dde1ffa773c6a50dba397672e86c09dcb007c018824e9dc7012473943cb8112071a1e4c3cb01be0f223f2c553099218743f24ee18ab61b1a76fc2350d351bc637888109dbb08442e84edb82da0d4a76cc6a70c361b0276bc1ab03b53b563528ebe9da704fc768c30b06593b3e35a86c68f273a3401946f38de61e4a766c6b31d97158c3634ec98d5a1b7a763c13f1d8b0c341964ec38b9e3b063e2881b0fc53afe36686de9d7b0c3475dc14506591cce39987c7901a1f1a3e7c7cf104e1cba75cc1210d35189e3138eb78d621b1275ac7d70fd61e12759c8270f9d3ac63e78827100d1dbe406876e9d5f0bc417480e49d5b0b2c1424eab8d9a1b6c3348ea9904a209c3fd47e58d8213ae2e7880b101a1f92270c4e101a213aa753c01b005e1052752c231045e0e2a751c5330a560492750c05f020601ca03cc05f00f115061fc85409d3f044c0a64e9d9d3a301c21b8c029d3b3a64604843b18013a6e3a588130ec51e2640987889d33113421a8c049d2f019435b842a9d2b1e8c749c7f50e3d17f621585fd0d353a46186832a9d1f035c06e80329d1b08c434d4e8b89720392744c6b10d913a1e01783f702aa0ca434d45d38b52174a742c113029d3a0e02f8e81820601da73fc05f00ed39f63ce8e7b90261eea73cc2c70cb5150604684af08d514ee2a086950a7539be04683f51cdd39de2548e7580ca0fcc2154e7380be041403b4e7180be12a4215407580be041403a4e6f8902129c2354e6d89f613f434c832b1cd7093412280329cd315d4733c6d70f9e399641388169cc708cc1424e618dae1d7c400881e9cbf181c7294e5d900e396e413882489ef048c0e044f589ea13dc0194e598492270272bc63b05b619ba72ac6d106120e941c783769ca708cc164826c9ca318e423c4e4f86c2275a148c2db0c760a42360c69d0d81393626284c916d5) (ReplayFast.packedGroup 6 0x1c0e381879ea0fb0fc421f907b883641e67e9806c98fb0acc15f8c7c9d2b01644138e9502c541de01f805901d641cc40f90758e321c02839c1d1012541c615883d9076141be01e80f3089601b2836c2b107b21c4c3c783b0a0d703b423a8041012d41a601e84330836419e7e9806aa0cb080408d81bea0c7197c2f78644a0c30cdc0ad421b81261cf410d505f82420c340df505d8206416e0248e7ea0b307ec19e815aa0af05d429181a6a0ab03bc0208477012d3cae14482251e55414e081807a8e2f1c5c7e6505182ee01ea301c6030d35413e2d180aaa09b0fec34d504b8e5610623acc083056e0dd43ac4efd9dfa095a824cfdb0829411e254842aa08b039c73f480d901a09da821c2c505e541062778574a07f088c7c98efd04a940f625b842aa0770c2c1954f9d820e3e7281cc061040e039281bcf11205140d637f87c109a140ce1048174a0630ce40ad502f86723f32816c0191cfd3ff615a82270106016c7a087131eae1d747fe502b858e19cc17b5029866a3f32813c0e9006e01a2812c0e309c5408e37b8747047d40861de80e4a03f0b141058fd89d17082c745501d829e055c08b832aa037193c07250198f221d5280bc05508293f7e10380611fbd40562f6842a8e7b1c0c39e501384ae004c20d50118972400279cc34906821a6a745c2d31d151c5e79c841e8263024c09887170e09403e38f825aa01b0ce478a500b86060dda804c477012900560ae8e930029401e25484e2a00b0fcc20a5003889e3e52800c2d30cb53ffe3ee86469ffb095413b833306e60f1a7fdc0cd07a13fe637c806c9fef12dc73a4ff587da106a7f9c2071fe3044c0ba4fef896e0392795c2ad1e5609ca7f6c3391fd73f3438f8f149fd31c6478a4fe786e60f4c1e34fe58df23e527f1c101091602aa7edc3f70d353f460348eff1e293f1673286da9f7706347bf4fb790323ed63f485ce9f5b1ee440c4fa9808e3c3a7d1cf571f993e460be8f149f1b0a1c7d043558d760d3a1a6c34d0d2e0d527accf39083501c602b80709e3301fc78c4f4f80b63e8a790c05b1e411b7e36686de8bfb01942fe4e8780a63a1a7a3c0451e1d1bb624d86ec9e6b0abc7db46e380ba1b8a78bc1ef1e2d3c0602d8f4e84e3020c1384ee7892e3c02764c2b11f193a760428fd08b6f12942db4e9985763eea728c05d1eb1209e24e8f3490471b347a348218c2a3a7240fc1ef1f8901de0328076903701947ed481583de3eb2409c1ef1f21201624a8fb490031b4441347f98d9a3b9a3fbc6cd1d911fd62278e9880db015c036406980ae01a2037c05700dd01ae02b806a8afb1b3c2be45798d9e15e22bac6cf0ae9095602d8254812f01fc04b4273810609ca0d8c081036106ce04081b2883b017420e441b80ba106a049c07f0125116604284588833017420c442180ba108220fc05d083d096602d825884bb016c12e425780b6095a12dc05b04b5058e02c816282bb01640ae415f80b2057a0b0c05902c1056e02c815a812b01fc04a409980fe02623f7c4c71ca10c9e35083268a1b1a7c286450b8d3e142a284c69f0a1109de041827688b7021422d46db8d9a1b6a1bbc6d106ed15ee367857a8aef1b3c2bb437d8da20df21bdc6d106f50de636883788a0f1a7c28346dd8d9a1b72370c6cd0dc109d6041827485230e64148474590361d123dac81b0f691cc640d87308e2f201438b47eb90263ea23d5c8130fdd1e6640987aa8f2f1e643cb47878f321e1a3b9c7990ee51d863cc87608e731e6439c47e98fd61fa23ebc7eb0fad1f2e3f587ca8f731fac3dc47378fd61cda115c80104551ede40087b68f5320043d447918f221fe23efc7910fbd1f063c887c08fbb1f743fb47ed8fba1fb23bdc7dd0ef51d263ee87488fb71fd43ed47798fea1de23a0c7f50e811b9640a86e48e8f20543a346d790461b5a40cc8210dad1d1640c86d68dd3207c36b422b8e8a08aa00ac6e900291b9637280149eff03c402b8f7e9fc30dd40fb82b707613f3602d8fcc9e2b044402c8f149edf018c7b74ee18d663b82756c08b1d5911ae046846a815f021c05740ab810e02aa72fc0631cbd0996031826484db018c136426980c609a2133c06304cd09ae031826a850b022c1424e638116398a215c065085505d6030817480f7017c03d40a9810e02a2053c087014d02b604380ac89ef022427b41c1811207020dfc089037d071604481c49ca7018c7294fdf85a63d8a7bfcf7f00d101c62e6844f00e11d7e400875e9f430ac407b83d905bd3de60fb805b067a3de27cdc021005e10aa3c7c7dd0f1d3bd60798fa08e9f0aec02d81f71f361d3c77a4fdd86721d4a7a7c2bb03ee0dd477a83b70e9f1d3c402878a8f631e443d84ea1808e3a82784c33913911c2e07b80851e9e1734784870a9f8b04340bc815a9d07011c7414325864a270a3acc75904ed03f602d8fc4808703f402147118c323aaa021c0431cfd031e38880c69e9f124c7a74fdb820e12a40724fd9820e3f5e25580e48047008c00e80769e333c6404b479d8cc61332204c4090f393f560418f509fa73c3437a46ed80ae02143768fb29f6f015c7db4f719ee208727e8c3f108b53f3e21c86e69e433c840634fcd856a3bd27e5c1071f8d3f263cf87ad902a1eb27e3c08b058203927e2c33504b93f0602b80c70e16204c37a806d000a3e8a2dbc6d90b6d)) (q (ReplayFast.packedGroup 6 0x10b45ed51f9885a2f328efc43723bd159e010801702aa159c0a646eb867a204a267c6eb099d47de32083a9224d47d634c86970a8547ce07982af0fd61e8437a800300d147c621d844717f147be8f78e2708a638a28f7c449089638fa8f6c433087e10f471c51eb887a10e421f8e46a3d3089c7a74f37856a3cda8f3cc05085e2ffa8f2d1e5089e114471f51e59c76114c71e51e390121f1428651e18f463cec7498f41001205728efc43117f5477615d8fbca3b730448ecc1ef1819359e8ec8d67039e317a8ecc1d10396312a8ebc71902b5475631186b7238d44c635286da97a3118c3174bbb867a0aec1e34bb983ea44c25d9cbb317762ebc0e68bb8976747545d981cf17a147560e881cb17614726760850ca0f7004c002907aa0d3049c0ce484f80c2017c42747e1a38a1f848348888a38b1acc36250698c5221dc26488949f6b1ad48e54cb987da41a23f0c7e121b9061e0c38bc0909f21244278189176f05fc5db484f80c2212402f884d978205ec5dd4849831a062c0c18cb89077097438f81628fc31f8435986c501ba032c7da91c88fc3471441d85450ac6212442786ab0b9e1f8472d86db0c8218a442651c5a38a20ea7dac62909d120ee2b1883a907b3ed475f483b8a8a212442791d3107620f41f283a323a920f641d8849109e151441e83a923ab1fdc7dacfb51059474e35a86c4a3a30a6417951cf849217a28e6c86910660d6c43151cb80c601841858352a393018402f91c9179a05fc5ee51c9831a060c68c51c780ca018c30851c58c4a22328e1c01d04c9470637d87a308721064003806aa37f18b4305507183e241c28dec2af1e9d3f760c18fdca3771b8c12b51b986260e1a8dbc3ed085e10628dac22323670af412b51b182a616840a651af9ff21ef28d6c04900f146ae747842aa353180489c4fbf859e3efa8d3c489234b0fd42354f0783e20f5c78351a38e7608622c4c5890795468676f8264a33f0f54172504fa09e029a8cec57303653ebe0ff82bf1f5d466e0fa811102c546660fd810d02f641828cbc4fb0d35465608b801d061e05328c9c2b504b946460fd8162a31f0d944e1518d8f0a1f5c2bb518b80c2017c0cf518980c6099c01480e48f9f1f3c0ee51878d4e1b028c2c4f323071aec34d51818d4a1b028bfc3a122fd43962f285e300aa43928bfc63d012245f637487b708fd45ee35d8538a2f30c4409d832ea2ef16a42ba4fad9f5a1fba8bac0a5054945ce02780aea2e3021c045916f84920a9a2b4c5690d8d3bf677e806c9ba30ce46e8516d898a19a28b5d16b186e11bc618516b88e211d46a45169898e3eda8b3c2f707d145962af90dca2c7396c36e51618c7e1b728afc64d0cf5457627785088f9b1dcc3e6515b8dd21bbc334507d893641f28acce650db9358e37486ef0cd9331e6b18cc6a293034c06a83d107c9358e8a48cd3039e316a663ccc71ac5455e74183e8a2ab16a42bb51539af6368c0e68c90a2a302340458634a29f0b5c336514d81ae032427450aba15620728a5d0df0a0d331e66381d1188d45260e581cd1835451e0e78c64a28b0b241198266a2873e3c8a0ceff02b544fe1619138a27b013c0554237846e1a6a89dc083055a1c4a89cc22d04cd3f2624d83f108423f2422d513787ee13cc20a5135893e0fc42fa8420a26717d420f513182221e82897c085093a1faa896c2bb03fe3d0211ec223047944ae0a08330830b06140b04e378b8e16d26d6cdad0b8e17346d74dad9c6e172c6d6512984060e0c0df51278d561b72892c2c10532448e1178284904b2094403511980c24462890d10d01ca02241c5511f88e211bc60e511d8dde203a833d0670831446e612818518194466032853aa22f125421c9079083d445621c841ea22701440a951118c0e09b2887c7e91031443604582cb01c9442e0868111181d442609083ca8f4301643d0510780aa00ca882c6b90d35027e175809f0549440e1568225051209ca880c4a30bde106a87fc0e301a243f60118266a1db198c1724f27895e43b21e3c1ef1e4e058217ec20307060b2c1e342f585fa033c17a50fb87720c4c1c250f9858a0f4287bc3371a4943d62e890f38fd220b284fc6970659055e35a909e82a3055c00d8150a1e3092419550ef85960f3a86ac38f21a943b61fc842aa1d7121427050e98dd21bbc33750e7809e1224872c3f50829438e31485e4a1c318a436550df8f96206286ec6b30d8d436e2d485d0a1b30c341c550d78f8a141a86ac3a706f5434e186832ea1a3092419850cf8c7e1b6a866c7b50fc5432e0b690c98d76150a863c30b2175431635d8350a18713cc28b50c19cc20a5285fc5e50bc601541fb8414a17b103c2f450bb8d7605b41a850b985020e2a85bc7c70f0142d639b8818a1671f8c2e750b18d7605b42ae853ca15f16a42bc50ad89de1f4e3e990ab8f8e1422854c2cb0799429e1248e9088f7131c31c847a85270b6c14950a58ebe1e0a851c12f03bd428617683e8a13f18a4362509d85da0f9a84dcf4d0e5d42661408630a12f1f5c2bd4f6d9eda1b0284ac2810709424e1409091861a0e12847c30306f94236042807f098e11ea845c08100fe0e6c10a81dca11312ac26f80e4a10f13bc2bd4f6585960e0c7b2508580b61e9479d8efb1e82002c12b5083810a127c3f550818036093a049c2190e7a024a83fc04f0151) (ReplayFast.packedGroup 6 0x3fc1f4531f80aa093a859c5a9216645da98ec4ef0aed4c6e0b68356a63300740188414a62f1a248a5515589de455298ac40b0bd12dd65ba8948a62726bc1b089b296eb152c2a78b5a96ab2dd42a98b54a6230c641c2530f95ce151c56a530d86ba273a963c35d13a52c6658c8b2e96ff2dfc2778b72a45748ac54c8ab50a8e2aa2915d30d24564b1a986ca950a9a2a9258cc55316314c2e983930993b20d644fc530786ce0d744e4495786ce24524a4c9571292151c4a9530580be01840d253038c3a248a980d2f507092bae35286a90d4e2baa97fc4c709922a3a55bc61d0c322ada97ec9b30732265a97dc9c10c3a26d297cc3870712022c97a52f78112022c1c44e1f9b46386c2e58e1ea5eb0c6418d8032a5e724541ad89c89caf132472b4a5d872e2972978c3190d352d5e26384c316ad4bbe26185530b9d4bb63128e88a5d7189436452e98772493a926d24d0cd14b9e746824ea5cb154c30e8daaa5a31b3c96852e38c2a179a970c3b907c9029e02580a6a5bf16a436f52dd8422076a52ec39d14b94b6e1ce8974a5b3012c07f80a6948b29141cc8a88a5af0c4c8c24f6d8d3a3db295ac6230bc549e635b869a9dab49e476a497b86261ad434d44eb89d646024b7d2b512de0e644bd52d5872e0e7c1ce8972a5a704b428446db8d561b6a968c4ef22954b3e359869aa59b151494352cb803a3dba964c6b5069d4b1e2a98a909f073e0c34052c58d720d4a961c5630d661b22960c6292389452e34f914aa57f1aec0b6853ca57b3abc1f452bb809a02ba95cc3fd0d35481e018801f240d4ade08382f2a2c318548b08678a56b0e841cd8a40a5670c4c1dc8386a1830244860447d812220643dc847ca40f0fd490352b1882a17a2957c04d01514ab61b389eea54f4a9c19352ab86ce28b2954c96112da0d9c4ad52a78d26142a952d0c922f605b42b652a38c461792933c4a724cd4a861dc83e2a53f023c15450dfa1be143294ec4c3221d4a6e1899104a4e30dfc34d4c559c36385c2168e1298830c4c1e2838491d301fc0408c55189649c4040807f111e45142fa8c40919b041c1f348bf81c20f3a456c8ad119a23a41ae88bea5330b2c94bc203079942ce3e890b2a52b0e5c1c88afaa5270d9c4fd5291805a0f2a947c36716754a3627d8032a5171ab41d486dca4c3498428352898a9a1b02943c6b70a714a1675a908696bb15242a68b5ca507187436046178c82185c3fc528186a249fe100811b038149f61cf8397130d49ee4bf839b151949e61d181a9070d49c63129270a4ef18942f152758992443a75bc6251d6d49ce35586410db549c6358860aa4df27dc1ac89d69d6313bc8bb85491d624602936c0330636208627e869a8feb20843fa526b89fa05c486452699d66421a933c4b30cf949962a4850ca11f0e44847526385d60aa2466c36706b22332930c7cb1022460292fc41124bb092c2f4525b8d3a1a7c5544e318c82449a1e3c059078d36b610a910e9b571b343a28809230125e64bc8a7b072a25ea682c3691225337673f819c916b3dd436e48af87220e7c1cb89828a0b151445785c70b9a36b42828cdc915f341471885c91b5522b645788b506c222b24bcc39b071e25e2915c5470a922a62682c5051a0a172466c421b81d6086a82bc20920ad1d660fb875880e303d403851c181ea47028cfc2b1233d43b607d90eca25b016c8964e37892e38da88bc0f5222d3c4e07b8f129d2b07f474a50638946418a77ac2af1de947be0828f468ddb03d43764f3581e63cd28f6c4bd24553b5e1ca8ed6a3bf10fc8ef519da3da47ba8c7c1f9233944ce1b5918e847b00ec11e5009894644ca077c0ef20113e260838f88a0e700fc839506183f64182846c639211909c615b82709dcf03e47734ec981ee3b2292cc49b1d3916de0ff85b69ca30ae4728482780ba209a90dc2052435482e102920aa40716649014095807e02527dfc2071f7d44461689110a4ab0ea43fb481f80b2207a03bc10300ed398e1c892548b1308142c44ded8592398a5f7cdef1bda10cc5f752578bea46ea92ac0810106423a929c2cd01c9494636686e8a49f0c4c1a7524d8f72200a925c2c304d51c3e3878001001a419a924c22d04d1491e19c9236a48b41ec12c524382fa4772920c0f32375230e19c88c2a47f3bfc035523d8d320d4a7bec0471ef948ee1868386a47304040564fa185123e828ddd07b237548de1118254a46b12e4919c20b0b85464e1139192a4630e441c7892ca45f01440aa520586d60d9c4955147873e0e845244d6da40a451c6b6522d820e177a915c4391c5147ae35c860aa3cb282430b8a049043479441047f5a3ca30243fa8c0aa3cb47ac8f2458982461622914c71f02c1489e11182bb04a939763528e5d0db548961c583d0a44717e481e522185760cd4790521f824616341e5521d831a03c4034521b8962162c2e1521988c218ba90bc207079d485614082a2a4270b0c13347a78f4e06ca908c0491e1d46ce2fa91b2a41f13bc28350d7901213bc86b520d844646f2887d10f0ba9482e2c581c0a41307bc07b87a0a40f093c2f4409381d6024a902c1d103963142901c06100ca14ec06e80d92403164c2e151fd804a005c24691fca3ff07f40ae4e299c5211142258e3c9c5338942288e28a3fb143c20a409583a203ac04a43578d760d5a8fdcbd917ba))) (q (q (ReplayFast.packedGroup 6 0x151481946f18ff246043788ace96870dac57ac36112252b3e2868ac795ea0eb4563493b947624ec1b1892692772b3c1b5893a958704cc2f4845900a61794106808b04f609fc31585f70bf617e432b83c326b600cc1fb840d1fb60c2c0a9859d04f6079c15482fb019a170c8654aab87520e9c561445982661794106808b04f609fc2f4862b0bf617e432b83c315560274050845926b61674072803307ee165c5a18a83a46a2a0a758ca3b1c3b4a4c4e24b4382e6432259ccb390b522cf2559c38f06f92aae13d82a905f603340f487018b2e0f2a22cc13306623102099c20d04fe09ec1e18249053a11643808eb70786083413d827f04920a7422c87010cb6099c07090a915562acc0998b2fa5e626bc4d9835f12212aae35a8aaa9567083414e81e9041a0f0c13d827f04920a7422c87010242048c967470198821c0432d826701c242a41a68113023607a208bc11702321a6a558c6250d621842555c317069d1c0618b9105024604640f44459841a0f0c12582490c5a09fc13d808b15662ac4380803308b2471a380c3c3041a022c13d827f0c5a2acc55885e304921c0430286c515560f0c106808b04f618b4559827f1562178c205840d165e167459b85971662282450e8a1314764d7c5124b3186ce27dc30e89ea965f09249474aab87860834045827b0c5a0924559827f1562178c38086050d8a083431683c3011609ec13f8ab31562178c1f9840b07ee18fc12487010c0a46847ed8343081a165c12490c90a7e169c2a2859d155639745978b3714122894509932914392cbe12489c2955728ec4e28aab166d1c061f9861108b31ac435c8c408133116438080989563092c12485e10c4a17ec2fb85f9165e2ac40194b2f87fe1a64620834f1ece0f32593c3cb03d12ace106829d0786092c124862d04fe09ec32d80e109723a3c25b8b270bc60fdc206859707962acc8658eb0965747945034b278bc22c8e27d83fe9567054c0f4420d8c6a12cc10685e307ea139a558d35b1881139e2d1859708d5083610682a30ce64c4a106c6150b3a18d4259863f0786092412185e1041a49dc95a86590bf617dc2fc85970b4611ac01783fd0d360c7455984e695570d9c72e8aab15622c849948b2c89cf0f0c12485a30c6a165c235802f04860ff434d831d0b42115c598808f09ce0a92559d2350b862a0e104834c89cf0bec06683cb03d2444c0b68542841b090c1248635096602341e184e70cb6099c31486731e4e168c152859703ca0274235802507fa039410683c9041640e4864420d841a08241a68c4093c32cac59c8b3326522c7a106c20d02e631024abc36912ad141658f8b2b150a2cca273c59d0c6a12cc31f80cf01be194416382d30b2e0a94047917509ce178412486150c6a115c1e1846b0b8600bc1fe935d0b42079c59886b50d8e2a0c57c850516462acc50a89fd141a278426485a9074e3872591ca39144628442d48b228a0b2c9c559850516592c9e5a18b2f16512be65178a2b0d9a158c57c8365123d2a0e4e28a83164e26f2598cb31166e49341b38a371566284a926c9f7156627b259bd2ab13e52cc612489bd1cb22c9e55989b69647288c50d9329140d2be657c8b268a0b2c5c5918b25099213bc28290b2965f2c74598935f166d2be631c86a116362be459784c5072210148be4ab3898e18e4926847a9513089c3ac4a87898a4d5a542c4c326a12a0e5578ab3152e2a9c9af8a9e95032a245408a8715062a149afc5a926514d761218eb184920c7434d86b318812bde57c8af715ea3ac457e4ba7974e43a29adc06101b20f341a653598b7a05cc2a153578c7243a2989c2a705460274984c2c705f54a3e97d89c298834c1c98443c38b2e168c94782810c6218d4259846b18820fd41fe85e90bc609241e193130c524c229aac4c916ae2d229a8c4050a8e38ba989c2810c6218d425985a308d60ff41fa85e3078617a4124802518824a3c046931324ee4c22989c65b2002033c9a88388a6134c244e14c41a51e0a043188635096611ac1fa83fd0bd2178c12483c3260d2aae5558b34878700941408313188244141c283c320024484339809d05494c1e9839312a6a70ea43fc5351836a079407282c705494a3e2cb85a3050218d431884b3251e0234235802520420e240da80e505ce0f82810c3bb20414a3e04e82eb05492ac69478ab0a69f1adc3064d459a922f2421c8d44a69b0d6c49250338a7e40cc29c534b819e03341e753498d2e1b1a9a3c4d709be44828b0c6a5101220a48b086c09ccb1ae43064e318ad61b1a26dc3a91cca38c2269c4db09a603920d7c10f035d4d163338f48a6871f0c28445778d2615da76ac4ef1012201c3e88e5b1daa15da9a0c9f106c2274299fc9ef06c2273a8b1c9c506ba276a555c36715553b6e1c183e494bb1aec76d479989f649e2380c7990e011fee8b187fa948b297452250f5a1ea3afa99ec4c7221d4bce979836506b2244a7f7c0651fdd4cee29e853f096a170a23cc4c508f14ce616891a0a63f4c7c2f153378aaa2d4a54ac0e109c5153e2a78a94a66b13ec73553339006173a6b1c2db0732358a998c2db13e14cbe0f1832ca65b2ddc3118b789ccf399c98e532b828e09341975329880a130c2a393279d86483a401c7e910052d4626384c316a143be1c590ef070d4c9616d866aa6470b6c4f953218156) (ReplayFast.packedGroup 6 0x13412781e51d49299e2ce8a6694b70a2452d4b7f8d42496a0d7c2b7035d299e5338dc106ee17a40268af70b2e168c5bf531382da2974862930f859e099a4d9c957136506be1ba81aea29712d42154af1962a0e945784b7f815603442354af78c5e18d41178e2c94cf165c5334ad18616460a565c4690c5d2b261b08ac3939e15345684a678062370400f83770bd2093c2f18615256a2b2c05580cf019a034407f9127050a170c31886350c7e115c79383fd03ce0cb476886970de2151429c46f194ce11643788af71cba1fe41d68ac894cf2b0c97986cd261e299c1cc8a250b522d6c5b98b6b0c7a10145bf914aa61f4d4c05052f394762cb61b089da959700c4230924c95932b242d48aca88b32cb422c52bf8862300a956c4fd024937061bb85e9053a08326d2ceb1166e1bc490289f113d627b46d2932895ab149c0ce43778b42439c1bb8ad38c9a18ba1bbc377255a4afc18692f31b812b465688ad30a922b52979c5e103ce0cba95fc3770b3a4ab4873862f0c9e013c73a85a3209e165c0f28415019a0fdc2e192bf254a43ba95fc3131881325e3408c970cf54ab61e18376a557282450e854714593e0e5048a2d0986284a6d2cda513e537066e08f8295fb0e4c1cc8afca1af39ac70590d6a52f1ae457dcb870d352aae5558afa9f071a047c18f80a527272c1b08a0895770e9c55d528f93d60d9c4da527787e6382a7cfc9db13d20e944fd4b7596ea3e7c4e4524d9c5a18ba902d2ad137147f66fc8dc5051237aa8f9c353238f047c34d5179943e483c5135127819e03341e650d782720cb27f1d31b0ad9391635d88209c7f265c1b3899c9c5b18d470ec65105092b0631a8f850bc90dde56083769c170c3c1888032970f0c545c34de580c6036c9ad4dc1809e3f8a294c5291963147434d4abf82ce06721bbc3770c5e18d432885a3157d299e53485a914cd2afe1428031009e2afa106c20d0c61325e25684e2970f0c5c0194b818956138a5bac3a9075a27725b0c2d104cd2d7602d91f295f72bec1d68acc96ab130c2ea494996ea252499b8b7286f70e9c1c78ebf1eea0dea5a0d179065e0c3c0194b37966e26f21bbc0a506ee18bc560c5a121cd2afe2d0841486ef165c04c41338d7613f418b869a813304cc106827f0786026487186290b4209242f190bf1d4e474c18e92ce814327442d489d281331684099859d0c9e1934106862d04fe09ec31f83c3050e02842f185e5217e092414e826706ee2a0404c4505a4560d9c57c409980aa10541f983eb224a3a9c200865d03920264282868109c603341e581e915322afc3784a9995322a8a378c6f116792afe0938a1d0a1a1f0c72d8d9917012a8e4fa861b13d52a661b38a83937e186c4da4505947611641b389c4813337946588e0b1c7e391402d82af00fe03b424d809908e2391c27180cd215237047a481f11c410dde02a841507e6449434084e3019a170c58d8c40814304cc327864d041a18b413f827b04de0f0c0e482870c2a19c433982670b3a0ddc05082a9049217842828a8195f248ac1b3922b143a2cdc2a38a088a0b18fc5418a9915462a044ab8504954744cc8e387f895332d04541863f15321414541863f1cba31042d38aa295332afc56083a7071e2e04414877f20162a8455a8aa9150a2a6255fce5d23021fe440383a31cb62cec55f45058a0a2cf25a0cc971c5e37fc71680ed08e2124c04c83eb07e240f471349e193c22d745aa4a8396c22a0a551c16d257e14ec27d842a86af48d42e1820906ad2a0e64b8e2f1c5a11642388aa281431674045809d01420a740f385e9256239d401283f701ca0cc4541917b18812a0e5418c40961305a40cf437782661674106827b04fe193413386730c2a09bc31f83c30a8a15b45a082a904923ac45c38c410d7605b459d835307460bfc3fc8b81158220a43bf8377071e0e445404ac196122c2a55fd28b074e2b042d48abe970f099c6208b3b07464a5c3fc81e9024e2e0441487c50a1a28725c0c6e1224e2e042d48b8696132c242028b0296c32cb45518e1d16c210145be4b2d96422cb42028b3495472a8c1b38b6e968304cc2ce856d0c9e083413d808b013a0a7402181e70bd247f4072816b03392cee0b6834c967304fc1984b1f8d320d3a58dd0cb0ad922d61d3838f116a0dea58cd30f15c12be657c8b1f1666151c59e4af9963215342a48b1a93c32d845be854717151bc659c89e088b32d145a08b21166a2cec86b8ed88267083413f827b078604cc2f485e50b461164312865b01a2038425c84b705f642a415480a10de2165c047859d1d1e079c57c4e1f9c3e36661ea83d71b2d2be657c86b31fb60cc418e4af9881a0fdc35a8fdb0616432c3638d99158637ec57c8365137a16a44dd4af99b3237ec48e85a915f224ca6fdc92706ca27126ccc9fb15022be46cc8da58b5227c26ccc9ef13da27c499489ea95872b0c1ea83dd1b492b0e6fd83d71b31116609985a30bd21bc422c470f80ba1c3a378c5a11d4d116656181330bca18542f484010c7e0f0c31584590bf217dc0938c41027e0cac0a4893b1ece1a643784ac38b2e2b0a8bac053082a054c1858fda9587083409985e50b4617a413f808b22ea2b0a899c9f9226624928f2d1331221471e1d39204a2eb0c5c00d80210c563a9c27a91049ecf27e4567c9d906be2492378cb430de2)) (q (ReplayFast.packedGroup 6 0x192a9dac2d104d54ece0b681a4a763051419853afa7562e1c52e44cd892613329d6ce0b006604d419653ab884e1842979c30b25e64c4a9d4c6990d2e14f29d3c3bf07c54e963669158a7470f041f053a185960f429cfc9bf06ba27529cec0551fc5490615792408f3b03ec3ce539b83c207027d8c0571f614e661278ec51d594e5e11682649faf041402f820b1fad4e5604582c901c94e4e24d83f108314e4608d920aa0eb07f40b14095812a41d440f538f81e601b27d6c6391f594e3615d83b0a717128c1118f58a713115c317538780c2017c0ce538586060e441bc4dcb866e372a9c1c4331c653486032806300c2350c69085f51a754b5635992d511354e06097850ca5ab4b544314ed58b523b5296ac6bb24fb0d7443451cb8d76472a558c06500c62ac293dc60716c143b693e927aa0e70acc8764ef586723bd2364c6b30d9125be96a896e81d703ac8394b0f8d9a2c3a9bfc6b51c612eee02d8bba9e3f016478f506d83e241b28f0c05923c14df619a92269eb317d47ac91b2a3831d4437d8069000a095a833c17d238210e474988150022000c833537b81022ee29bcc19726c94dde17582e701c94dd60298ea7029d1b262af86c8a6e709241545371820e0fa29b7c05308294db61cc82db07bd1cce277812b0a121ccc76b45d1842a1742412c82523014dae48d836913714da62d487f6a4c702749315367809e014c0f452bfa33a2ff495f8c0aa6c705c429f914b0a7939165c38e44a6c305941a953578d2a1a5c0925353881a178a6cccd991bf20f746d15337807e07c404951338c0a1a6a716c4ef0a152c668728e2c9587082c1e641e7894e138a0a4c6b90c2102665618b18804b168c0f380250132092415485e5066219cc0a48da50c5d2bee35c84f515f502662d080988777090c2f240998b46026431190e515a502662d1802503ce44cc1529145266e0eec620802503ce0a944ab85970b3a026433e894921522cea899d3370776255c62080250b2e1674899820d04fe3c9c89285e9234a12c497c533787860092997c05302a54be6952869926252bc65788b44836f00cc0db92f8a6570c4c52e51e58d76465a556caa5241e2ab2899c0990c5d26ce1b0886892af44cc4d9895723c9435e12690d6a643093c979c22d14b94a76328893b0cf928fe1c78a3ea52326d42a989bca4b701441274b0f8d9e1b4458751838c9a18c2410c6b7104138b657b8e2ca2bf4a4414251198c7a4a726d2c5e900a636927f1c08d26c13e1610583869b4b4d5c9584b27874e0de257ccb8715912b3e30d8a34959313e48c14a9581c64d9a49dc2c1058e18c2378d2a30c9a44943184459a1ca18ba1abc2c10509009649d8a95048a0d5c7c283bb0b3a168c2d0859703ce499c8408af721ca11ac1fe86151b4a00942a28af915a22b24567813f164e07a410081a0804b18fc2d1859708d60094046845708b2387c22b85a30b3a16842cb83c91ece1bc409f921b03d111662d185a10b2e3f8c22c92f306d63b4c4934fe38b4616742d085971cba1fe42d383a30de2387e1858dc09b4b19f431884e3019e0a1254ac93b06ae16840f393529293033454a493b86ae3e142d18597266e16841ab8f850b46165c933925b1c590d5e7c283bb0b3a168c2d0859703ce499c1ab830d26563a44762877d00f2078c2b683870716022c49d83c50b86252427180cb1b81252693381092232443249dc3a32696325c27186150cfa18fc49d8af91592252249dc93b0ff23d9a1abc59d0b420eec54085a30b4216742cb8f8524ce496c3178ac10ce2457c1899081264245141ab86150c7e0a0c1dd8eb11b4a2cdc70f83a30ff24c4c8994e1f9fc6387a8afc3bb18812b062f28ac100aa178a840c62322bd2c9e3be813f06222c9a7bdc0df1ef529661c78a589f0b168c7c285a126c60eec2d1859726d13e161dd85a30b2e4da47c282c505e6032406580d126964db41898dc121013e161dd85970b464da49b582c105e603449b68f85061a4cbc91d536d803e015423585e30ce618ba9b5d09126414da62f485e50ce618bc31883f5058211ac9b3c0d105e50eee2ce85a1077503be02080eea66f2bdc933925aa63f08c498f52678c9e499c31743bba1420eec2d1933726c60fa29b2c201023605d29b1d12515ee18c433990e4a243080c1e550819f0a4c8276dc02d21010eee8508597266e4d8c2b68edb077618d4317864f07ca0fa41de923505e244647e343bb8b46165c762813907ca0fa41dd83bd05e2448401280dd08d54486046830d1cd6119489053639d8e3b6e2d18597266e079c9908f8500a23b6c0f4536187ea00ca9aed26708d54d6e4a4935b26b94c6e98d89c4a66f079c89e93371d224d4a9abc3f50bd14d4e2d185971c5a17a41fa8ea7256211ac0a39352a66f168c2cb81e7227a0f941f49357266e38b29aeca190a9a280a9adc5490aa627fa716ce2d0c5d4d5e2d18597264217a42f283830ce618bc0f4920700a64ac29a9c0e1164d38b67169351803a00c49585337a40e4c84958846b003a038c142533582ba00243f553218c6218d4327925ba40e11aa89ec2ed0551079e0f3925b0b4642841f480ff227a17a298dc369124d496e0f3804d0b464284990500b8722402a533c3fd08d50dde030811f2519079e2d08a6706ee0c340f3832c9b832b44722933486ef299c1bb83c30bd2) (ReplayFast.packedGroup 6 0x7cc2168c1d20ba306402480f90e7652d403c54b7855e125402e80fb01a212e42598c271842021460881f30b961fac7a0873b1e764e4c2168c1d242252d60bb94b387ba0872a58c199184952be60c80fb0566198c8a282e1295b0a2460b54ab807641f2a54c22d1826008c11ac23515e208cc11d8105020630641508233182e0a246128c231822173429585df134d52462509491184d529e8298c18a94b3d547ac54a381ea01b2a50c0fb0cce1342a4fc28905c1527621c84a3083d470e8e18e7ea8eb17bc60e843128ea4402965d2cb1cfd52660bf8c1087df0fbc82d8c1ca3d3020c8f4540183e607bc61393bb8a4630323f8c18d23821d047ee8219181a072412d833518361fc40418081182e303c08d91288fe31fac7a786f5000a487212dc25b1e423c4400094008e2f0eac7988c228757198c07d823b057a17d42518b91172652649df949d0ece1ef43f8907305c21344324839907564eec2d686d70dbe1d843568717052952762fa84a31e763d5c20d949b802646caa4cd497175e011c15e85f5086a01e46128199182230341ee833920e63a6c12d549781f60af4a4ac4391ac9406607b81f32031524e10584ab00be04148868e8b011a18d2a48c49b092a3084611808d1fad523e2408c1ca91b03dc608548ba91a305ca458f36a91b082c1c18c1103de30342c081c6a9130dac7ca50198cc217c4157948900164062a45c7550f221912a44c2af00b6521e38994858fba1912a41cc27290307cc6084efd8002002c77e547f810a124c7e04ef59dea30327decc0d22363ef2a3ec1ef03da303460785a3272151ee607947983da304280cc6452032095aa3bd3c3182d418e8a28c169047418c83985ef086e198c24a8823083651d6a3987a49047198c15980fb20c60b841cc85ef086e125402e800d083e1e9479d87ed0fba1ef47a086210c924eec26883ab0b5a208a831c2b30ec61eac8314f238f4a1bf47919100a8e71fb430f547185ca51be1ee8c10a8d7081ca3581750a46006c6128435087a308c03a8baea8d751ac5d78199184a10d42178c2328db3b8c60e546b887a51a62918c24a8cf0afc24c842b0a66149c2f68c27184a1b640ff86491c6e1f6c3f95465a2a2197c3308c2318320b1440d54638bea0fb42518420a8c33b8c2f4545f8c7a0e648be545da8ba2ff421c8e2ea8bb10b42198c06a8b7181ca2ccf270c692f7e1958ed100a2053a53dc93d07260e6453d4af18a4a146c34d452b8a5614c476f4187830e2f7c0c18d1a830f064c0c34aab95562bc27a9c0f11ea5515e5998987025e2a32a2ac5370d3548c65c390c4927b0e5c1ce839114a524ae918893d072e24aa67fc18d0306345223ad45519fe11d4611545588ee11bc61051af81ea46bc266545382fa0582a28c3d713e9513e0f78160a89b12542e6843509a1512e00f842aa893043478f5447894a1faaa22c05302a9133623784cc96132c244ab54439222246ca20c12f121150fe8a2913f054d3c5e2528f169b5b0e6c6d6543d8c9a1832a1dc7a123c2004420c54398716080c1c24b3592d22cd23e9c4ef0fa615d24b4c969042e08444b0496993e6083c4b44b35923e245410a8908961b04840df4abb87522aea571cae3161a0e9459a54378d4245fa5dbc93b109b194433d484990922edc4265435887210b45ff5433890e15fc9ee543186ce219aa17c4f324f1174e87985d2a85b131c2ea4d6d89de04ac2844ccf9ada333aa15c6bd12ad42d685a8ed6a85343648a450cf8d56433aa13c6970c155096048847e9c53185421f8e28a5cf17743404d679ace4b9aa11c6970c215086064902ca83f3cec20d50d98116022486c541d89f2163aa0dd3c30c25506609b81670aba068a0dec02f05020c6c84c8635071612cc0de846aa82f104c92e541585024854a09c2a7282303fc054540fa28a18c2a06c29b0e95502e2e581f304393a8675083e8a81312cc800445f88be18ba7cccf9905c9501e1ae8a1c837306e49595405a6ee0f9aa01c28121f5500637a80688917122c83f53ff931a04b44bf4ef181f63bc28acc6ad0d9a0eb41ca9158a7fb131487453fb8c264fdc9fcc33f0d354fde16791a0a7eb045c019429184760a429f9c30f06554fc612485e4a7df391401953ed897212c43174f85840a3e129f5c4f914cd4f569ea8f92a7d313cc9f3c6bb02da14fa9f2c5a9226142c627990b0a7c71a7c3508930a7c30aec12d4b1f8d2a2c7a92bc22d068a0b3c1324d658946495a687c69f0e8931262f985f51a1d072e62481cf03963172624cc4903a23592973d2e7183d336e00f8e7e999f309466781cd19b54b9e66b81cd19953d6660e8c15183e128c11183ed085e3d6239ec04725cd087e39e821e979f05fc0c68191179d0536016814ca7bf08dc14253dd89624692685c43d087e342a9edc2330bf6099a9ecc56f03814f5e11b8eaca7ab3e6416f53d3819a0384272430986120de25dbc18910922eda9e8c40d0065310e041808118854f3e24c84a319353bc61598ef120e54f3608183e89ee307bc7b853cb83de05fc7b8cf7102b53bce04182ad05123bca9e4c2ad05c9372e19c8dcaa78f041403d53c58c4a17929e1c23305920992039c11300e605d274fc0451d3d4f06185805106594efe842841b277b00340098f4e8f370b1c3cd8e78a77718ec32253b9894a12642e753b7894a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a47c5c6f50e32514a088c11118562ebc0788c1b2956307c21f92711f2a309c37a82050e323cbe7c88c0e8b5b2ebc60d83d9056203c449b8c1300764f541448c171cbe394c60f85ed0c5a41f46104111975e03c40888c0f040a16b460d83371836309c36c80f103d63cbc3c78f8aa95708b493d527181e207ac06680df087e12843879067057e0ac415b8c231856306460b86751c8b0a6417b4111983616b40888c1f094649c2088c63f022208cc31841118222306c2d68baf24e2127c6108e45182600ec19b8fd0a28719841724e4587f207ac06c9151175e24dc1999143183a01547228fe2926f056460d8ee918320f840ce83d9066e24da938c111010207ac19b8f1e8b5b2ebc05a82b9057e0acc60b8c1b1832081c1018c11181a442c0be83c5182600ec03486f50e3220521e2cee9078a449207ac2bd092212d425484af0c92309c6118c2108a203d4a3f85ad09a13c5e1058c111e2e309a11fc2b918560ab460c823f29b90dde1bb85ed27690dde05a837718323ba4a558c1286ef10fc1f880c508361cac37f80b522a20ab483e8f95182e00d41198e530c0a060c6068fbf06ee49c2a7ed15129fa306ca7f8c17018a02d41558615020e3d5440d84ad094e307c6158c210bde0fc4a7d8baf27863f4e1a28c0d03063f4aa7ec2b1057e53f2a7fc2ad057253f660c8c2b020e12b47aa5245887e17cc92254fb820639fc02380490bcd53e602385e68c3f00ec22894a30dfa1fb4a7c8c2b0cbe17bc30f54f980761144a5186f51e1a12cc9c98c20a9ef3b9c608540b81ea0634a055475983a0fb4a3a50638642306c24a8feb182a0b3c2f690fd0bda3fac60a8c1101f207bc02e810318320f7477990629fd730440bf805f29f217d42f98c2b18521ebc6108feb0206306415794f7246d3fae259808d05a603941018c0f1fd652faa7cc22304b253dea7c87508ef7417460e83ed06660b3ca488c1102fe07bc216841b076753dc3d14321a8da308c02e8c1103de05fc24a80f929ea305419b83d7082e53e43d194fb0e423c943c7877b0e7e52ec1b8836d043a086460b83210b9608cc1d98081018e0afc6158b610c0a17b42fd91bf1852308421b83f108350ece0ef872f1cb63d3484783b107660afc89854fba89e3042a7ccc1102fe07bca7bce9302c153d619b822305760954a79c7511eae3a4c7a0800902b551b6a36823b29e310042f454ef866e3032738cf2d1825336e66d8e70a9db48dc609500fa01e0582a75cf2718415216225946788560fcc60e40fb9856198c24c80fb0bda0aac0719467181a01640fd94e9182a0b2460b9485227553a60fd8059067a20ec7a08f511eae003c12e483b8012002c41d549f8cc603ec15582cf0596305460b83ab18263cdc74d949ea8cf109ca3354e78106089c8de54e585560b0c1628c151836089c19e825d0e3e466aa71c26f0cb218c288bc2a10512267a3a3c65d0cc613a461146f783de07c4170cc0d068a306a11fc0830c0e307c02e85fb1852039c06880cd019e032411f8baf020a532c6118c111832125433382ad05123d2417081f30ed6309c3e093bb289a309211fc2250c0e307c2fd8c2901ce00ec21f806d0dee445c3a38c19051208fa88bc107184600ec2f694e3222e307a8e3c11d238d538e0838c23007618046148451294617b437a86fd1e221fb4a708c150c0e18046158c2908a2197c30f54e1844a0ad412b53f9820e308c24a849727f2307aa6ec103175e30440838c2301ce033ca6e8c1529c2537c13354e181ce040c5d78c1129ba305406794e3183e538413354e39822040c5d781071846039c83354e18062034421554df892a125c60f852b184d53760f782b51fb9536e0bb817d1fcf05d46064f77855a0a249ea8fe71eed5366786871929aa0ccc1a28c0d29af060c0b054d59cbe394c60f85ed0bf6107c21f8c28a7f314cc6134e7b892e39ea298c3470d350bf61c1858900ca082c25a910d01ce0bf460c8103175e14c475ccfdd182914c69e191450d724fe217ec3830b12082c17e8c210b1614c475c83ca85fb53541c18589096a082c88682fd0e17147c61242fd81ce01642498085018e1d0404581810b9a1c2c10e81c907a644a417e801b005e4a5aa6ac0591e4e452c28f8c21005e3094894818103921c2aa69c44113f9491e15e94d11e62491c60954d18ea23a4c19c8160a99f003c12b53358f7a1eec7929334a99b180487f842aa997017c08180e4a99310e421e8c230bb63092a63c373298b07240df54c383e20ac43f54fd3887e106c7e98f94a97f18b460b54bd87ae07c404182b7018e3c1c3c681c91fc20ec46078373037d52ee04182b71e813f2e15782b518323f2c60b520ba416303a883cfdb220d3e960318f9300d2304c01a822d007a00cc7ed8c1c8f5f0174249808501f21ebc2168435297230746128c2720ba30649ed93bb1e821fac79d873b0ec652eca5a84c91f494eee0f793ba8f5f03e41f8805d09260214a5f8c1927b652f43d787bd1e8207c40f981ef03da306c6138c0d181e530ca269468a987124c3318c2b08b615bc93f859d246953061a28c14a97f12f422b905d091e447c4fe54bd9e764e4aa5dc51f183e46b460e842d272552e60428437185210b460e905d18324f6c60880f9092a01740f987eb29714f6e15582ad055e0acc60b8c1527b630aaa5ccc110b96) (ReplayFast.packedGroup 6 0x19dc274859b27a52d762ac8baf1e62304c6088023182a2d740bf8c0d040e080410490311836303c6138f5701023e248964b5d804630547bc8c271f122ee40408009181e08041018c0d18362d7419e90509ef33de41048c0c9ef30814607820b1836008c60a833d1ef2414638f90509f1312847c48c1ea0a3008c60a8559175e3cc4a764bb98ab22ebc7988c130046305402d81eb018e1c4c7498efb20622ee46065031804630541038c1b066a48da5dcc559175e3cc46098023182a016c0f58b5d2216080ca7a8c1a96bb008c60a81eb206115660118c1520a2306c103820321fa303460785591d2640322acc5591852414460d820b184e43f41018c1101e22d7460f8f89181e02040118c1500b607ac37d8f9318262ee40634f89894a1274615944718412ee60118c1501be0ad4157924296bb414460d8203181e020460880f10416309c1038c0d221643f42ac8c29004630540f580df094247fc5ae8bb91d26306415a86fb182e3e4c7c48c12a0a315646148023182a07ac07080cd057652ac60682010412303c6138c11010203c4a829051183219dc1eb95090e7608742e284e8aa13008c60a805b03d644bc3f58c21094a12846158c1f288f0fe49115051aa0a52ac6068c1101e2080460780810412309c2ac8c2903d6038406683d920a208742e284e90046305415d805b03d619743388ec91856511c3b15051aa0a52ac6068c1101e2080460780810412309c0118c150576016c0f5873b0e821fac8e084a10bda414460f54ab8046305415d81eb182203c47ee5243982e30647c4c2991f1115662ac91bd81e230427c7c67509d115662ac8023182a07ac7c78c1f0be610fc9df8cb98576306c87e8cb922873bfc7ca4f8faa0a3e3a87ec2072a0d3e3e87e8c21010a008c60a9143184e15640f580d901a652ac61292431f1e3e4c0348c1d182600d400283f31cee1adc28d85ed0d363d3c8de92f5056a30648928c16a48702140119243182952ae0118c152286309c2298f9524871bd437c8719225a32e460d50fd87f2008c60a861501c23c9c74b85ed21fa307401e844b00da1bd47888f37182e18b430650fd890225242cc90e48ab3038406680b7248630ac8a18c270942127460f8c210ab2112c7938c1d090219342724559a48630ac05b9143184e128460f90fd0dea127461083f91f2a01b4a848035007a307424085591291450e0118c1503d608241058c0d2286306a921c0b7018a008c60a81eb094a540c613820904163ef460d50fd9e221c640628023182a43f42f68f3704ae305c0079243181a205460852438412309c24e91c38c5a308287ec719016e008c60a81eb21fa306c8288c27041230348a1d243182143f61038203182230348858814a0a31274a754f2f81c203342744f138cba13a265cc1eb040e080c65c8c0c88630ab41448f12878b0acc8a142b7983a39dc60f4271840e080c6088f2f1819044607983d505624f541d882870512305c1b98dec8047008c0888baf238605a40b7c0cd00f50446608818d0222008c60880f100ae08246138201181e081c60d81eb019a037c03486f50dfa1be43ab876902de09949e18221045a305c6098fa1297609c460c84a5092e0a1c17b8c2b0cea308a0b7c1730045044601180df01b2034c01d803d18263074116826704ca1ae41a1816f220d008e60682b718560f140118110878b03342189051078910c661491c30666304415b8c2b181a07aca7d8c1901ee0acc330817f07ba058417287690e410f168e182b71856303406680df078a307ca5585ed21f90f1606f94a9030b18041334111981a07ac06f8baf2a0a30440788111184a061474986fb1f2a01a4229843d007630a460f91a918250ade15b83c5086152660c18bae878b526460642b7819a007473f8c11175e30340be82b682232ebc078817d078a30ac218822d0466304c60b803b00d21bd437e87190ed2543c60d81111f425432a87c1eb040632e6885815c878b2ebc0be80f103d6540c011950f0002000c01d8f1f18260acc15c8cb918320f1460b550f82fa008c07881eb2a1e01a40049140aa1f541402b81eb01e2008c7e88eef181e0afc1018c1aa9ff0c8473851c3819a037c8e154f98e461cac20f54ab819a416c60e8333182252aca36cc231e6251b460954ab89460fb407c842d2956106c60d87a30406082c749910b20ea309a218c0df04ce17ec614927b183e033421894f9175e10fc48b54f99e1e46b4a7c443181be09940b48c0d18520ccc13385ed03d605843918e930e561bec2188baf087e01bc003841c8863037c1328c29019a53ec6088c1927460f7482d89eb0862307215bcbaf03d608b4609803b056e306c10382031822303488580f100d2516e77f815c856f30441198c17056e0e8c5d7822d0106304c01d805703d603c40348eef0dfa1da47d08c1928b653fc6138c2904120444606545b8942516c60f550d985253fc60c550b83223042a84cc25031e3042a83c183181954160c68c10aa07128c2528f17983e147c61340238666033406f8265278608b460b8c1301060ae4a808f1700462ebaa80c337183553fe06685fb2056451415354ab83d60afc25191e1078e020c0068c17084217b48a24cb9822230a45d780f101be46a489c8c1f0bda17ec61584a3197249c62f08c1c8223306c19b8baf01e207ac0888c130076)) (q (ReplayFast.packedGroup 6 0xb0c89f91452312099c17b8c13182e12e41108287007630ac15c82731ff21d6a218c259175e17b424a80f900ba008c2fa8c2b09720b1c8088c1b08623f1c0728c170112089c3ac8c0e88630aec0308c0d03f63f7212cc023182250843d78c2109623d54a658c15058e17d4615416f80ea307c60884ab020a05bc61293bb0bb613a42188c110cee306407b867118560acc2518f3118261974082805d00be008c12c8c15272a305c04182891e91096633b8c190ce230ac1598f311826041412c4431895604140b78c250bb613a403a8c1f1822017c0118c2922a203942188c2b0bde12fc60c8f55203e0ba43079451183512fe6148431095604140b78c250bb613a416b867a8863017c255810500464544072816f184a30449dd8075183e0b441668c15182e17cc79b852329a230320b7c105095601d460f8c1100be008c0b78c2922a210ec0728431183203dc25f949305a20b3460d8c15182e07c41ec85f31e6e1d447ab87410ece08749e485c51e2512fe60c8c29183e30ac3308ee328e910c602f84ab020a008c8a880e5183e3d541638c151892183c502416f820a12ac03a8c1f00be008c7988c1302de306482e9421183a03947aa83ed085e0b1c60a938b185505be771816e84b330441ee822301ee017c01191b30ea23d5c3a0876708620b9460b8747221a171460d81f1043905be16b8f31182604142558075183e304402f8023183a10bc0b78c21011a03941ee825918563d6416783e113d5096660883dd05ae304ca4982cd07c2305c1508a5a82df01d460f8c1d085e4f6c60880f705ae3cc460981050956017c011816f272a445c60b416f983e126c042805d182230547ac8c2b2926306c0f88ef726f901d60b7801f04b230a423a80750a3e14cc0d04475803e01dc60c93db182203dc1fc8c21010a0fcc60e8c23091e11d4249851f184a173422084cb11da1eec3f581ef04e109660b783f907e6307412c8c23091e11d422189fc84b30964138c533181909660b7851f020a007c7878159034105be25a8c112296147c2998c25181a05bc60a86070c0230ac614915105fa09641388c2284b3126412c42fd80460aac15982fc84e304147718f2d0bcd09660f7805901f2173432f844d266a13420b7c27102de308c25a8c110046454412c82ab055e0bf6a658c1884b3452c2f68533181a07bc12c8c1b01f247a49bd8c1705fa303a138cc110a6630340f7914b0bda031419c900e84b30cf491493e082df304425a8533181a07bc8a585ed00be008c082816f1856524c60d9151067a03940b082cd0e42305c0f5cefb232505be6088c0d03de491a011c1eb004630542ac8c2301f209c46088259184e08241058205181a306c607910b05760cf4040816f1e3e12fc5a4416f84b2309c1048c0d182205bc60f81810e15096673d8baf0ab2308c07c816f183e008c60a81eb01c2033424b825902ee3ea47878c13003e10ac2f68bb9241a529a12cc559184630442e5849701f2008c60a805b03d6096460682070402306c60782bb0102031c3a083d7043909662ac8c23092e304407c816f183e008c60a82590406306c15d833d197217b47938c21010a0f1a12cc023182a39ec5d78f79055e30647418c130446303c2ac8c231822172c24b816f183e07ac19c900d0e421c8c77d87df04b217b47938c210ae616c27bccc0f0102442c2ac8c23092e03e40118c1503d60ce478f4e7b84e2156461180f902de307c0118c1501c2113c2228451184a30746148e750a3e17b42fc8527184e30ac6068f892a0a0af4a74937b1836080c60742718ab2308c1388497184e05bc60f870b004630542ac8c2304e2125c613820b18360824606833d1822081488580f90b9a06045a4c3d71ee109c62ac8c2301f209c46088b49175e39ec60d8207181a05fc1058c270b96080c8858c0f0046305419c900d1ee21c841ee8efb18323a0c609822304b139ee2ac8c2301f209c45dc8c1102de307c0118c1500b607ac15d80c70e8232e46068209184e172c1eb821d0a4e3de265cc023182a156461180f917770aeca744bb98ab2308c07c8023182a020405e8c0f0402080c60694e918352d266088559184603e40118c15169202040008009181e08041018c0d183605f491f90589693156461180f904e2008c60a81eb19723f021fdd271182503e607c8c1084e317b41388baf182205bc60f85591846008c60a80e1019a10ac793801f07e60fec610848f1e1e021488f817702d630345dd8c1b0406082c607858f184e15cc5a442718bda05bc60f81eb01c209c42158f2707e6308460e8085007a3ec2138c023182a0aec1298c1b21fa450c138416f804630545dc8c0d040e306c15d85591846304407c816f175e10e424a91bb0bea30ac2ac8c231772303460880f90402303c04081eb0046305402d820718360aec1048c2702de2ebc21c8e7b0cba038406f8feb8bda196a0b7cbb9181a3fac0cc816e9fd715646118bb9181a30441048c270b9630942ef8f79086a05ac4a14f79aa1630925dcc5591846304407c84951772306c1018c0f1ef205fc9bd4f79804630541578c191772306c2ac8c231822125407c9067175e008c60a8e8318260ce47f54bb98ab2308c608849501f2419c5d780cd29fd2d767418c128ab315645d780cd1e5a17946088023182a2ee460c82af01ee2d725dcc0e1019a) (ReplayFast.packedGroup 6 0x305408d8c0f05a6306c1668c1706ea089c05a85b2823f03f408f8c19058a0b041618c1b182e30540fb874d069217b419a9192869307dc3a680fd023e30641618c15058a306c1608c170692307c19a8e50869303f40718f9a83ef046c60780fd023e30641628c1b0582305c1ba82c3182a089c05a81f6823f046c60780fd023e30541678c1b0592305c1ba811d071a0b5c1ea83e113b9047ea46834b01fa038c08d8c0f010202d40178603184e129408f8baf0692307c80a948d23d2305c165922118350d26a4685f5241a1c5c609411f8696016c08d8c0f010202d47a08f3b0e263bec08f8c1f0bea0d248d9411f8696046c6078081016a03f4071811f023a00bc3b285fd1852149c3d8c45318491d967e08fb10bda1ca601e94668c071ca425186028e53016ca46834b01fa046c6078081016a1c4c77d872918360d2c08d8c0f010214cc78947298596305c11391b30c0714cc60f434b823651ea07ec0fd183e047c08e945481fb03f461580270042008c3d880e501ce0d2c60a811b181e020405a85f5094630440f690851e9e0d26009842081fb047c08e869b0f62180c32d865d0046046c08e811f01fa306c5448c21004e008407280e7181e02d4085834907a20f3c1b983d31d5e306417287650e4a463c29a8c268c07008c08d811d023e03f460d8a89184217b43018729183d2a263168a890d351ca6013802100461ec407280e701fa306c1a58c150236303c05a810b09361ca4613947901023c849df833328d51ca602d808103f23c8406383330e520f441b9918e95130d2491247b18f621fce3f98805a37a2eba3f9c0f928d91ec608d8c0f28f212441a58c1500b6046c6078081016a006c3898f410e2a3bec79d87b10fe630ac54484af094e307c61185f529361244068841b100a10d45d794b11e1d2a2608d8c0f010202d4248834b182a016c38a87b10c5e1fce24884b7097212cc60f8c27184215cc74e45b38e9a07de7a1827681fb03f408e811f042503f607e81b10236303c04080b503ee0d2c60a805b023a047c2d987150f62309c3f98c210ae61a6c22d83f10a6e307a3f9cc0f00b618b45448c168b67084c61384a128aa307a109c5350d3506c601080270046039c07c80e5095a308a07ec11b181e07dc1a58c15016a042c0108027004630ac07e80e701f2039461184a90956307c61385f50db206c43f993b6836303e461184ab184e129c6108573016e1ca43ed81b10b66084c60840fd9856046c60781f70696305402d8081016a3c147518713018e3d0477d87db1e7638dc60f85f50842004c07e4e378236303c0fb802f0a66149c6138c250db238dc8238c229e27307c2fa92209e0b1adc8e34ea3823a046c25284a3184e3a8c60f434b823e0474782834b0d351826304869a9e0b00b413247df984604146088baf02fa10fc7ca472d805a099a05ac2ab016a00b409982648b6310e4a5c8bae824b3a5460640b5982a0ad460b82bb183602d41c1802f004e008400d92f5005a16c461384fd24da14d409245b1982a0ad460b82bd185618b461082bb183602d41c18c0f06e600846088ef718460314060810b0b9615cc8c7872d0fbe16c205acc15055e30640118027055602d415d8c1b0042039415a8c17005a3ab417590a8816b008460a8ef718460aec60d82bd185602d4155810b004612e46138f0507a20f34199831718220f4c2e591f306924f2c6064f05857a30ac2598c21096e307c1f884b9184e0ad460b82bb1836031408583730706303c2b9918f0e5a1ec422d4ef7857a30ac01184ad1f9539ee1198031085612bc31b40f58be20af412b87550f821e4407a40778bda00b400e802301f239ec60681750a5e1adc0bb82371d1a3b7c60b8c13182a01dc5d78ef729c139ee24c80f90bda016465c8e7b182a08cc3008c171852020c15c865f290d39ee65c80f9044200a401182bd1cf6020c0428c1718420b0411784af1826532c5d78c1104ae05f477bcf110dea3e4a73dc2bd00b2126407c82211e823d5c19c825c997307bc6084c4980b2016ca608c0c97731264251849f1846307c610808d10352d26199934a94b707ec37c805901f252ec60b86f51e1a002400887eb05760ac460a8c1914b62ebc8a285ed0c0e201460f4a5ba28a17eca7d48ed83f605f43cf8f8b0f7703e40358439089e307c5788c248f3f07ec02c80f90002001c001803b02b6304c3918f25227e1cac2f68805183e181c615875989320afc7a0474780b603e419a8fcd1eae52ec385c1f11821006625b8023058e532c00c80768ddb30541118c1f23661d547ab8efb0e56128c15e85f502ee016c60894630842107c60e800d00921bb4613816f184603e421a871327763092376cc1103e641147a045599e62518225fc2c71ec510c6078818f00d50ebea40843901f2128c02e82b901061fac37a83af086217d460a913f097d10c604182b9094603e47e743af80ba03e438a872b087217b420f427581f2017482e8c11183a07cc2168f3e84b30f4c07c8c1103e63c14a0541ad85860bdc143863f092a105c258825918423ecc3cf87a51e861eb43ee84310bfe156460b82b924b21bb4325827506e60ebc0d68c1b181e16249fd4559896230847d9872b0dfe10e407c8299097f304c01d806c886345141338c17044209ce15c827284b303e401185ed04b22ebc21c8431182a))) (q (q (ReplayFast.packedGroup 6 0x307c08d8c0f0246048405a810b005a41d4391872b06963d4400684210bda14c4136434b805a0d2a0d8c15f182a00b460d864b0362523460c82c306970d2c2f682668363306c0638c1f021603f4606864b20ea1c8c3958f2502be30540fe811b181e048402c80b5005a3d44a5d800d182e108416485ed218a09b20afc15f06ea30640638c1f036230ac2fa860301fa30340fe80b502160d2c41d8f508c0703f4606810b05820b1460b8c1b067a180c83a41b18e2a30441ba8c19058e06c407e8c0d03fa02d4085872c86eb03f460681fd016a042ca468c1106ea30ac38a872d82fe1e8238ac083010a470c60b4375a91a03f460681fd018e307c05a81f78bea057684293bd0841046e08d815d185607dc60a80fd181a07d405a802700460b1c0d8837529963f745d7437582ba30ac07e8c0d03ea02040638c1f00b202d424884b3097212b438a8c21184e308c39583f10b62106208dc0fd181a07dc60a83391832046c0fb8c15018e307c07e8c0d06ea306c3969491175e204c608472d9832523407e87df18190dd608d948d03ee305407e8c0d1d32031c60f80fd181a00840138023092212540728c23020a2ebc3758c10823752340ae8c2b03ee305407e81a926ae30340fa80c7183e02d4085802305a60b3460d8c17067a0dd408d87b10366128424a856f184e308c7b084fd1eb505760fb8c1501fa30340fa80c7183e02d42fa84a3151238dc60c948d0e5a0cf40ae8c1a9c6f2a240638c1f03ee30542fa80fd181a0b04a728c169513031c60f81f7182a17d407e8c0d15120ce41a54a8981fa30340fb8c1506721cb2406cfb318411cb60638c1f094603f460681f5016a02040fb8c150bea3c821a5c0c7183e03f4606810b0042009c01180e701f2039461184ab094e309c74a8c2083ef00b41a581f7291a484c60c41f783520d2c0fb80fd181a1cb416482cf0586305c60d8c19066e1ec2396c34b0e5907de0638c1f01fa00b42518c2b05a207dc136434b835203f4016834b059e07dc132434b81fa06a49ab802d0696523460c8f6f062e0d421a5c0fd181a306c1a58c290bf630ac32580c7183e128c3efc1f5016a02040858f508f6303f4606808100b20dd48368c108697306c0d480c7183e03f46068021004e008c30a87b105a206c41a58491092a039461187df020e041460886f518322ebc38c8f9102fa0ccc2d6434b81fa031c0d486150f620b440d88c0d03ea02041a547b1a6ae182a1a4c4a91845057e07e83391819031e0af80fd181a031c12e415d858a0b2c60c8c17291a47a2063c15d0692057c19980fd181a016401686070c023dbc9e18265185630a460c8c17059e1984a468c1b03f6031c89d83a50ed24f220aec15f01fa30343d8950102ba2ebc2488021004e008c40680e5221a0b4c318480d820a01d46118497184d1ec660880fd02fe30320aec0fd181a060c40680b701860d242f680fd181a02d40858f9502ba3a4c8e08c150c0e18046158c292a061ec2406c10b018603f4a2d8c0c8f17306c8868c168eb703f46068021004e008c3ad4349805e0d24215475ba03e041c60d8f55067a3052304c65d0cc64044615434982be0ccc07e8c0d005a038c136825d867230520afc15f096a309c07e8c0d092207f42548c2301f2042c05a84af1842021478f817701a2006c787949882bf006c12e8c2302be39cc5d7415f8692306401784fd085603f4606810b02be147c61381fd02c63a4c0c1948d0bda03f460680b5238230543048607024230ac60784a526f5057e1a48c19291a00bc21585ed09fa3a5c07e80b5184a14f488d815f1d261bec8e08c150c0230a42298f94869309746118021004e008c08384bf1f8e18c212ec02f085617b407e8c0d016a03e43ad8c270a3e30944068baf0f16057c88d844f18321c8474983491df61bec60a806b000a0972406c075030230423c5c75b184e147c61280fd02be3a4c88d844f0df61c9a3adc0f9005e10ac2f684fd01fa303405a810b03fa125c7a880811076303c60a81210c111c9ea468f94869300b4011834905861c9a3a9d38f000a09520afc0fd181a042c28f911b02bd1c7e77e8f20869303f4606810b005e0d2416182c50582305460d8c17085617b48c886038e3e464a1a4c0fd181a02d4085802f0042009c01180e51036532c0738c23175e30440be81ef02b63c7c749808100021bec607806b0242048c22885fd1851031e04180fd181a02d40858027005a008c0fd83491832180c60a82c3018e532c5d78c1102fa192c78f8727977230ac30382668c9703f4a7740c7869230643018c15058603f460681fb0106016405a802d092212d425b80c70e26309c615878d0fba3ebc36c83330c9617b4136460381fa303419e822703f602d408586030eb609da2d9cc1102fa1d4a1a4c0fd181a07ec0858349182a0cf4301878b0b650d261a48c0f0246048407e8c0d03f6016401686090e4e038c24884b5096e09b489d8c2718560ccc3c78fae8e4f0d246078121024618247cd47178c1210aa301cf2502c50d2607e8c0d016a0d2460a833d044e20348cd45b3a0e230421c6c4b5095e309c2b98c20869309bc0d48348869702d408583371ea10d2607e802d0c6244440fbc3172559047e168863082371c9c7ab8227067a095207ec0fd023e30ac1688c1505a6306c1668c17205203f408f8c2b05a2) (ReplayFast.packedGroup 6 0x8cc6098f2b182d0b860fe81ff05c106162958c27092e03e489f8c130076192c25b8c2b030a30a4228865f00da1bd437f87190f8213442e38c250a4e146c2928c0d1dbe07f4136833329ad061673d81848c97134c01191888a57008c25a852b0586134c8c4452b8a3e30942278c190a6614ac606911b0e4e1bd438c864a8dd703e416782c905a2306c60b8c2b03f6020c3ac464b84d2099c19982cf02c207ec60d46098046134c7aa45b7831a1bdc078833300ae02cc01185b718320f5ca5e8609184601c424a84971e2e3092304c107004612448a88f548b6f063416b85b68c070dcc83845db9832176c60d818d0b6d176e0c686f7291a019c0598345068e0cfc606819d0bb620dc7d245db86661bd438c81608b6f30641ee806707460f8448a85ad82da0672269cc11031a134c9254531a0ae309a269d13f182600ec60881071846015c07380cf0dee01a437c8267228a537c60b94bb29ba0b821b6c2af291a02cc01186f91eae3e543a9817722360ccc0ba434b87e65234a5084d11852198c9118c2a85bf307401e844f0c1246bca7542b7981a07ec7de428f9e4e18ba145c43d08920ada12dce77183906c60d88c19185219c425684bd0696032406580cf020a30445d78531182a134c2d68c0d0516305c147825b03e6148c613425b86660abc0c683dd291a18fc5c88b9304b6307401e921d1efe1bec37e87790ed20db416f82e5073e18ec8ad425b855e0634a468333207e304c11780b300aa3f8c0198c2107e6307c24d8feb04b50a3e60c8c11175e30542d68c0d055e015c1ee948d0166008c0ba9057184e158c7c481f30fe217b4315428b83623064614834b182204145d784ad0ce214c460a85ad181a0abc02b818d07ba5234059808305160ccc82b8c271f1207cc7798eef182600f4938428b8362306415783dd291a18fc25e8b9117263f3479a8f570ece0b7c147828b22b516b619c881289a712b4338834b020a14c460a8c1918220f740598023184a069c2d68c1709a63f3481783331fcd16b61a58105184a12b43388baf0a62305460c80cf0cb617b42fc8c1f087a490424d91c28a63033c2fd865a8697306425680230696309429884bf184a017c0308065175e068c88d8c1f087a20fa269c2af291a134a298d48d05560b4c16682d11836305c60a833507aa3f34269cf571e221d9c37a82df0512304c7988baf03263e54224843d183a307c218c3f324450d2e33884ad09d23064a4680230bb6309c6088f8903e60d2c60a805b086212fc16982cd1836305c19a8fa3297512fe8a880e48863017c03083759dea2eba1a5c02303d70b442fd9188836330a433884ad020e057e272859b09d1042e059802302ea14cc1998c270db23ebc2db8f0106e615bc085406f858609941a28c0d0306057c60f82670bda008c1f68433007a06c46158bb908361cac37f806e836317b403180230bf630a40d89151018e308a0d8c0f9092a3f4a0afc2c304ca0d14606833f04ce1ae42f680630166008c93d8185209a30ac61494fb22a251945d7881b0066060c611803508a21eec090d4730df9046e31f938882170f2c60740fd887e4402063c107097d02de5d780b70186031407e91510046031c1638fd881fb018c75c40c798222ebc60c80b502fa02dc0618491004603f460a80c718360f640858333023617142ed90891ee20874612865b00061cfc30385fb0df2307c685843082370ccc60883d9175e02d406184910046170c08d86bb0ade13e48858c0f28a61c6c39087250f1e1da40d98fe106e6305c7c693de8217306c1ec8baf02fa02dc06285ad126e30a460985fb27aa394ca5640c798222ebc07e8c15016a042c063811ba436308424d8c1f0c0e14ac13340c7804602d40be80b70166442c60780c706e620541e88e93067e0d1c37d8fa48217056424880230bb6134c84490110c0e181460f849b18424fac29f40fd816e030c0628fdc818f030c91a856f0f4e205205ac2d105a630543758c1a8167008c0138021005e03f460680c7183e046c60780b30922128c250849b092a30ac6138c211846162c235921b1822176c2698c2505a20b1c1698181182a306460d816f0dd62eba059c0b30242309c0d88c2b0e2a057c07e8c0d016a042c60881ef0e5906c60638c1f036230542fa8121184e02cc0af80fd181a02d465c815c816706c460a80c7183e03f460680b5069602cc1ba8c2b0bea53a460d82c50596306460b949f1e6e308c3aa872b226a518c6108e6f183902ce07181b1182a048461380c7183e03f4606810b016603e4a468c2318321d6c16382c102c630ac60b87210bea07aa1bac1b1182a03f460680b502160b4c1668c1b182e07ec19e8fd4869706c460a8121184e046c60780fd181a02d4085858b184202141a5837518560b4c60d81fb1f710dd608d8c0f0242309c2c58c210ade06c460a80c7183e17d47e4434b81c6048461380fd181a042c05980f9291a308c60c875b02c61c6c3d6834a836330440d882c9182e020c05a82c31832523407e8c0d00b20b3c60d81fb1e823c94085801b0f4220540bb8079175d0d2e08d8c0f018e307c2b7858b24b230820d8c11b181e048c017801b0042009c0168265252e099a0afc021004e008c07380f901ca12ac6114121805a057c60a81b1059e048419982648243057c60a81b1059e03f460681fd018e)) (q (ReplayFast.packedGroup 6 0x5bc615801918320aac0828c230cce52348a8805f016617b43038c15055e0bf43b3876b1eae1f0412b82210446304c0238033076f0fcc1fc8c1d1842110c26642fd82de30ac00c8c1900ea30a43038c15055e0aac0828c230cce0972155c16f1856006460c84b722a2304402f802301ca0aac16882cd05a6305460b8c1b044e0bf42f682571eae1d9c7d08e7085fb30440b78c2b05a6306c0f882cd182e020c00c8c1900ea30a41688c1500b60aaca4682fd1846199c76487670ec63d5c3f58fcd092e0cf4138c271184d05be03a8c2902de17b42f885ef182a307c1db8c132272033c1d543b780ea30a40b785ef183e17c460a85ed076e033c11a8266876f01d4614816f0bda17bc60f85f1182a0eae73f90ff28950bf60828cda82df51b40b78c1f00ea30a44118c190206197c82d947482df05bc17e8c1901a201d4741905b0bcd0bf60b784af1842021460884b5184e07cc2548c230b9601d4614865f01f21244068863f05ae0acc33f8893099e416c88f416fa2a2008c1d58c1502de30640818f5482df0eac60a94a918220bf461383b7183607c41ec816f184612641f7416f820a01ec0bb816e87df01d4614866105ae18fc611867f112e224c77843b780ea30a433082d70c7e454460882cf1fae0994611867f0dee312424c83ee85fb01d4614866105ae454417e863f1822017c01184a503e60edc60d82cf01ca09940828c49184619fc1f7c89707ba3bc21dbc4a50db23b2432487ab0ec50eae03a8c2922a20bf460883ab184e07cc1f78c1b08323064a468661076e3b2220cc3ab184e0fbc60d86d922a20bf402f802302063f1c60b8f370eaa1e449db43ef894a01d461491511822008c80c8c19058a532a1d5c0751852454417e8c1100460eac06181f103da306c607946529150eae03a8c2922a20bf41d58c19291a198412e83b780b6454402f80b30ece1d8c7ab908304ae46d4610822118260fe402380328757454417e805f0046040c7e394cb182e0b1460d83351e6e1d443c6874d0f5a040c059802307de106478083ab076d106679b874d1e86089c1d3827687df02cc011874f07620eae6078373079615bc2c58c21093e0fbc22d43218c0606fa12ed48d28e106461578495086e17cca5087bd1e763d5c80940758ab2308c07c8c11032230340f78059083230649ed80751856097460f85f924463c9c00f8475184201e4613912f0b961ceca5a425d98220644606817f182206446068559184603e420c8c1927b612540f791e1064250ec90483c7085a00441998c1d0842416c2f680cf04d60972190c5591846304403a8c2b0f5e308404194be80eb106460c93db0ab2308c07c8c11032230340f780590932198c03a8c1f064230940c0933528990c8660f855918460c842d883aa80eb15646118419183230440c88c0d03de05fc1ee8075184e172c13a87430ed241ca20ccc112842156461180f9032230340f780590206106461584991d0639fc03d817f1826007c0d085b5183e533460a8339057a53cc91b45b58ab2308c20b83210dd910662ac8c231822008c00c86eb183e1ebc6104191832251b213ad48d2965064660880b3004606440f981f103da309c60d8c0f0a6614d460f87af184212c4a3e858b08d60f2c1c091968323008c0c88c1920ba040ca1084190dd609d46158c270a4612c42998c25294a2d7220ccc1118421ebc60f85270c8a309213ac5a70322306482e8c1d28421c9c25e80230dd630ac13a8527184a177c2208a0284eb125c2d381911832417460e81030e4e03e425e8c1f085a0fb420c87a31e761f6c3de85b509a21904321807b04ea06642ef88ee8dd712cc16394ca8c8b308425e81911832417460e848f223e534a0c8c72727b6304407c84bd0c8a307c1ee819102ee066403a8c270bbe125c60883dd02ee087439d93db05ae05b429b852f0dd61fac02d88e3182a4fdc1f046eb810602044728c17181e3d941f04191982203e425e85270a66309461385df0322125c42588471e0519163758c1d0c8a10d4612819923591c9e60885cb0b9a51a461346eb885a191660883dd05ae0fa44f54321882e19140cc8c0d06423cec3758c190e4e307438985ed21fe0eaa393d05b01a20eaa389c495085a3fd2375c49520ba040c74192cb183a304c199842d07da418c20d43218c8a06646068c110f5e3084046805d00461bac3898c192996040c74192cb21fe304c2f683210ef6306a389c73f1822066460681ef02ee125402e80f901660acc1ee94b51e8208642e580810392482c6134645892a414c03d80790ea63064067801d0f4a0acc33182670fba17b432243ab983e30443898c15075617d460991b51eae1d9c3934713904630a460887af1842023433182b300be125402e80f900461cb43b387691e761d4c0cc8c0d03de0f743898897257a21ca3a9c49500f646b403c80cf183a007421683ed04ce17b420d471b9822125425984b91842309c3d794b90b96528461445b1983e30542d88c1304461c6c61591b31eae1d9c396cc110e4f0f7483945b1855e017407c8491075630ac25984b91842309c04283f10b6252047a08f3b08311c6e15784b3184212e461385b1010a03e424894b7175e00eca408fb08e2b30ac2598c210972309c042805d01f2124411682331826305c15694810e261d74881464b9832199ca468267045a) (q (ReplayFast.packedGroup 6 0xbdc615865d0cee308c07c84390dc641ec8d98c1505e6304c01d816f0dea1bfc78687c11f66134461084b1184e172c60842f38c4644fa168c74128150a2601e803b07f5088e11186f51e1a209a111c019175e4874608416f8872528a07ac527181901de03b8c1500da30a407a810b185617d460f816f184619dc0c8c4a902bd05be0368c2901ea042c6158077182a17d460f85ed1e4e308424f808500ca0af400c8baf00ae02cc01180f903220b047e382f3096a0a646138c13044600eca408f411dde3d5c0b78254846b113c2e39035294506460368c2901ea042c6158077182a17d460f85ed1e4e18ca085c673261103d603b8c150bda01b461480f50ce619dc1748c2b18460af42fa8c1f00462ee400c8baf00ae031c79384b51842309c042825881eb01dc60a85ed00da30a407a902b05ee30ac16085f528b2307a07ac06d00ee305417380f518460a1c2f68019175e042c60f85f5087230ac0c88c13053239e40fcc4b30c690646111803b2046528a090c7490df9042e03685ed00ee305407a8c2300463c9c06384b5021612dc615410b984e3084249808500322ebc02b82bd04b1031e03280c701c903d62f68023036230ac2fa8c1f0952206c063c02b085501de2f6806d18520b0c89f914500ee308c33b82a705ed01de2f6806d1852451460b802300ee30ac161918901ea307c00c8baf075e309c258863480ef50fc815406d80322ebc011915100da17b403b8c1500c6182489f8c1301ea307c2f78c2b018e07e207ac2c300322ebc0c2834880ef01b48a880230be217cc6158c1f058e3fba036c06d00322ebc0328c1f087e23c4036806500c6018430a9423258a01b4032806300322ebc60f843f182a01844618c0c80db064461591510c2a00645d7802300da01dc60a860f057a03d47e380e5182e201416280831e6e306c3a88f571e221e343ed86f502423e540bb810b181a446c0fd833d2a061c7a090c019175e114c612851f2a0644b4613407780da064461591510c2a00645d780231eaa124403b8c1f284e048461184a7095653f46108c2705123ba460991bd04690aae0bb8174851300645d78085087e0b848de86e6824300645d7843f22a202cc07c823518263ba411686b9220e3074389803d0e561bfca514077858645440598023103610946118121006a3a3c1308076824300645d782c322a2008c40d8c2308a2197c09094a280db454400c8baf004601b460a8609058644fc60987f3046a307c40d81851845097676f8266846b00645d7803b20fa308425381f98c3e308a036c191185600645d78023057a03d47e38c17100a3cdc78886f500da307c251823480db00645d7948500322ebc394806c81eb0af48a88019175e008c07184910fe608d460f881b096a12bc6118c271842197c228947f01ea07e40ff8227181e306c60b8383224a088c6094235887e46ea0c8d15100322ebc01180c7058e308c07280f908a2124425b84b3183e30847d987a50e563bec37f823520fa00ec609913f0322305211ac02322a2031c6118019175e12cc61084b7183e3ecc39586ff0f4a3bec25c8c270922114407c8191182a1814036812580322ebc0598003007a00ec60e8c131dd208b48838333068604920c8c019175e02cc01192451f2a05be1998075a9b6304200cc02300be45440b78c2b046a17b40c8801918320b1c12e865301c90066a368191046a17b400c8c1f02de30ac03a8c2922a2017c0118495086e199c15582d101ca12cc38d8c210f7a0fc4a0f4191846a01d46148103183204146118019183e10dc24a85ed032230343938288832301d46148103183204146118019183e10dc24a82350bda0644144d4a10f7a3cec20f4191846a05bc6158191182a041461181031832039c2f68019183e01d46148c110b8a172c6138289055a0ac460b8c1b278648d417ec33f15910a260f78437092a01741448f0d0fd6003420d42898cce3e9a0c8c019183e01d46148105184610dc24a81031832039c11a85ed18220abc17e8190846b006460f80751852304411a8c150be60a240738103020a30646118191055e125421b82fd8e4e47649df42898032307c03a8c29046a30542f9816f18564544608805f00460a241558c19018e0b1c3758c2301ca308424a843709720fc4613841b1cfa3b9a155cc15003205bc615915100be008c15580e5095a16c461142ab80ea30a400c8c1f0be605bc6158c11059a0b4c60b8c1b1e6e3a6c76442898032307c03a8c29046a30542f9816f18564544608805f0046197412e8c190cce308c25680e505a6306c1ec83e113e9097600c8c1f02de30ac03a8c2922a2304402f8023018e0b1c37582fb1846039461083d301f2125421b84b907e2309c20d81f30b961e8c79d87410f7a087426581772422447a11ac16f1856304416893b5228a2d8489c86f7182e00746098e7f0106006460f805d00ea30a40738103020a306461182ad051212549a2401982de30ac15582fd04ba304c00c8c15046a2d8200cc075185205bc615801918320aac0828c230cce09746098c11076e1efc3b48ec918361ef47ab948d055e088c172825507a62d2212ec2fd00ea30a40b78c2b0032306415581051846199c0679139182a0abc1db87bf0ed209721dbc2fd00ea30a40b78c2b0032306415581051846199ca4684b7076e10aa17ec0751852) (ReplayFast.packedGroup 6 0x15c05a8007183e12a43b285ed1cee0a2c60e8c25007a149ca838eee800b02d40368077182a0abc00c8baf291a015c05980231e9e3c840028333067a3bbc1558c0c81eb1c2c60d40c7800e307c79385ed00ee008c0038c1f00ca3ca403682d71856031c16a8c1b07f2023425480b5182a0abca4680b31d2e53a4606852f046e00cc01a80c71836001c60f80b500da523403b8c15055e53a46068533184e1b640ff8527184a00645d780572a16229477740c7800e307c25480b500ca00645d7806d00ee3054a468023221a305c79385ed018e3cdca738c1d1e2200f437a938f08923094293851f181a07f461340b58046001c60f806501fa12440368077182a0abca468019175e03d405a82b71836443431840fd81fa309c0368077182a0abca468019175e03d405a82b71836001c60f806522a23a2a07ec06d00ee3054157948d00322ebc07a80b5056e306c0038c1f00ca008c24b84a5093a308c6158c2105a63ca205ac0f5181a001c60f806500da00645d780232a0630ac07e8c27092e12746118c211e5202d460840fd800e147c60f40f5800e307c0328019175e01b403b8c150166008c07a8175066614bc2938533184a309c24b84a5093a308c6158c21036245441fc8f2908a60b3460b8fcd1e221bd49c7906f006a30745c391051ced03d60038c1f00ca00645d7806d00ee3054a46802302ee149c2998c25184e125c252849d184630ac61081b122a23ca42298f951fbe0b3437a8c1b206e305a003c0f50186001a07ac077182a03d461180f900322ebc03682af000e52348dd843d184a500460840f98bea03f2003c0f900c2057c24d84a11842001c613415f81ea308c0368077182a0abca46815d03ee03f62f981b11855001e07a8c23095600645d780231e52001c21994c9291e138a003c0f5184601b403b8c15055e00645d7948d1aca30ac0d882cd0be6305c79b87551e221cac37a841d000e4e3a07cc06d00ee305400c837481eb105c0368077182a0abc00c8baf291a008ca4b85b10872125461580f5182e022c16680e500c2303465c883101f103d603b8c1500322ebc03694971856105c2d880f518360b4c07e8cb9181a40e4044947a821716040e040fd80ee3054041849500322ebc21c806d055e523407cc0571f8503d603b8c15044e125400c8baf087201b403b8c15055e03d412a87551e221bd49c78007209503d603b8335182901de03b82c9023d031e8c1822280ef018c011807718463ca461080f5018e307a07ac0771846018c01184a9097d031e03b8c2300c6008c0638c27095612fa063c077184601b400c8baf018e10fc0d88c2b29020acc1f8849b010a523400c8baf00ae3d0479d84210566523400c8baf00ae420c37a85ed2272304ca828f92818f01dc6118063018e06c408d8c2a818f0fc4036948d00322ebc011915101ca12b461585ef0cc23c8c07e87690fda1cac1e286210dfe522203bc06300da0b5c011807718524544072864b00322ebc614845100da199c25e82d7018e307c303867f140d031e2f68019175e11440368667104630ac25c84b3184e30847d98f3b0f7a53da03bc077183e031c2f685fb185603d400c8baf051205ba07ac019175e1bd4786949c818f01dc60f806d05ae00645d780232272304c01d816f0dfa1da4a5782670e2a462203bc06d291a00645d78601235214ac6098c270076125c03b8c2b1cf60acc331826d046a0ccc1708c251e4e3084042871d01e901de3008023096e031a036c019175e30640368c290216057c6118077182a0b0c300818480ef057c6118c190216019403b802301f2304c0c88c171e6e1d347a181ad03d6308404680e5058e0b146158c1b09321d1a0f5c0f91826064460b8c1900ee3cdc3a68f43035a057c611810b00ca01b4614802308ae124c3a38c1b058a039444885f90c6d06b611382b50106057c6118c19021600645d7805701c6124425a84b7184e30ac13982591f0d06460af8c231832042c032806d185200645d780231f8e06b42f084af0cba3074610803d088a46ba07cc15f18463064085806500ee008c07c86f51e2253848da8c17185612dc7e340f980322ebc01d80f929463e4c227818301ea30920afcc1900da30a433b8191021701b4614810b03d619dc0af4223890213920f5c10b183e01dc0118c23044630840f58c171f8e00645d78fb30e561bfc21c80f9109e3e520f5c26f0446308460f8c23021601b46148023057a30540f58636857b01dc00c8baf1f661e9477d8f368447308c0858023011a3d5460a8c1f00ee088c61594bf092a00645d7843901f20ad48dd41ad85823912092c2c123a1042e60f806d1852038c179812502163e7417d8c2b1846088c60a8623287d049603b806d00322ebc1e98125182a30441a48c23044630ac25c81ad184e0b443d14223857a088a1a4c019175e3044078849101c6037406b8057004606c47ec84a71dee30ac6138c2103e602147a08f3b2269088e00c8baf01f252520d6c019175e06c4259880d18450496179943f00da30a42fd8c2b0bfe0bcc1768077092200645d78125184603e40d68c27075e0d2460b8c1b27860d1460690671821049607180dd01ae008c7ec84a7184e3084092822286930afc0368077092230a400c8baf01f210e40d68c270db207fc45286e685e701b403b849101c630a400c8baf2056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6068c1b03f6001407380cb00322ebc0598333001630540068083010a002460b8c210466004c60e939d182630440be815b1dfe3e4a009c00d001200041998007181a07ec00280e700322ebc0098c19020e308c608844502fa45040354013801a020460780090666001c60681fb00322ebc0598023182205f41ec815b1ee61c840e4878f064100361998007181a07ec00280e700322ebc02b87eb1e821cec792800d000e30340fd800501ce00645d780570166008c6118107182230647c883d920da303ca638f52801b001c60681fb00322ebc199800d0e3a3062007c22d220d003600280e700322ebc02b8007181a07ec7a08f25066602cc0118c1102fa3e444768c0f06265314783400b800e09441a6400780322ebc608818d00263054007816d066600347888005000e30440838c2301ce00645d78057001620d47e686f9182e01b41e9807100ee306c0f882bb0eb21fac6158493238501de0b68c1107063b140f4895722ca2cd2038c013182a0034788800f06663f3460b8005000e44946099227224e306a036c013182a0034788800f06663f3460b816d0d7600140038c11020e308c0678019175e2454175806d06ae4f7c110851d04aa3094060807080db004c60a800f066600343c48c1106e60ee460d81f12719004e007816d066600343c48005000e304400c8baf09a60d141a186f718360f5c009837307620afc6158607226617ec60f851d1a16245a009c019175e00140038c11001e0d1460d85b7182e0f5c269826102da0d5c1758914801f001c0028019175e003c60a84d30d6e004a007c023016605d400c800f001a3c3400280071822041c61180e700322ebc0598439092a40249c98c2b184218b460b82b50e1e07cc2984013801a3c340028007020e308c0678019175e134c2f691a10a5e307c9fc9114801f069c2938c1e801b1bd4005c005000e30440838c2301ce00645d7800b184a149c60f8439031a3e52005c44f031e3e52003c00b183e149c6128c19000e30541578019175e0014073800f089e308c0068c1105161d040c785ed2381003e0058c1f0a4e00645d78c19000e30541b6873f001b002c60f8533184e149c6128c1900322ebc608818f03e6172413a400b9832001c60a82af00161bd47868f11001a003c07c825700261072007c01902120012006c00b0dea30640038c15055e00645d78439087a308c61280f90a460034613400b80322ebc60c8007182a0014073800b184e148c612843d2a163e52005c2af0942520400280e700322ebc02b815d01f2308c21c800e800f001407380c900322ebc0598023001605d435d8343000e1bd4a828fa4801f3f0c000816e800f003c60f8c190016008c0598175068a306c15883430d76001c2f6800d0d3614b461340078f1200645d78023016605d41a28c1b07aa0ac4199800501ce033c02b91391826001c6128523184e12841708ef3225e0ed460b8c210db218b4615400780322ebc1998193000d003e01180b3001605d41a186bb000a0344297904d0e2d002e00280cf02da002c60f852f0a6e4682005c16d02ee001407380cf00322ebc00586f51f264e5c609400b9e1a05b460c8019175e002c61384a1001e0acc1568c2b29aa305a007c005019e00342f6826a801b1284786800501ce00645d7805708420034a4087ea801700640599056800f044437b8c10800b001c60f800b000a12d4a414005800a308c0038c1f00ca00645d7806d00ee3054a468023001e306c8868c17016a17b479b8f110dea02242938c250326400a044c023000e307c032800f1836443460b80b5001630340fa8c0f0112538c07240b5801e306c00580051846001c60f8019175e01b405a8c0d03fa309c28f8c251cea0b7a05ac005184602d40038c1f00ee3054036948d00322ebc2938533184a309c22785c71e4e0db461087bd09960d2c88f400f8016001c60f81fb03fe09c2005c005184602d40038c1f00ca01b403b8c15055e00645d7948d004603d460b800f183a00f422280c71f621bd4042800b1e22308412a84af221a0cd460d400f81ea305c0458005184602d40038c1f00ca01b403b8c15055e00645d7948d00ae008c1f9800f1e82021461084af221a039460d82cd01f6001c60f8085184212bc73a400f81ea305c04580051846001c60f806500da008c007842b221a039460d82cd01f5003e7ab8019175e015c036948d016a01dc60a82af000e307c2578c21010a1c3439284b5184e44bc3b18005184612dc615866305ca0f4c07180f5182e008c07e8c1b079e42a4199837307060954607800f071a06ca07ec06d00ee3054157948d00322ebc02b8007183e12bc61084b5184e44bc3b18005184612dc6158663233d03d60028c23016a001c60f806d00ee30541578019175e523402b80230106089c8f4913b1e8217b43ae87dd0df2031c60e83f3207a10ac61580e30cc63bc413b864707a60e9c7fe8c1a818f00f422294a2800b02d40038c1f00ca01b403b8c15055e00645d7948d00ae008c25480050362454407282cd182e020c0638f4123d21be42f6906f04b5031e0028007183e0194254802322a2039416980f4800b001c60f8005290614cc8ed4005818e30840428007183e12a405a806500da01dc60a82af291a008c07e91e9000a1e2a07ec06d00ee3054157948d018e30840428019175e) (ReplayFast.packedGroup 6 0x27b41b389b688eb2a7c5b68367165111ce3e6832688df1014261845524ca019c8344143875a1fda09bc137028600ca22dc63b2649015e1cf8056883b128420f41818302513a20cc4372869105e24c879c806f041c01b40fb8d6e03ea1fdc19b1e8d0fc61438a7a87df065474f43c585da0a8a039c19500e50ede2ae93e8876b1adc9d543b180fe310a0e3c201038d0ebe080848a871b3a9c8ba43798c76358a1bbc69d1b550dd61cf90a286db0e3c593434b8d764d621a4c35d26990d1e3178635096e494a19ec0510f250c86101910c8217081408a81e302150bce34a923c816f02dca2e843d086a10bc5fd40b7816e0bcc224844118010bce712844f17f102de05b8e2684d70b3c135422189de206496887d7044215d2170d317031d0b7e377817c85ab18a42f142d183564552164d13f0bc90b1e395871282fb18e40be42bd84c208e215dc69f21550ade36e8ea90cd9094e1d0863b1039076e2af90e081d31af401240b7816e38ea034c62523a5015e09781da806f12b47c7401181d200dc03486f50e323c3403f805703fa12848ff8eef002205841298420856b1adc29f42ab83e607c44124297874202447308296823b047418e428b8c6a18bc144c2cd0cb509de0418f0a84eb0a0c11c427386060e4419340b386260ee4059425d86a20d4c167825c84e34d24195426d87720c4c85d40f982da3b9407c8b872641099636684da84b74bcc81d4259892a419a12bc5fb27690956414877f0fa215dc1bc425184a225cc1c7897084a30e641c98982847f019493b42378d3e437a11ad16b1a8d089e079921d07ba3e62112c3a5075a2c82111c4a708d5088623784731f6d07fe2199079272507e608c928c83ef0e5485a41f5822a07020f5c24900ef01dc2f441b38c26184431f86151cb906c69aa8b5716d106b631a82a70966469a0c9c3a51caa1bcc1ef419180620a141669218831f15247b64187833647ba0c2c281054d05f6263866882df2b4c8c18541237d057e176868082bb194480d41119c160cba084d3c1207503f627d84270a7d03ee213860a81f3014402381a281eb0c2c6e092a2818f031c661818b1799031e0bd8183177d030e34a869906a102dea2e8445180502d69b59261263502ce35a8ecf19620d42007c063001d02265e7818680ef10342098515168101d61d0863d08f901c61d0863d218101be31f863080db0a0431a403588c618d2011c24702960cba00cc6cf0d3e399a009c1152735003610181e880170b0c774822d227e0bdc95a8055000f3b44127400583f2196a001c007181a004ca8080130666003460a8007181a000c002800b1dd2304c11f94768017004c199800d182a00645d78003000a306408482b3055a002c6158c17183e06c472983770c2a18148df8c208027001c6068019175e30440be8003000a039c0598023006a306408482b3055a0ac40058c2b182e306c60f81b1087e3e5400986f51fd2303a01ac00d182a000c0038c0d000a032c0648019175e02cc269806f183600d460b823f0572304c6158ee9045a181419f806c806b01bc60d800d182a001c6068019175e30440be800501ce02cc01182330026303c7e880350076304c14c939880df00140838c23001a30540038c0d00322ebc608817d0006031406080e7057e1e7c61580690dea296c8eb400d800602cc01182bb056a306c60b800d181e004e1c18701225100360038c0d0672000c00280cb1dee308c00c8baf182205f4073900d1fa23a4c01e803b0df630746098f950bc21144614400b80060ac460d82ad182e0acc61582af182a03140608007181a001407380c900322ebc0598e5f067e0d1c0c18fa529b21bd2001c00b003201dc0028109001a30846088071183e001c6068baf0026305400186f50e323c4479385ed299e2052006c007181a006424f849d00dd000e6088013182a001c6068019175e05f403b8005021202240058071183e039c034800d0006307473b85ed23823a4c40a4013800e303400c8baf02fa01dc60c8089001601c460f800501ce033c0098c13045a46a48888c291856540c03a8c250ece114c7f24013800e303400c8baf02fa01dc60c8089000a039c06780231f261bd437e87570ed202d460b8fa10026306a05ac6fd0ed201dc60c8089001601c460f800501ce394c72f8601185630a433083c51d920f4c9a58c1a80ef002c0618007181a00140738019175e041c61180771d71022600580c3000e303400280e700322ebc19980890b663052044c00500322ebc03b8c23020e176c608407780e2307c00c8baf092e12646138c2b0c0e14aa03ac00501ce51bc1e24071800e303400c849509461284611806f985602dc613406d801e01bc60e400b800e303400c8baf0306001c6068cb90015004e1128f768017002c0098c1500e2001c606800501ce00645d780571dde000c01d8f1f18260ccc03640718166008c04180850102305c6108c0f0706161c1e54013800e303400280e700322ebc60881ef1fb9002e0038c0d000a039c00c8baf183607ec608817d0016477460a400b801600645d780130076304c036c22d000a01ae06782648027001c6068c1b03f600645d78057000a039c0098f32801b00645d7803d0019004e0058c1b000e303400c8baf0002002400686f50e32060c830400d800a039c00c8baf0166008c03a80688017)) (q (ReplayFast.packedGroup 6 0x3bc381871280bb011c73f80cf227208b403591eb01da05842f681050086178402e8d5d187a3534062c477008210b41f684090e25017602f80471cfe3d74064822d00d6024c07680c50336058402e8177020a039c02184a30302346461b8cc300fe074478385cd1a79060607684a3008e39fc06791391eba08b403591eb012603140cd85e1256a18940b0805d02ee039c74180430cc619b437383e10c8610b4618807f1a2a30c469c8661197d03160b0805d008e39fc0679139045a01ac35c810501ce034406680c91eba010c02f8c391abe356468d807f0946198c0d0860907ba060419f80c51fb6123c11a8d4b085a2c5c95e8b4a83031b9c69f824f03e20a1c78e4161808e08b4035816d1eb903b67418f5d01da34bc0cc8e0281db011c73f80cf2272017c7ae80c9045a01ac35c8177008605841438f7d01820c7c1858ed30a0206040ca819924fe33e464e8df101da36020c0cc33051a34a20b0c093008e39fc08280e71eba010c0b08d511aa6345c6198d4f0336198c66080eb07ba3c6c38341619eba05dc741804324ae06540cc8d9919f2327470b8db503a24cda049c0471eba08b403583331d06010c04982ad01820a1c0b082b30302495c0cc8e170562380a159c21b056632847208db720ee066c67e421b9c06364c640819b0dc505860238e7f00be0324116806b0a8a05840ac86fe8303354c1598d2e82c3151404980471cfe017c064822d00d618bc06286f30686354c15f8d3a818b08b4023806b1cfe033c89c86b91eba495c19f83fd0341024e04986310183017c023822d00d639fc06791390d7203247be830b0a023d7476980cd1bda030434d84f7070d03060238e7f045a01ac7be830b019e44e435c841b2731024e06280c1008e39fc06791391eba08b403591eb0bda05dc19981051d06010c1438093043606041588161057210746e1819b19be17840868db1058e056a20ec0431eba011c73f8105045a01ac19982870572033c89c86b90bda10740cd8e23067e106a20ec3330bc2107483b881f19320b1e1638722883b000c67a861f0e250ae67248dbf195e066c83b8d0882c30314060817706660584391872b083e46dc21a85e11c6906067048d9b057210d40c0421b8126011c73f80cf22723d74116806b23d603042f681770666041474182b30436107421a842f0bc237f210dc093008e3d74116806b050e0ccc7418043043619b60238e7f019208b402f85cd00d5086e15982bf18fa363c6fc907703363392049cf5d1d06024c15f82b3043619b492b81991bf119b60238e7f00be0324116806b1d0634ac2e6c33f0de5086e04982b3057e011c73f80cf22723d74116806b050e1ae47418545043634ac19f81a108370ff4317421b85660afc0608f5d02ee011c73f81051d06010c92b819518fa37dc6c78ce50b9a00fc0e8821a8127011c7ae822d00d63a0c049816d1a6d024e0238f5d045a01ac14380c50182010c158809302da19b40238e7f019e44e47ae80c9045a01ac35c85ed020a039c0218d5d187a350c21a833f27f6068430483fd07d60fdc6ab8235083641ac6a6409382ee06640cd8d1f187a331401f81d107ba024a336cd5f24ae388a15cce0d1916366c0cd907719d90ab61568e05057237a2156c2ad056637ca20ec66d02c10ece0fe83b308391c3e0f781fb1b411c3603f808518990ff6046869b07fa1822385ce2b08ee3282384c36113311c061ee93ca8c93126415986630c911bfe35d853f0d321bca37cce3b0cc6380a376c3ed0dd90f666758cef199a000c1ec81cd12c11bde6548d0320ee36ea379d1e527dd1bb602e84a31e791bae2c785a48dcf1ae4185835080330e5400c45018d3613fe28084ff0065132e4ae896d06c2258211ad16b046a30d423b8d5488371c143848f3b0f82106c2658d510b9a345a371d07719d1199e3338695946e27dc1b38e588187030c15a468b946e26ac16d89f88cff34c483b8c828cdb128ca7c4181a9f20602330c1d11e0d1336266828a8cbf48bca2285e88ca31ad42b4464b891a41fa323c06d09664262322c395072225fa321cb1d16be0d9c54b46378d9a1b4458a463384fe18c2310c28105490eaea66860100620eac06782668c3f1c0c82a438184060e04586406b80d639fa307c3391a81182602f804527e9043e27c853c81db00fc076828d021d181610383e51ef504c61038174821f043c0e781308bff17fc0f4460383d2165c89045ff8b2e071a08cc69b065a046488345ef81060ab47a045db820e13a22e3c08300fe31d22dbc639102d16d613f82388b6718ac2f245b18d5616a475f454f8422152c39941f78b6207dc2a78aa48b6324bc4998547126107de2aa854b1521015e3c087850f8e1cdc3eb915d00ae172498e401989de06ac3688019215617240fb458b9d6a42ba24ec49d101115de55d8b048aeb15248ae45598d7a48aa298c4c91b5914aea78850689b70ebc15444d385a60f32268c26f0c61133e017801f02a9133632c862e897f06ac277918d061112de09787d289571504533853e893f03545c3849e894b3a9ca22449f8d763be4918449d8f8a457224dc49b27fe04ac0948aa88937254c485812f1269125e108892c89270e9c36688170dbe3d34345836c8923343c3f1869f080a130c2a382370baa07448be448b8d3e1a844dc448193ee248c1b289c088fb) (ReplayFast.packedGroup 6 0x223430d8ed91012203c3e287a90aea11bc441859510f5005e00b93870b3a159a00bc1fd00c2017c0108017051a03740ce859702a90a3693e8862846b226c419836910c506062d38180843f1a9435488ce84370fa407742198ac24c120fec55d2405037606e80d90b8606020f8d0f907c907be032806123e9066e1ca84be833315bc23541958d9e20720c0c06500c6018417990c881df0604031806101de0bcc56840ef90e226cc077889a8303018403180ef115a379418986bb06a50586030805f20d103be031806101de0bcc4bd8de481df21a406d80d9079e03bc43880dd0c522ac444a865b11460ea4031888d0c82374469040ef81b603641e7806500c6018443b8869021a03bc0b0843f1b9634ea0b0c06300c2017c5f28339178d0436032806300c2017c0868337066a2f0c21f8d2282b733fc5e4815982fe2f62086c06300c20cdc19a8d2681df018c030860f1b9d03060608c09270638f2049c55d012503b60a290d081d73a0c0ce40c58d2e1a643089339284d024e0a2918b22a205141988ebb0d32145c02a831101264f42061c62f0c6a0b349ef40c1a3da10646024097812e2bfc2638b00812f130c2648b0681270c3c75d405d873e0172035c63922d90166978926c808f08b42f2403f80be011c1168e7f00d6032401f83ab0bc60fcc9f7403f845a011c0358e7f019e44e435c80c900be01642fd803f061604642f1403f808e39fc02c80cf227217ec116806b23a600fa02ed381025e11ca01fc05f008e08b40358e7f0192033c89c80591d0617ec2f1805d0d7200fc0499049067e0f8404ac9eb136a0d9c504409380be011c116806b1cfe0324067913900b217ec2f1840b27dd00fe74183e900be011c116806b1cfe0324067913900b23a0c2fd85e300ba093c0218621007d01762068afa807f08b40218e83008e39fc08280cf2272016412785fb0bc6193402f806b1eba032435c816d08020a1c0498333012a00fc02e8cad1ab641dc6de405d850e0ccc02e867f07ba030202ec22d1b2a1a5406086650c3a0f6c1ea8a1d25a2368402e8a24807f011c12782871eba0ccc73f80e7019a033c74180430186031468e8c67007e03ac04b87051e4a46641e68da681d711b423890e51b71030e023824f050e3d740bb83331cfe039c0648e830086017c06180c5886e199c10d8d2e81870ccc06184c909861bcc5c3840b08e9030e061810d20ee1c0464440c39a6a30ec1ee81d1043e03aa060c6950c3a27e204ac095035208b40218e83008e39fc08280cf227201642fd85e300be01ac7ae80c901a205b42f680cd0dfe1bcc099819b0ac21a6419f939d03d22c6c2e1856f018603041ec8cd8818733ec7e48d00818307a421b8d672551025611680471cfe0414067913900b217ec2f1806b1eba032435c80d102da03340608699067e030c2b090c90336170c2c080948183017c7ed91070d36182409180959996334421b8ccc8127017c023822d00d639fc06485451eba05b437f4059845a011c0358e7f0192017c02c854502c21bfa02ec33f0a01016604980471cfe3d7408280e71d06010c02e8059018a03b404a819b193a380c6da8e4100fe07bc1ee86f909323c74143828d018237c204ac0ed018a01740238043045a01ac7ae8e831cfe033c89c91eb0bc2024c0bb8333020a039c95a809518be3284640800303de4f3c331810d112e3c7a04ac0ed018a017404980471cfe017c7ae80c9045a01ac0bb833301ce01fc04a8cd71b6e043424c8f1f03f617346cf409581da031402e8059008e010c116806b1eba3a0c73f80cf227247ac2f0809302ee0ccc07381ef012a33f46788ce9093211dc0208f19050e0a340608ce2812b07bc03f810d012a3c7c24c870a81db031402e80471cfe3d74116806b0666041474180431c02326c71d8db3033633dc83b8287051a03046f740c5808e39fc06791391eba08b403591eb0086039c08283330126178402e80c501da17b40778c9518c632bc00183ed0946207c391872b084103be0238e7f019e44e402f8f5d019208b403591eb0086039c08283330126178402e80c501da05dc03f80ef19b236fc08684a31e3e173438740ef80fe3d740bb822d008e01ac1998e7f020a039c74181ef01de382467584a3289103be03f8f5d02ee08b4023806b066639fc08280e700860f1c25182b9050e0a340608df481db05dc0cd8e491b7632a4251807f078d031624a805d00b2024c0238e7f019e44e47ae822d00d647ac2f681770666039c7418043047603b406280ef085a1c4c1d987a30f4a3cec74987410ed21f743de8159033632cc6328b9d173e0f74331841703de086417185ef00e1056630a85ed02ee0ccc0018625256a043440f815b18d207ec3318649104a2d7a077c0c5045a010c023806b1eba3a0c73f80e7019e44e42f6809300ba03b40bb83331932317433192b5112e0562062c22d008e01ac7ae8e7f01ce033c89c85ed0126017424a80c90d7205dc199807f018a03bc0cd815919aa043478f81fb03fa36746d7851927f5056624a83c681df056402f86fe81db03b40cd8e0d1b2e32146ff81ef00fe10b437640ed82ee0ccc076800318b231fc163881e81db125403f80c51b22339c0f7944880bb011c73f80cf22723d74116806b23d617b40828e83008603b40b0805d1a2230bc6988d33033632ec2f081d11a5a))) (q (q (ReplayFast.packedGroup 6 0xc9c3b687710ede396c3e591310a1a2d945bd819516e105260a4834ba2a20bbe171903a8293199430a85e3263e05220fec3692881002e20981fc800f001c2cc80070c2a002c1dd859b21420d2c34082ef0cca092c09285811d4e0d561d986348697001c00586bd004a18542cd90a122a2137c1a5867b06aa09247968581094a05742ee8b0886ab136c2f5434b800e137c00590a10cea1994092863084c7137c26b90388017185400386bd004a098c0b6800b06aa19fc1b48a8284c7001c8a886150016179417186150755002e30a85b90c2a098c35d85fd22a2136426f90bf00160394213834a8aef45145b086308a5f193c8d2425d82e2097228cc3c10a31098e35c865504c61832287c16506a600fc26ec117034511d635d9362883708545aa436b8c7a290a005c5e3202e1792003c00700160dac20d847509b9134e10184d289bb001c0058a98854b4abc152441b8016001c1b586bd0016001c012861502da137418b83130616179432f841b1676449c796819c883700fc0ce4007a2a218540039353083640ec768813b0435106e00390a10c2a179498f9184801f13cc34d40078836003c35e80252142160498c8ea70cca01540a780068837185400590a10835135628785e28837096c34a84dc86d70d541b58aa286ab245c30d8920801f194c00791510cca0b8ca15400f8ca61af4336800b004a15dc2cf86150cfe054435e935b0d76454485083ab02e605c43328f5d263e1604200841b001e3a34564835509da14bc93f83a3077e135434091610fea0a7c3e28ccf0a0e26221d5c6bb07561a5698f85e48cff1aec1858bdf02e20eaa336c6530d7a18542b6840f881e178a333c1350435199630a85e487570d4c1d583508cc344fc1f14653a2a2160420584110572002c30a84dda626011e0238a5c89ab137426a80e48b0318542f14577959e282a1d5c047261d002e35e92b5254601548a886150b0215dc30a86b9256a4a8c02a915102da002c9a984f30aba42c41d582b92676082c85d400b82da1af42c0861500164ad49518055004a105485f83b5084e4a6c131803f056a2c6c56190c70c9312940ce41498d72454430a81488c871ae48a8861502662bc4007861080174ad49518055004a454430a8581001615de0af82fda6a613cc1fe415f8d72105485f856d076a03ec21385770a71002e95a92a300aa1ae48a88615083a098401f800b26a65064019400ba5461ae48a892b500aa185420e85fd082a42fc21390cb05fa1a040af82f11d0e002a17ec9490c160bf42e14581a2a24ad4951805508160ae430a86b902934414099800f02920d4a15dc39f025e0aea128c2510b020e541d08a528c3f13cc2a1460f834206940228e728c17233427145ef8bde0e741c8899a8c130f041f245fd8ca610a430545ef93620e4c4cb45cd819a03442e145b98c9a19e20fec1fd07f914660b4834c8297052c28c419fa0b6067a2c0c39b04a115de30382b502e60d0c5648f60829314bc0a44575822a07122b3c31307724a0495942978c7a0a5a28cc13b0065145e18b9360832b18e40ca45018c724cf227fc2b9084113d64f58361139512fe7628115029d03be0778b468947131c8bf4255872a0eb49b485a903560952087c5b9021d127e9e1934e88df195c32c80e4844b11bc562846f044a2bca237c577074a2aec56b416188de058453e4499a09a17f20c0c9eb030226d224ac7cf0af511de4e58363122d11d60a28ed088e706d41ec447186b6272a237c391073a2952150c2fb054111b6103854281ff0a8c15380ff05f510fe94989ea815b03fc0564017802e1bfa21bc01709fd108600b86f280b3005c02c433d802e0cf208cc017023104de00b8136883f005c24f4347802e0d1a07cc01701f10c8600b832083d7005c0f540f5802e03d2088c017022107e600b81f880ef005c03b441d802e4eba0aec01702b9106e00b91068833005c9ce4417802e48c2204c01728090ff600b929687db005c93643db802e4c021ecc01726ed0f1e00b93ac836f005c0db43b3802e3f8a1d5c01715f10be600b90d685c7005c70f42cd802e4082163c0171c150afe00b93468573005c5c342b3802e4af2158c01725e90ab600b8fc6851b005c8864235802e3a2a10fc0171d5d086e00b8e6a8433005c73640e5802e0392019c017006507f600b84f483df0d7c4e5418186ca245a096c4ef025a11cc969416187260e44521410d835635b485b830881df2d445a740af815e45cc02685e881bb24ec07f82f881b71b3450540d9824e3b12065c26f00dd0196401817c80c71b3c734406184c2399202fd2830c3a4474035401781b203bc00b806100be3ed474881f10435018600b91c500be092400b80ef01b6032c314916680bf017c8e6801722ca005c0c087e080bf3b3400b40218866375200bc0171066226c11a8363239621a200bc21903fa21fc43b88890042226c00b86150a92017c36088090f8a203c3d4806108de21ec9c3812722ba1654441405fa396087a010d2d51112226c2a480170c2a0194031806100be0674093802109da150c2d388a3104a0e8c1a6828c8043005c30a889b0a9214243e588112302228a00bc89b260a21dc0b08545002e472c032806310d20434010832b284607bc44685a70c36209445140218aba086c00b856110fe22242a280db0196018412482f723aa) (ReplayFast.packedGroup 6 0x50a410180e103ea00dc0ae84ba83eb0fa410180e121f23b14174875100a20c340fa84b107f204d43bd82f1055a178a1fcc56d0e8e14ea075c331065a0f9410580eb0ada4ea2101c3e508a60fa417482f105da50a407281f5059a082c101879d27d60fe43e08e9727ad114e1f482e905e250a407281f507ca082c10184530f3b50742d2445385da0ba4a1482f101ca4fac373869706560b3489286310ce61e7a0fac3e928520ba4049845301c20f9487c87511d8a01447f8879d0846164c32981f51d491e763ef879d0fc312e431747df89621e72229c3e909e60bc4176942905d2039422983311d8a0cb489286970dce1f0431a47658eca08fa3e0d1831e4d114e22983e48f3b144429d445387d20bb417482f128520394166879d08a62b4c31a842b00620d5a3cec5930a82114e2888694806f0fa41788677006e25241f290f91d8a114c04981350f39114e4a48ff108a614442b64453a00e2e0429d42c385864682226c3f31fee10ac33c844781c6034417b44438fea40143e0844308a6111c2268bfa8ebb4afc8ce91f10eb91ebe3ef87af0866111470a47df9c222fc421c8e0e8fbb248c49289270c2e24823e6c2450fb50736504896d0397359c5d984330396000c3e681cd19911f6e410879900651f3e793903d0c5d1f3666a843319ad043648789a5134625644cc84d9021a266a3e0c4430f8211242208c088f832ffc2278e328e8711143a147bf8f7e130c2648a108f7f28ac2628a0e8c3f1a5c3828427246a187a2abc557124a154c48f45578aae15545164751a0763a441e84483861a0bf2225c4a90ea1110e241844b08861114605444b980e112c72347bd96be2d342638b5a8f7718a4012464d8c9a127c8c147b1928e24fc26389428f5f2fcc2168bf48f431e844aa84c512991e9e9e182570c6111de23b8a088ecf35143b387a68eab1d5451b46618ffe19823d5c29f07d105668fd87ab02b11eb674882fc8f5705fc3d3d1f917951e9606480d505ed1e8e31593f08f43130c264894e86ab0d542f4479f8bc62c642438af68f3b18c4045871f08b11c2e33983570c610ab63398631011608bc15683c708ca18ba11ec70b0bd10486090823c8f274dd42f1479181b6258c4ff899f13fa1a7c14b478f816e245a241ce391c5e11445fe41e78906079a3c4c78906720cd469f4789a1ee37322c2c5850d3519568ab87888043008432a478d849209c23bfc33102820cac1878e9120761dfa3c5c4e1229a1c7a3c4c331008a4f3473f477f8bd2102c8a483c68ef7091420c46558caa2faa00cc69f003119565f3842d17d1008601084450872374a010c0211bb1030632a80c08edb05fc19c8bd48ed7060c3b38d4482b305646a24767888a10cc6a7476580a60154198474989921d223aed19d23cd1d6e7af8f5d06611d6607180d122cd1d5e7748f6f0656465419847558c3228ca3a9c4c316d91d462ed83e88e9b038c7a54749a66619ba3a3c32b065a01447424743886635fa39fd1cf04921c2e385833085fb0fa41f290f9058a0bf2087c6bb0ac205b4087473b8572461239bc6bd01311cce0458087054d1cb68b88249022205048e7840b0e3904461249315049245c492f81108e570924394c32b0e4f0c4418785e9081610440194725808641741544723871650e40fa471f88ea086c2f24397872e0e64494471d858e0caa38dc56d20651c6620682c684b329348ae8a4e81e303c412c403b80764872386c0810e190b862a482e0835b06b4318441d8d76107238bc30b17bd1c5634e92e483ff00f40ff4193871e064a07bc0f729851c4e18593128e1f23a41d841eba2e207aa1edd2f707b50be617c86e28e17014c80e47058d6e1c141634707861a50ba382c4270c25136626c895f0742266a381d2fd073a0e5c4ce47018422175237fc1a70226069237cc8af12f1143e287896107322562376c6ed0de70e7c1ce89588ddb256c1d089968dcf18141f2820b0a851b8e1958331028e0b1a35fcafd14b2298a34ac20b040e14ea1f8c93d07e228fc520467f965a27ea152c2a5054519d633a8399072e291a33aca5f073a2a2a336c40d061e052a32ace2923be2fe42218c0086c719545a183631391195657a89148c87190c1ae83631221194e163814b0659190e68289ae8c23393c4fb460d8802179a2fec35d139517ae9078aae8b73024409780028b031a34283450f87420e6c4ce44db96ea1b7226cc3950726256223ac40b0bc506568a28194868b045c0a7414989fa11d2005c40d001504661f98016800f05242cc8006800b00143184007800e057c30a85e30d720d1481d82450616454408c4345800e057c00392fb09b2199430a85e300aa1ae426d841507e6184401f800725f605242878b3107ca0d140ce450f8b3a129226dc59b029113661b49303122d0eae2b093b28293001c0a4815e81bf037c17ec0cd05ed065613382c30545057e0af86bd1655057e30e861b146105260a486150bca092c8a882fd029218542f2824b0bc60eec35e9151032a057c17fc40b09fd065635f816d029218542f2824b07761ae48a88195002e109c01982b90a1d065630a81490bca1ae48a8824b083a00fc0b685e3080208ec9f883bb0266190c01984190d320bfc189833f08160fcc07d90cb0c7e169c31a9125033a001c97d8127099e0f842cb819507220e5c4ee41958d3a)) (q (ReplayFast.packedGroup 6 0x39343de41cb87420e644c341979c362fdc21c8e1682bf057c0c6817f178d057e689818317ad043618682c7032204320acd3651fe60e1a0a7cbf70866385a09dc5fb0c6104c66c78da90cc63682086c011058d03ae142800481271a5c34c820b08d900a626390e8804f11741ff400f8caa00a4007802702ae0092013c02920760924014903b004e0b8a014c00f0b3a003c0498249239e45c410c8b391d220cc419586e307e61a5c0144093801e024c062d2c10049024ea14800f05f2007c01782190b420bf4763830d0f321a6c359856d08ee18ac3c5871f088500a61f28ff30a86082c060400f8052003c2cc83ab0d760312014c3e9012650a417882e9001e0f940148561034a098c81c85bb0bbd00a600780930b2200a41268ee905da50a42cc83e50b360ba48b280eb021a0cb43e6814f26ea00bc09d90f9057e1f3c23b80210ece0ce4098891282770cb4126800f0b32053c01783e501c20ef423591250c6904c63b58158821b0bb400794290b3203ac2c8821907ca0e8c8b28697061a0ca487c88490b7a1b9c9d487650a8a178c30a810d09b2249c4928109923218f41bb40eb8e8e181418881748053003c04982ed285216641f282e91d220cc419587510e9a1a6434b86050b7a4ea42b0901d003e4a8c0144093812609241f480eb1d8a0bf2075c0932852003c194805107ca0b1417b85990b3608643e680eb0ac20694109922c81d74594315879281270fa400787ad06560b9c1f285990e7e473c8b885610eca1a543a8400f801e3b343598ee10126031676881090689024e00792c1012503060f883e88127003c7668ee10e7e50a410c86b309061a6a008c4610c69003e008903b0492003a01bd1510fb5003e00881091da240ec01b86bb06164bcc0078344806f004481d803707ca0ee41df9123230500de008830b021240ec3e680278f4a0fa2008c3e90182009c008942901263c9c01b8331065a0a7c3b280eb091d00de04980c105da004401392d9006e0314075c67708ea411a062cf27091e17842264037804e50a401b409381820bb4a148027012610a410f860501d60304a1486b702621adc17682e91d220cac34c93df2305030601380110182112c0628f2702760fcc21582490eb104ee3d5848e818b18aca14832b0eca178a060d429004e109c0fa8027018200de19587650bd1009e1f49429004e0314762832d0d321a5c01b82ed0dce087a062c093004e00442ca942905da031409d81350b2a0bb40628051048a0f1c38f8673243104ee194856d07f20f9434a93ed043d04c619482190d350316748833106561a6434b83110e36017c1f286e70261009ea1480c50c560044013813b0659009e0499429018a057c31580110e3e092409a81130ada4d6c23b87f5032e02240134197888e176a0afd429018a18ac008832b02770c4438f41318e9a170a062c093002204c4062832d0183014412280c0818b00440498131062203142f0821b08c22c8a098c6b706561a64188877f0e35030619481f924f1024e2cf8010804f0f841d187dc80230d2c00886b321ba3b84013851b0a3e3adc793869b0b4a163c1c083e4804f0044013809307d23b84766873f0d661b147708ecd0f4a093410c85e10d360c4416385a5164615fc2a1860502e9024e0088ecd1dc208f202fc1970a8500461f480270126017c00883311d8a0cb4892831128b2449411d824901821dec31a40c18c560b5c27080c10f2100461f4805f004e18ac04982d709c216cc11d805106520044098813502762bc42218790827709048d5904d0a4a14dc0d24131829e1cfc01784470855004614f83290476492c16b813104921e9410c869b0f2205dc31584e10fea14a4290862b09c21efc0af8010826313842b69375016e11da02fc09307d2009c35b813106620cb434c8311061e114c02f80c515aa069a02fc331065a1a6435b8311061e114c14f8ee904760b5c2f0824d04921e94382863f0bf240ac066905f034e15143c881cb039a25744b2896b0d52017a098c3e9004e04c40288329048a09243d287da8263024c19581310bce080c9b7413186563a440498131028204ec2139149058d04ee1f4802701261adc1958699058604c40a08615061e3a4408b82d70c2604ec9b783b3005607ac175846f02d6150c29f85a70b82151415689df1396258c5018a0b04aa2802156c6130c7e12bc72e8a37145a0ab450944af947228bc50a82ad8c721d220f5c3570c6904ee0a0832b061e1a6474886b7022e473c15683e482634dd42f44093804e024c315813106623b141969149062203d2098c027012618ac1f4813b27e21e9409883290cda179a098c62b27e21e9407a832a81270fa40498757004e12bc1968331012607ac12687a50b2604c41f244af8e0e12bc194942e895f0cac18784af084e45240a544af82761adc04984f32066144c2f4415f82be1d52229c56d2066109c1269429006500466ef8c09195a356c71e80111c950ab635b93d706a9065e0cb853882630b1c18881310c3d096e7fd83e08407109c06240f5a6a6086a013d2c1004d00de3a683e480530bb410f842b0dcd009e01b8ed102120c2c35d82032092009c1a280f504b5009e01480270e2e4ad438942038616461201bc03707c907d6198832d0622086a01bc20301c20fa41789429006e12bc1a34037840607d43f083e905e2) (q (ReplayFast.packedGroup 6 0x169417586bd0c560b841f242f789c2212421786f71ab10b861e0828d08de096e233862e815f17a42f280e90d7a02bc012862b0d72096c2238597040646941dc924f0bf618ba12dc0e90bca1af405780250bd2096c950820284b7165c05742598bca09641f0825b1d5a04f41aa425b8bca09642f483e1034e3ab4024835484b31ae418983b92566493c34d85fb0b1a18ba057c5e504b2188c05785e901da12947539319016a03a433286bd25c216941f4893b05ee41741ab83e5019a18d431883a3037e50cc2c1863f08622c6c79c87f9034e333c424890c84b3179435e862b0bd24c6405a80e90b4a0fa4339870b0c5e161c959423f8626161495940b58b3202d42a2859d0bd203b41f4905d094a069c9b581d18aa2153448b40b58b3207442f4859d07d20bac2f2905d0b2203a48a890a107f2100407686650d7a129431586b903660f941e0846f0c264fec7df84ed033a02d20e8c0e90d7a074497085e90bca164410141d18bca4d440e842038c564c642ed86570cb24694142863483a30fa4970870a81d307442d08203047e074407686650bd20f0c074859d08021cdc12c89d30bce27344e389cf0c721b441c882e084b3167412d423f83a2168410183c50e6e080c11f86a513b508fe33280ed0d7a07441e28025040608fc22585e90802096c360880907421f141bb859706460e7412c425b94ee0dac8c08a78840707442d0866501da0f1435e81d1004a0d7412d85e908021aa436085970405112e53b8aef14a20e741bb43c58b3a07421d0cae902962b7a1b5ca73029629d211fc66f095d080e40487c5155a187c0a5820281d303a40e842038bd62a9a0a5c80f0dde20243da814a83a3112c10189cf03a2112c101851f01da19942f484a5047e45cc1b5895d139a16e44cc436b94e625dc5388a3d0a9a0e8431e86528407074422580ed06ba26e44ad851f0cca17a411f89b50406265c2a6860484f70dac547425b81da156211fc2ed07f244f41e2827b04b641fa0e8c0ed0bce17a422580ed0cca074411f89cd12ba18e41cf89cf1396153432a423f8cca03b422585e9135e074620086a906ba26e44ad89b70c7208fc3368549098e1b0440488110f6a1f143f4847f0a1a0744a16423f9372100411f89b510124a22337c63b0c72292a30fca9b241e2a7211fc7c5137226d44ad854d0b2208fa225c51f0c3e42842cc861f01da17dc336844b13ae26bc4e6895d139618e41cf871513b5112e2f4840101da1994354835d0d8226d44db89c10f7e202440786390f6a1bbc23f844b0cdd19b696389bc8c3f1664076861f0bef4a441ae85f68c3f199430f835d0de627344cc863d0cab0ddc4ed461f81da265c07686650406187a329c37714f1187e4ad860587420ddc4e245f793a6154c4e545e793ae0d744e045818da227a228fc0ed260d120e14081ac889b09fc31986350cae11aa1fcd415009e061212fc3f50c5d08fe90793811375080e4db863d132d07ae2c0874482971fbc08d817c81db003c81d80ec81ff451412f80fe81db052c07641b38bf21504317414b96720d8a076c20322e20cac18585e9057e052c076840b0899052e007823e81db0cac185820322e217a415f80ed001e1004951830d0cca0cc40938da50c5e18fc33f86bd03d61fe2076c203239e003c101814b207603b40d9823f89064cfa0d9c33100a6080c2f283f9029645c43d3851f0d321a5c11f867f0366169c02f451f826a014c2f291710b6a147c1d98fdb0bee18ba0a5c2030662014c8b8873f217a11240a543f984061af43d142039d22080a13ac26104e9080e2f483f9040505a613082bd258a2c7c0b490a8840740ec101432f8ce6503a128c6711cde18ba101ce91001e454412885e90802064422690bd0cca19fc99f84f5065e1a942a68127040511de7ff872084a3003c2f380770bca185412886a50d9a4cfc23b846d1eda120e2a684f488ef2dd499f85e50c2a13d42a687f90c7e18c42f4935108ee176c06780e30b22120a2f3c00f0cfd176e318862f050a038c8d242a18eba19c405b408b8116021c06480d5054117062ae90c28acb25b45098091135514861b18f668a3f04d40a080328a2711d417c44d984de12ee22b8634895f294431e8ada8047008c19582410ca511b623689a90c7a2842247c7091339120e271929c88ef448c9a8828488831104532863914d90196032942c88db18ec31c89a088bb1594767445385021c8a226c2c7082217a2225c2d7253d07c60f88032889309fc0fa44418c7a18ec5b64437806607e4089853c885f1e843d8414b881a052a1fcd15105f20cac1fa83f70d2e030a1d5c15d0c6107c621b81f0870f18c40458acb00650e0656190c4869712e4145430f898e36b2105c6cd0d9e2e120e5c1cb14c2072c1054207a6ca43bc103838682173e1408590ee85e30e14a1c83ce85d33c9c7fb862e85873c9c3e7803124990ab61568bbd031a334a156c18b03122f5a0bdc17b031205fc65e417b99a605ec689414f85860ab40a742c39c1e2fc421e8e12857f104c38c42ad889210bc5f9426398aa098c70884351c1d098e21784411c2908f607188be844b13ec96741918322004210fc0cf01a2196a109c6cd1f89082e1cd897483e311a41ff41eb955607ac11281f115d6080e8f186c083eb504c15141f1955615340f5cae3158e0e9c1d48abc839b) (ReplayFast.packedGroup 6 0x26f44d3839d000e28bc1bb85450a9a03e450c90bd00a5015607581190e06015471f863b0e2a3ac202ac0eb02321974381868b135618ec4e186a113f21324148865906f243a431f861500c203ec09985e30bca015401941198232154c00384c90cba06e431d846d135a13ac2d48595134906e608c800707a609640dc8715263609b42c0859303e5096608c82590b3e00ac1db931b0e2a1684376425988ce154c00383d303e617bc189826d0b0a4c6c9b5839d23023b544dd41f38aa61a74264871521d21d148ad92751f6e3db498d89c5114a22844d68a1f05b20b743f193b903e61a240bb87eb0576468a0dcc5ef03721bb208cc0eb138626ac31d839d0d4213241b28a3b023228742a38fb70b5228942ca8a130922165c4b6411993560e7431d8a3b06ca197408c80df0b26096208cc6a1103a1dbc1df8a3325ae279c2ab892524ea0624139823b02310a462648701167e29ac5c682db0d9a0de436b90e90c7e1d8430a86310bca09bc1484701899218641df8b4514de0b6c87486598c6e082c1898ac8877f13241df40eb9d9a03aa2bbc5a9090f173c879927287e3190438840eb81d61ad47708f450c8a07dc24581570902060426483030c76195436686b507e22b2433785a90e063eda1f8c3030d320c4c06183f1091612040c084c90c7619543668fb70b5219bc2ca90e50c2a16d4329422d845a15da1dfc6190b6907de0c081f70a8e1962075c06901d504ee6f6813a81d7055c07592e107ca0efc891800481d7055c35a80b30eb20f941df900101d613e49eb863081d717a4145848701d51bde205841105711bce4fc839b12d9037e06f93a28acf057433c43b996ee04bc4c8429b87720a6c35c85668dcf451c96d46e3825e2872354c6b9230637b4a1e43658d9a28ea181c90f132e0d944ce412d860604b233ac9ed12320d944db466f923a27c41b289ba8ccb24244ad836512c1196e32c89b88ca7194c4fa465993de0d9448d4657872208da32acdfb13f5194e4908365137d191648f89bd06ca27ca2c0c6cd0b01187e1e081730699184e28e8f388c0b0e3c1c88a8c8bff06ac9c245fb862e47ca2fcc3710eea3c52075c65b0c5e11ac01880ea88b71fec22d45eb8c8a29fc1cf89848b9b2aa41c88b0a8b7316e4524839314fd16e61ce839114ad16d6366864122b5161e5998b730b0e2d4a2c6c4630185161e298898c839b07345c4875316bd16164cb8369121d160e18a855984c229722a8c3671382395c4cb43b7a1620edc25a855d24662cec01f93b28a9303941ec93a68a5f18fc2fc8f61259a1fe215ec92306d22702119c2bd062a08cc2da438182e20e04935451fa8062c3a1a5c34b0c5d14162308032899b3a34019445f8b863d8422f42b381a20aca257c3bd22a20b340ae845e893b13243804493a7ca046c8bb447d88c601b204fc281212a191c04f82cc88f30a0484c865905e111ce4e6836113d90416186828121720414a1c802f0381119e36686cf144d113600f8104889712748c04409936e0d744e640af815e0fa20a4c02f02910f1631c916886af0e3c2494355819210221a0c0e3099909d623e8a1280af04bc02b40e9a2a24fb41ec4087a42a0614931808701d2191c16641eba82a007c2c9810580da191c23540e9850201b41c49099096611ca035c64100d5022e0828c968017014c1aa92a30056022c2f480e9001603a4029802b01da1af4758928f12ae17a42008665240a15348c0816d10121c943e290690a19002e2068593089a002a0b4c16d27ce43242b085cc805703b402980e906aa00ac1e286bd12ae07ac2f48413081a002c15c816907f907ae074805306aa00ac07683c5062617a413a800a823345442f4800b062a4612015c05301da1af4015895680932b2427c8340805703a40298355254603b433285e900921004902847d08da1af475881eb230200ac33a814b148901261ab802ba63215840b693b3034201249b7802b02310d5635e8355004a16ca223c6ef086103fe07f8194886301ac08d847886ab014c07686bd12ae0d5419180e8878b50c443a43a1a2a206b42f4436b8c6a14bc31841eb8d3a07ac40486c10d0e4c5a0f5c7c503d50d5635e85b30bd20d541b5915100a603a407686bd26a2255c17480938aee4c4c59d9127012642a41d5436b87f217a21a0c3410a850d5e35e850486ab1af402980ed12ae0d542f4805301d20ba498c91510aee1aec0b68a5d0d320c4c86493d7224e08d43184355a6a215dc59d80e8864742c41db914b05ef10342f4423f847e1692170c3b709e6109c2f4841307f902be0b680af0ac23a040d242bd862a0af212cc4f30aba1aec0b6933a84070da44da40af8ac202ba029c0e922a217a402981ad881a104c39d40b5804a18aa029c0b50bd203a435e8053035a41740d9c545036506b635e81ad004a014c05a80e90a8a17a42f2935b26323a9c31583e106460ee412c8202853743ec959914524fe0d320d9d3b326b506b635e80ed01d202d402985450bd24d6c25280af82da0682029c0b50bd2179407480ed0d7a02bc1438725214218ac17083c30646165c0d6829b03663a9c98c915105ee15b40b6819d00a607e41d98b1b0c5e4fb491985fb16750bde753833327664cbc2ff82f68647498c2f491510552439c31793a308dd0b8607485e5015e42842f480b522a20fa4175907f054e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a44ab4049804e194c322866509020604024848b03ee015433a86550c7218643668641077e14c4032839f092d015624086550302132432984870b5216543374049804e3b844ab4027800e428402480270232001c05685a4809f15b49ad86bb000e3a9c0e8824b0bc2412401990bf084e0ed41a1853e8093009c08c800703e6001c01381b9008a187c08c804924ba00cc02a85a5043e07c42348346809306e402286bb25d2187c0df804909f60fcc1fa804f02d30d2c952404fa3a617840d440498d7606e430f84150496013c15483d90f9e16942df804907c9009e08c8007044601a401385830446497c09d84fb084e133c2ca81691cfe16b209dd25f057200da013c00724be15b409d81330fb600cc34c85950dee109c01382b5250e05cc2e1422384463b3492f862b077611d415c93128447088c315856d08ea05240c742238d763b3c0fe8243062a03e424682a9287e4b24309835283fb497c0ca80450066102c2308b2308460a2a0f9d31901f10746270800b039a340c1928dc68373451413380cf05ce0a920d4c5e907ea0fdc1a586ea832b19840ca41718c5605c20c7c3bb006605c612585e482df00cc0b28517261e0d4208cc00702de505c27983fd02de10342138119164505be770815082c31aec15c825d0065054631583bb26a6505c0198171008a107c1334027884a009a09dc24304650466232810987ca0fa41e083d881f3090c2f440db8b523b0c8ae40ad87d20f9417583c108de096c2a4406180c2436a035cb7f21d201ac88783dd28ad01ae11b858716f10186760915c80ab0e1c2d240458d7617ea015c605252a29fa003c02b008a1af4003856102da03e400580df0b3e05242d985e9004a036a029c9f106ce26ea003c02b0b3a011402a86ed2636161400380610d4a1b347b680530c7a26da030c045005607442cc936a808b00ac2ce80ad12de00ac035937f13563ac44b686cd008a158407c92a3012a0bd43458a3701be018413a40df82da17a42f284110dee29741308601002d0186048863b098a018491c8b95052e4ff48bf823b0c2a1832030cc8300c245cc95d92e281b751140d04045805602b4035816d0d7606e42b093b30342011408b815480d725bc4ab865506061ad4362845d02ae1b3430a86250cb612040c0863b1a1e1ff4329806b0b3619d2056c02b0b3a00ac057802b0b32054406d849b13560fa42cd80ad01bd03ae796905b0bd1037e001896d0122284a06dd165005501562cd802a80a70da41ce8108808f28dc31d89aa805700ac07580950d7601540038a030406245c13681611416011c01280c3057646041bb88090fa2014c4be8a9104f629f416882dd1525014e4cf896313fe277c31e81f313fa0b74500404781d600ac04a80550406245c06f826d1416014c236813b0c56011a029c0550d4a00ac07580950406245c13681611406001c06d8377031e151407c80530b3e27fa02ac02b01d62822015c055023200ac51580eb166e06a401280c3057609b40b6800704e60b0c51482c90d4e05bc360829110124a943e284ed05e608b42f484010a0e28620d4c9bd06d2247a049c9f706ce2702015c02b02320af498d80c301d63ac4136816d0aa6001c13982c3059205bc14892a505e608b42f48401146a461c40487c522f100ae15e81190aa6001c8c088090f8a00ac04940c38b2606a2049c0eb023200944ab86bb01260c4c99592d721761a6c167920505b213b431191390a55024e099816d04e606e4161865f012600740188417224e3372015c2bd0d7603ac012802b0536165496b823e80570af407586bb0232154c0618273058607f40158ee504460b240b742239632178457b856d1eba02dc1508223094e18c427c93d70c1509ce31186a883fb1aec16e8025000e46044038e5b10121f443e282c304e64a942768699092607f485d8a5d0746451403787f883fb4dac28481fd13750b7627c858c81871aec2798593074206b474680c31dca178c385859f26b90af608c8553000e015451c9181101e1bbc15e855113ed0af602a8a3900aa046415e826d0bde037c16e8553000e1a743669181027620242368744827705b435d80070b3e0b6409d8a5d05e62cec18a858d07463ab4297863085bb015408c82bd01d618ac0dc82d8808f11b42f280470bc50b662f28ac10bc6011c8724119823203ac51642c98d7613e413682c3018615fc95242bb8a8a4d6c07c816d254609660a4865f034105be0b7825905764d442f493dd24990aee12c82c326a24be2148c273256a011c951427388be4e8c30f832f0591011e20886f70bc2011c127416f8d72188c0b742599dca2bdc116846b0a32038c0689123075507ce09790ad05a1046607589c3023201540758a37135628ec012839d0d9a25b40f98a1d04161654509420b8c7a12420f9c593023303ac08c89c28373157407c832282330154075820b146e26ac5128a3b004a25b408c895713f207cc10a85a9073a1a842e891190fc6284c3e2859f143a04bc8ae4119804a25b451d8a250b520e7408c81b903e7151c0d48a1c837328ec51285a90352287409784b722ba115c3e1862f15a6396c31f86db146506a61db92a3064504a62cf8a128233155c4928edd042204a43f1873125ba3b5c0d492b313cd03ee35590f480c32ea45d3405580aa03ac59b8a2d137a269c1b4863b123e) (ReplayFast.packedGroup 6 0x19e425985e30b224692063c231023902d6892867a81670f9c0278cc712c225741ac895a815f178c25391a5015b164c8724097812e17a4771905d0cf9025e7988e830cf901ee003852080f3001c0bb80791ebe05ea03cc07b00f2033400d8174812b38742ed4093845e0a14892884c80d7188c32640698f6e111a032c6350682448a02cc4f3081a104c02c40558a5a14d474640539012201c3e88e5b0925013e5ba8f9e808b2fcc21a8bf480874f0c17882cf212100fe17882c52121009e95c846a8043033c81240178db2057a003d15105de00842ce803f000e008400b80270086013c311801700421584003802726fe00fc021816d009e166409b861504ea3ac40878053012a024c02290ed0a9a112c09381a0809f05b42b085990352178a022c6390042005c9bf8027021e014c36786150b322dfc09b88190e8a10143dc87fd0861010e0b685610d72167c92f80df04860684267843707da107c5618416807f008400b856102da166412c4027804202bc00bc021000e009c01f85e504960eec27f84fb084e0ed40218017068600da01fc0210b3a009c01091650c46255c00385910a3e0a6c2cc859b007e03e42f4824b09fe13ec213804322f616ec0844043a2ca255c2eb83e50c26432201fcb7f0c2a10042f0800b146e284c24d85eb0c7220643a287b90f961ff450e850b09de10c45ac40278042001c8b28957004e0eec850819502e2011401985e309f60fcc35d83e51e72150c2eb853e804f4594850862a80430154003804f0086009c010803f012a009c2d0802100c9017e2d18274807f1794125841d007e0eec2d085ad09fe07e421392a50c1200dc074833f07c10156003804f0086178c1dd802700421aec0348055012a09d42d0805f026d01560218007009e0eec98986990042009c2d085e30d76179412580ad07e64a9403490e521420d2a027c04f00aa17a40108007004e010c07c824b00d602542d0806580ca04da035c16d0d7613fc2138b230c1211a407f4055809e009c02185a10042001c2f0872500aa04dc04a80658b4609d402fcb371d62165c9af805280ab178420086230bda168435d85ad04da06cc093813d0b4644dc20a800b084e19640e6805f0b4e01545b58b1117122dcc55a86390cad01565bf85cf0fc61f14286932d0b9a0f145b1404f804e008405a4043800e010c1dd802112ae428435d802700aa178c2d181ad071a013a02ac043000e0eec0108957214205c40a8856d0bc617940a48419006613ec1f981688087001c0108027004a18ac02a80f90bd2092c7ae85a309c20194021856d26b604cc60381530066340c213818b0f1d019621781cd0f7e080a02ac021004e009431585a3026606b49979319009d008635d86c51d9a18940138ee102ae001c03280f900421914240818103ee196c26485e904963d7402a867509c218e42028bfb026610842cb9113062619bc67992d1031624aa02ac6451dc207dc0ab80548043001c03280f90c4a009c77081570d7a072476780b30b2e18240ca81fd008a0f2c2f4824b006613ec04b8a03008a444c75084e107a60ccc3df80211e72031c4a68951080a01aa04bc00701f206540228027016617a4125803309f63b848898ea10476165c0ab8ecf03fa13842a28119012e0f9479c80c7128e252c4a085771289025e2178097036203bc09d8391025904ee97f8a968233001c07c8195008a009c05985e9049600cc27d8ee122263a842cb86090796055c76781fd09c21aec0e487bf00423ce407f8423021103fe27d8b230a86030e25885c280d735f42fc8d4880430f4c199834d07c6149c14c80210f5e2fbc035874f023101ae67981af1af901960138ee100ca19140c0865b0b4619d403585970cdd01ae99485a90ca901960138ee10166165c30485a31d4e0f2c9b385a31d4e189498c8ecf02ae10541d984fb07e60f9435d86130696150a024ce830bd1010e2d08027800e009c024815712ae05b402192a3256a188c125816f083a00fc32480430092001c951824302ca4ad2021c0270092055c4ab80070186010c07c85e92626092c18b8313245e16b473f803f224e2cea021c0270092055c4ab80c302da001c021802d04865114392819c80871aec9898069062612942d6804320b641740679127055244e459d404980920c5400383bb004e01944ab85590c55019635d83150776090c31280ff04720d4c1a7827d04f205cc1e6404980ca1ae40248027000e05b403592eb166e04ec270816f04ea02540b081a9894a06820b7c2e10b260eda09dc16d0b3e0684267813a80d7009c024856302de09d459b8093012a13242ae8b7f0a8a05b403286b9000e3ac4366806b0bd2178c12581b909f606a20dcc3ed00660ae420f804523520e02035c63916fe01ac2f290bf049610540d4c4272536432c37c85a7078901ae20086150bc2002c876806a82df01940038165027613ec213846107fd0596003925f05fd05865428137a40a2872029c053144901960248027000e019435d816d26261a6418b83130cbe1be409b8b37012a18ac5bf80930bca178c0d084c9049601a42a2816104ea13841f986392196169c7db8687175a2e843f2861907722ada09bc16d0ac60682049c093146d04663a18bd2815b0ae40b7406988161bdc208816e80cb1944315941726a600cc09b816509aa0682024c049004e)) (q (ReplayFast.packedGroup 6 0x1a04973859909be176475384a5217e03940e2917b0d2a02ca022c105008a092457b804d22a20b8c2ce81db001e0b0c06f85e10b3204840858f310bbe16442d3804f001e0f2413184cb001e058408a8b0316a6066c5ac410b83b60414026804504924544171800f05862bdc1e480df0bc20484027814f087d01160ed800f024217a42f280450b220942022c105009a17a417481db001616442cc832b06d64d4404a8725008a2822082c00f1d220c341229151049a1f6c17181050216049491d838b05960602092c105021609342cc85910b3a49fc092853b0a8218bc33885de8303485c0c0853b0bbe19c4147418183b604862b0807a820b09148a8830d049a1f6c171859d0b2204142f1812105d248ec877934b20864b9c34a410ba2a20c34171800f02163b12092c561097d048600785910b3a49fc08285990bc63a9c17481c11ef60814973853a816b02d4318404d8de24202025c04b009a434a08fc62901d1045600389d8820f05dc07bc07b001e019a079c007139d039e2ca8ae4815f11bc84c407380e6003c8e2806680f3001c4ed4073a38a01ea033c0070c8602ba02dc0070c8624d41a4893880a7001c4f581ef122d01060368243049606f42348032807b13bc029403b800e179a00ac015009e060401e8bf71b46063401d813f21ba01ea01ec015009e060408f80730f1201e4489813f0077060408f8015009e373401d8bf700e601046d187891a7e27244ae821513a600f42c88574807b35ec8a98fed281a37aa01dc181023e00540278dcd00b6019c6fc82af01e636646d189c913f621cc4b08789067641946bd915303da00ec37a86fb0dfa1fac3a08769043a0b942d584c1107900ee90e8f97007600f46e28e13075e386c22885e11c41019e0338181023e00540278dcd063e368c07b80e70d7a0d8c26581a520ca454a073c015009e060418f811f1b9a368c07b8c91204e1bec3bc80e70f120dba073d06521ba039a07bc29f25b237141438121007501060c0811f00e6366402040e78302132c5559152802b06048488e911d8a48ec86c822f00a204540198015024a0a64066810702060bd406281c10b2a2b2c2c986730d96110c053c161141100560c0811f002a37e46e483351b32272200ac181002a366405380e71d8a3a4402881812476045486c9091045e00cc186811f10de27ec4e48873066a1e240ac80731d7a1df45f68d8903f21e6407b8533272214d46ed8ddd1d0e07fc6eb40f79bc6065436c85371bce376c10f84a10cba03da053c11f030200546cc80e71d8a3a44028923b022a4364848822f00660c346e68f0913f634fc0ac80731d7a1df45fb81f90f3227d405381950d6614dc4fc8e170be617d43fc4195a09a14e2053c533272214d470b8e191d0e07fc7094015830200546cc8ec51d2201440c0923b022a4364848822f00660c3408f89fb13920cd43c4815904021df40e0879913ea029c86e89f8814f185c308815d159500567628e9100a2060491d811521b242441178033047609bc186811f1b9a2e8c5d283d521ba01ec4fc80150efa178c265824908162674038847280831e244e4401593f219fc86c8ec51d220604848822f00a248ec093861500f63af4186877d03f205dc08a803307d608ec137811f267e4604124869b1012203c05385e10f8a31b46eb850900fe0104348869309e208ac00a927f0a6e07c200acdcd0f12349445e81fb002906060c0921705a60b2c318418183020f240ca8e9126963cb40d24195a6960f240c08e911d8a014411e811f1e1e01ec7f98089122643849768923124e400449086411bce0ce46af403f824a00fa0c0d0dd01d1047e08f818104d60b3c1e78e890c021a520c0c11f030209c40c0811f032e4f0c0ca91fd033a1b1c36586b104ae18cc1344195809e06549e19310833b265c4cc83591339065608f92ed04d106060ca811fa786060408f9396830331049e181812122013c0ce91fd0546123c4d5419da7e63dba0cbd2ed24950656976924883030f247758e9081ef3b2407b876282fb53ec340417b8d2e38c20aac21b02a905ce292851b093105c6003933e80230f0c008416f92760a920b6c639061d04ee108813a82d31ab41d692de82cb09bc25d857a82af001c4e2835b13b50116007830d06160f24555819702ae011201fc30d007d058600384f4829b26040978ae0803b00740a64157889e10f470a41538dce451c4bf413d8c6218bc2a0941a813f027c08c813c8293426c1ba409f813e003c4da8ecd0291054600389ca8293245c0038470827b027c00789b4813f027c4da89eb000e0d644e5409f800e272c00384f5140e27ac1af89171412027c501856b1c62282c36586a30d620ea430a8a050f1a190422d899e813f282c4f5809f140a1abc43c835f122e281c1d4864123ee20ac41786ef0f2e04f430a93f1133e0b6c31d936d056e085426389630a2627f209ec45b02fa267c39689fc813f001c27a89eb14120d7c48b86b11d95004692f847d05024264036801107b60ac4a0490b9013e50e423c84f707f900d61e182810bd2120c01a83f88277152c030412d849203b208ec0070791046650480070bf9043e00380ac821319cc14c8630815b02b431483e5188102be4ec934d138502b604680af1f5602b423580d101c2159a07fc24b048600ca077c24901d3001c62040df815e) (ReplayFast.packedGroup 6 0x25c106829d21c5027604080850106239447d89e314324a1486a409783ca029414380b1017202ec05e8081010a020c2cb819d035202740cb88e511ea23ec4f1863921aa025c3c28683212d065e040808500fe020c0ca87b308f6065c46e41a98102021448188ff11ee423477087b324d223e204ec1e5013a06a447290b906260c344638359137906a603e8081010601b414090eb0c6235bc1c482351ac2172c6b8419d8102021448088e7120e23f40cd90af0b521f5c416925511920c4c8dc838b07460a742d893c5111d065e46a819711e5066e04080850106239c48388d911fa065e2c590d4832b02040418f4d032a238447f90d511ad06567a68eb30102021404190af0af6236c47586931565009e0e385410d6647d42a1802701c2487a0c8cc6f196a17d464f418f8866014a0b0c89d001e3b34033883482af3b34034415580fe17c42f98ca10c5a171a095c47d00690346003885480870c3402140738b2a27c2033c05300e605dc0ab80d1099204ac033835b020e1acc36286151d6e26fc2d189b70c7205544e2412b820e4b04029806706b6256c4338073020e05dc06884c902c21f9c3778eb7137e186409586390c7626dc4cb859f0b2a00444dc89bb0a9e26c2095c06706b604aa0abd2c1020d04ae3348641138901ce033835b020e45944de406780e6019c0038eb713a901ce033916500ce3b84033817700e6064486e8545031e0e7c350800713a6055c4e78211025627440ca862901a1065636685010b2a27320c7c007031e16744ae418f80ce05dc039800712ba18a40bb818f02ae1aac00389d300e61854068864107ca0e8c36e85a310560b7c4e6406782ee019a0c8c007135d063e0038177165d06068a880ff089200ca0b7cee101ed0236046850482db27e44b68215145905862aa849c82ab1ab43208eab0b52165c4dd414f8992014a0a0d323134d04f6358813c800b18c4002821f02dd02ce31480b282231eec9f8406980d2053c4884069822201a40078915073605020a7c11100d20e7c0a0c59d12110446034859901ee246c34f80690036037c08886390281044603480530036037c08884c50283166c48c411180d21b2431289210c2a006c0aa80de80d3247c07b814112361a7c0b680730c2a18940298921099201a4484814f0222246431c8154822303dc0b0814100e601a4484814f02da247c02984c90d86189430a854512361a7c0c0863b121e497c1a2859502222474a2180db124d0606264892102ab16d4493414f873e0e6c0a7406982da055403981610282014c30a85451236168c48c84050b2e247490780690f9105b607b92c101bd053e0a7891482c3437407b41558c72168c48c414181ee247c0298141124e1b342ad859f21c22464270842f01be18e45d585a1121205b448a800f12224bb41cf83bf1241053e00789108283249c07b8053123e167c48c854521c2037c31c842f25da248435583f10b52164c48e413f8c52103a072c13b146d037e05a80df01c904ee05a803a820b02d40a789c081bf3b34068c923000e03444eb40b5800e275c00789f70276041451b80b513ca3af4762813502820c3406f8899044a055205ac0b51456037c4b58a07001e27dc44c8373027e049c0a08135028a286c0aa818102c228420c0c547083610148e441618e5a06420aac1550e3904fe3688105146e02d4515800f13ee037c4b582150736281c198832d0d2e15a450d869f0a8e058418f88991cb2093408640df8b42281c05a8a2b001e27dc00389d714361a7c2a380df12461df4763813f16720c444f286d1071e0e942d18a110f7e1384202816107ba09244f286d113ee26a417a945f1bee023c3014161940e02d45088a2b223209244d440df801e037a082c105001e27da05ac0b5000e27dc4eb916506c228da09dc35f124500d68a88034825704ac09d415d800e458a087c399021d054600384ca829f001c9374125800e19fa090c00706c5046631e9424821f18ec149410b83061db206fc9f706be037a084c9f7020b001c72740b5816a248c766800f01cb00ec51b40b5816a037e00389d6816b0d6c05a40d186be0d6c4fb80b5801e2702053c007261900a616b86390051014e053809f0c52014a053c0a7001e04644da4053816a26d4007816100a64b0c50440b582a20d741ad89171d9a2822059c0b50bc902b631f909880eb001c336407180e2136403a40978d9e0e3c36b878706ae0db486a85af045209da020c6a1073a18ec40c4035808200d204ac475031d016e18f80e8809b4adc33c401b8b36006a022c00f000e013a00dc045009a025400d862f00da19cc560401b8b220254026859d008a076c8a880ad01a2038426b86470c9e16ec1d5810f0b32025c1bf801b0bbe14a432f85611092016a056c46b234a481c7d581090bd1025602281db07d203a200dc01b005e3b6c9584093952a499a026c00703b601140748093009a178c022809509ae137c33886310c5e0a3c056828d0bba1a5204ac591253a024c2f48045012a03848508af71dca11aa04ac0930bd201148a883d1015a18bc57b864f06aa0572049c5990b220dac0499351012a01140ed80b305da03a2059c59106d6024c9a880950bca01140ed802504a24a74154864b000e03341e8909d01d1024e2c885e1016a193c5db804d05d2076c012804522a20dac0499125053a))) (q (q (ReplayFast.packedGroup 6 0xcb2009c0030012166448140098006004c0138009006a2864770889c806b23ec0b088e507360204042807f0a06421c04e87d90e720dd40ef80d91379004e8b2889c8013004c3eb80070011004e44e8027000221740408085210e3b8442d4009800221540b088590f0a20b400980ad2515000e013800102c2000c42c885f10ba00240684003804e00040b08035072a0e6c1cf88d311d62384458830d2126114c1d18ed10006230201ac161009601f44758035117101f6013804b0102021403e908b0e5e3acc85788b306b2001c462407d804e22740b08081010a01fc45888e1215e1f543ec87b70e721e1c1ba8e6311be234c140859f11ba4234473836b05a9012e01381610102021403f804b00fa238485787d90e72077c0938ed11d8a230412a88d280fb012c0138081010a422c3978eb3215e2212025c027113a0584040808500fe23fc475908b042a1cbc24a8eb3032a13b42778579061a23e42d386b3000e156c2b482070a79009e01388a4806b0d6407840278b2a012c0b0807d11ce009c000885911ba423431c87b30f6e3d34049803511a5024e0408083072a0df4342925080fb0584000804b10b22274040807f0b26237c09588d321c6092445881491cc5012e0138081010600c4845872f1e9a43542ca803510d900c60008852804f1644445401380020584040808310ae435442c400d84924f12000c89d02c2167400090dc80130ea400140018b420002001c081010a42bc7b49368800300042cb8873000600242b18081010a20e41cb884527c6210c36790870b461f5c420863d103100260338001800e0004186832d000200240da8ec7061a165c439814700261acc006888b042e20d2006c07d010a01fc0418c5718c20a0c1c192b9036d00260008ec7061a21cc0018081010a01fc91d838b21de4d2c14180090272051c41a800d1ad230fc04680aa801b085c4454009801a012c8274001800e00040018081010a01fc1e480090062236c45d83a9004d00c6001800100120f24040808500fe00c446883a5004d00c6001800100120f24040808500fe0e9c013cd7703ca3232004c081010a229c46988eb11ca23041c988010f0a1f5c857859711c1000600180810002169c0048007004e229c46988c1072620047ba8142804f001c00480010b4e0204042808310da43541bd87850d121ab43eb857d0b2e2312004c003000e236c45588eb0d7e020403f808311a20e9418487830ebe043c06289068003020c0048001012e01fc0f28c788013000404b8009004e025c01881e10002020c00383c91b1a33840c481568063025c000800900fe020c013811d18e5009e0188007004d00c61d483ad11a5009e46083a71175002603f808303ca002408e81a918e5002646d88eb00fe020c63d84d3033a31ca000c09703ca000c31680010012009c04b929900fe324c65a8cab014a198c17a8c86804f37b403f8627253a030c4478285032200c43e740098002000c3168ded012e01fc25380270012189c4478f270321002600180ba8003025c00080030012168c010859722bd00262d189488003000c000929d050a00c404984e6800300240008003012e0bd400180b1253201fc05985cb017201fc0528c5a8173198c62c40b380fe320c64786d9014a23ac16d88aa8013079404b4001812e079400180090c5a01fc05c809700fe000c00480b30c5a31a4253862d00fe17246598563000202ee27484e11e5e033c5e8915e8003000405e807f0cba189c4478f2702aa32dc33b93c71916089c5da40b9995e172c63440b38c5a37b463880271b16172c6f04097812e18b4001808100fe02ec6298d870166009c6c180c301ba35d433180b88177025c00180bf01760b0495b40bb8392020403f8027188a30fc0f480bb18a2172405940bb800202ec040807f030e2ec41ee8fba804f129c01340bf8006020403f80bf189e030c06e8d731ad6020400383dd0792230446988eb075a35e2061c67d253a3e02059c003016502fe00180bf016702cc05840bf810201fc2e580bf017219f494e8f81187d02fe26385970b46065c47b40b98b2e066a058c08100fe020c0584097812e18c2058c8e51206278c454890121aa429408740978102020c6b884b30c7e0ec400180810106358400485cb1ade009e242810109c50026040807f0106239448189e3115222d486a86ab0f06223c3af8627021e2402001c0c3012e009c386807f010a020c63b83c300063234893832080070214013807f012e000c65385a30b2e0f0c38681c7186a02e46528b971732002405f80bb017a1b6448188eb11b623dc0ca83a5071e058c2db84768007168c06185970786025c013870d038e02e4042807f194a134c64686b31dc2000c2a184fd079625246308ca30b9602744814003810a01fc38681c7186a329405881e30856000c630802f044a05e41e593a91292158c65185cb109502c605880bf010a01fc2f68607177631aa061c5970786025c013870d01c20f2c0919109259d009e061809701720ec41e185970b46009a0d4c6d911d6236c0cec3a501e3001c46840c38c5a168c05c83c30b2e150401380970e1d02e62cb8097010201fc35980b9019a038410282090e1a168c0f48c3f185a150462584ab07f6079c5d880f1189d02e62cb83c3012e030c359870d2212162434d40a591ce241c1d388d8812f) (ReplayFast.packedGroup 6 0xf400685950016102411d840509862d54932814b0a0e115415580390d2600ec7bf805d214202b410589968093005435e80e900430124052401580a6003c09680ed22a20934122807f02420494352808102e2153436088071cb60194035801b009a178400a83c916ea136c57b82c30c7e18c489180cf01d61ebc0109219011a199c55f401581da019402685e100a6003c04081710a9a0494090807f048a09348a8830d1d8a049c00a81350896003457881f080cb01fc00781250d4a014c04081710a9a1b0440486cd024204b40328ec71d8a143c0938d0f089611b4041c59500190196007810900fe049435280530d7a02040b8854d0d82201c72d880b0d9a4544076812d0d3a0f245ba84db00ca18fc31893c32246020c2ce815104a6123a041c0ed049a033c071800f024a1b34090812d0d7a13a404182f90efa3eac382862a8107042417a86bd0d3a05441298131133a08544d34081801e0494090812d00a6168475e859f0b32143c1e48b7501020bd4084846d01761c540a04081801e04840a280ed009a17842e0407f80a6185430e804d027501f634d8e8d058e0ac418e80c709b9003600689f1001e01fc76680a48047003c052400d80a601fc960809307a60204006807d0c4a001c0118887016a144c05e40818126289c00383d300fe008c041888707520d7c96082f900d2007c59c8ec70efa020412483c90d2e01f40868e310175024e4dd83590105023e30c805280ff2894047807f001e26ea047c0072682289203dc30d00f5008e011808f1449008e03f80231375023e76680690046019a03ec07d1445008e049824922e2008c04980c3011e02fc0558b82817f023c96080b4811f024c12491710e52024c0298007001e02fc062808f142d031631c8a0c817f18549f8408f8d3e289c36680bf0e8a20a404980c5001a023c5b38ad923ee2c92047c69f098a1014543917d05ae023c9b940c58186289205eca2708da28344e884c50d5a0ea415b863f0c8204f45104093801e001c06280c3144e02fc51289a5016a27444f8863b0d5a0ea41af80690126285c34f8265274a288431f86250179031606192c11449030e0078007268102fe05f89f10736259a05fc00f12ce0e7c4dd407b8efa01ea042c08507c902f624f863080e3003c003807113f101262b080488177014c3df84e11bed02e6003800f13f201cc31540b3888a014a058c43900a502b626184050daa02b428687c90f8a1edc3f1847f03aa1752056c4c30daa074c0eb8b55219a11fa001d1510786000a026c12d000e003c326804c814f02749f880a6815702749f840a186be27ba04fc12f26850256315809480e701c41e980e880e3006c1e98a33147627641d480710f76014c04f8a25013a1eec029801b0b2a01ca04fc3d312da28ec1d48a2d0b52095404f89e725563af42ab4073935605b4379896d14761b345168a131f06082c50e80730b262892039c5d30b6101c69f883d3009b02ac09280a101561a745db804d0c7e178c20085e50476006c96080250d9a014c4b0899d13e627d403885530c3627b472e85a900e502860558bb7009a18fc2f184010bca08ec00380ad0d9a1a7400d92c1004a014c1b0899913aa274c4ae80710c36154c4e68e5d0b2a0282056c12501572edc026863f0bc6100496080ab14764b0401281cb0036001c4ec8a2d12da05b44d583a9251620a4417882d0f6a1e5c3f483df05ae1a0425e85d5023204a495540aba58227e2052c06700d1027e5198a2d147605b407d409d8c524284077809f0e66027405240a7a14203a2052d0a1023d027e003800b013e18a4850801b01d204544fc811126e645bc748816d05ae09bc0c989e6813f027c00586292142006c0748f8302223a4455583c9075e05b46d0409f8c5242848e780e88047473c17b82bf0045027639390f0809b013433d408b8bca006c741808b02f9000600086e4812f3d3475981ab02ca423a040c2f501021e6c04b825f239d025e04b871d04820f1a04bc247225500fe1e4934b007d024e2b48145213d024623780af274218c2024c59d0036027c02485bd0b7602440d381a50dfe14cc049937109ca167c32f40938b32511405b409187ca0fa41628103205a532a024c59d0b32177c1f4860f02ce197c0d38ee30091021625783bd0565020e00389d08103032406a82fa80ff001c1ae89d080fb4cc44d2404f8dc6270a025c007273d00d605389b8806312a40b94027898e18e42f485e5080218547d6811b22b5004e34f86d680132a844bf809114910006003886b00020d844398007001e0004435835d10c9000e140801100090006000816110e50006000800310c10006018816100fe020c0038009042a083c445883500021cd43af810f00360412000c89d0ad600c41cd800300020584040807f0b3222041ba81df10ca049c76281a703420f24027874b20ca311a004c0310736020403f81dd113a058400482db020a00c41cd8081010a01fc04187350e5e1d7c759801304760a5431e887d0b2a04fc44290871101004e041800710d61cbc7a68e5510da0d6474888648013001c43580310736020403f808306b2219445283a903260f7c43687951d8a1cc409381d88007009c44e800102c20204042807f0006002447f885f11d6240c1cd801311f2421c27787d9092a1ce4107837503be214445c812702f6)) (q (ReplayFast.packedGroup 6 0x392c2b98e42804300a4010800b02de170420980390b42002477085990b3e00740a084e122e632b4028800f1db6093c016816d023a073c6c2405182760bd47034029801605bc2e0801d1dc213cc8a8802900a2023c0ae86b7285e0afc39e4051a2a2002c0b785c1081a104c2ae801d1dc2001c279808f02ba1adc03e4029a2a2002c0b785c1081a00e42ae801d0b323b8427980ff011e059c0ae86b7056a10a429e8179019a067a010c00b02de170420684131dc2157400485990b3e00740a084e109e6341c681915102fa33dc0148021034100a62f280099dc2002c00485e100a9002601480090bd100a6770859f01550026045861500ee021c7708039003a16640038009025602f407180d50c56095435b8059018900262008ee100a200e436785990b3e00740a08639001226f4350839f00c643a416b82a880133b8402880390d9e16842cc859f003a0504270800901020aa4350839f0051002636781490012009a045cee100a200e42d086150b32167c00e8141000e024c08780670212043435080ad0c721b3c2d486ad1d56009c31f814721320522043c5e90b42167c003841322e641fca0883e703d63bb203bcee101d201460778076803b05bc01c86cf00a2027477080250b3e021c2f084010b324ec400e4087801617040b7405180163b8402880558b8203da028cee100a2157407b40518016167c77080f70116068c2cc9353082600e4770859f01ee1794012816700a206648a8819303022bda028c039004a4d4c367840101ae03d407f801c807701547478178803b05540c3400b8a2a17a428a85e3010e16840038039001600b400e925b001e05141948206803b021c2d080510226144428a859f0b323b8427991cf013a0fbc8d884e10c5600ec21380ef0041002e77080bf00160274315400b817e021c2d080071dc2002c122801d01d205ac06040bf800e13cc35b942f022e3a34194831c810f3b8428880bf0a2a178c2f4859909e618ac35b82b5010e14f408b833d0852034c900402d805a0c64752822f28724f6205fc515256a17a42d085e3013a14440058245003a03a48ab81a48017002c92d40bb8d9a03c205ac327060201d2031c0ed023d017e05d812f0185008e820857903560172002c5a3000a02ac31e863901d202d40888094800b00142d0859d002a038405f805f16fe04dc3678023166d017e02f8005802a16742d080bf01c2018c00280f1074e046a002c0d913de049c34f8169000a040a031c0e1017e005403d85a1019e030c34f8063000a04d208dc0630d3e0192031c6cf102e396c36f868900c503862ce801501e216a407d40bf817e01ec05b40bf871e01fa031c06302361b8203dc5a3004a01ec2ce80150b42019407083c3027e003c0a080bf073a03ec078869f0d9e05ec2d48fb6817f048491580bf02e226f203dc07f000e01d41ac807b010104c686c8130832b003c040419380660a0c3188635096606620b8c5a9007a4c9a070c3c30129008e5408220800b3b4c07b400382ba18ac047859b0b3a008c2cc85e50bc6000c00280fd0492064c144862d01c212e40b884a51a0234342b98cd0832716642cd84588323037c32080f0831302fc09780ac804716642ce800f00460624027c04f023906262b590dc81db45fc07641878156025404094370239054e9a5823d09d1023e04780de80574b04015813d0036020435080250106013401c8064809b0254055815302aa18f40264073a58201ca029c42d00a505f621d805282f7151c02941798ade170a0b8c56f038505b62b781c4801b163c006416588c600320b1c1bb00190586234800c81fb164400640a7a582029a057d151015d021e35b80fc802345440084049850248543238087009211340fa40098d4200245cd414b818e04041d680c280e701cc03f402b805642840a540b984aa030a005c00b017101c6005807081cf002c0734073801601ca004c00b0011013e005804e822b002c08a414d801605320aec00b146505560058f82808f002c023415380161592015c00b0055052e00585b88293002c0a94147801617aa0a1c00b0395050600581cc827f002c220413d801618da09dc00b0d1504d60058aaa8263002c45b412d8016232a095c00b120904a60058370824f002c59e412580162d8a091c00b15b904860058aa0823f002c5b5411d801625b2087c00b13150436005898e8213002c4c9410380162b32080c00b15c103ee0058a2c81e3002c51d40ef8016227a076c00b14d103ae0058a6e81c7002c5c440dd80162b9a06cc00b168903560058b8e81a3002c5b740cf80162c52064c00b1715031e0058b7c818b002c58940c380162c2a05fc00b157102f60058aec8177002c4c240b78016279a056c00b132902ae0058a12812b002c4d54093801625fa040c00b138501fe00589f880eb002c4ec406780162602032c00b14390176005898c809b00f48be404ba2a20252024c2eb07b20b340dd83888017001c005403d880a014a01dc0b700a500d603489d306be27ca010c1670a6e133200ac5970019002e010801500a6002c30e861b007601ac02540218d7a005407480210bed002e00a800b006a1af4074815d0d4a1b0440887e900a6008403a859f08124bbc2d480398b260032005c0150d7a03a40ae86a50d8220443f4880f0f5220243e286cd07a6019c029804900ea) (q (ReplayFast.packedGroup 6 0x152c00d801712d2368c0088bd7055a057c0c593790a3a149c08981750a46018400e80cd001a079c6d040178026003c0bb803500060f240028011002e04e400c815e803727ec1af8078803300040bb81752582037c797814f1b4206345fa40178022003c00183c9000a0ab200ac0a101e5004e8b2800080231d6c005cecd0001001602280038002471400080051d9a000a002c0011d8a0c340038ecd02b1000e002875b00050016186832b001e001c2f08013040e1d6c034815b001e001c00589c9061a0cac3ad8069000a06340bf83dd07ae2f1401f815e80170c3419585e1001e001c0218013040e1d6c034815b0216002c002818d179a1774034818d001e001c021875b02160c3410380108027158c00040118002003c0038bcd17860cd45e392c102a5002e02980b300162f2c5e18173066a08f45e3400b86720cdc5f48be5047a05ca002c0010d860c340078007008600145e0810b00f2002c0298bdb209a488c0b98be3096a08f400b8be080170004007800700862f541868bdd00622f6c00589d50bea2f8c338821f095a157c274400b8c4a0002002c0b3031e060c68b80311a31000e0448068800300240028195002202dc000839f002a0472000c00301f60054350800b00321d143fe8001000e0c7c009865d0502006c016814d00de1ab410993a5008e0e8c01c801f098e453c310401b8002454400a86a10016006436b87730e8a20a4009865d022a0c04193823b0076061400f83a326d203c200cc01b0d9a03ac00c868f0d1a1b3c36686d30006005418f9151019200b401d823b064e1dc43e5817b0a11006e00880b7050e000200cc6cd018d000e0038019002202dc00280130cba000c1f483e501de0bac1de80908033004400080b6802300540058391000e004402e801b015900460028f6b00220e44350800b0da2205c7a685ff01f900461c8800b0032001c0648a190022037200dc06700231ab41d6801080330054350800b07221b4436b8773063e012411d801901561b443508391004e004a00cc015023a1a8400583910da2205c75980f100ca0b44041401580320f0c2ce86a1001603ec07880b70722001c03a81690029006603d80050026197400382fc8027004c00280df2142002c0328001016e006c01280fb023a013c00c802a8027003c002c05b00ca00140a8807f000a008434f800b073604f436b8787022a03c405b915901963952008c6d10d42004c9d287870c7e1344805400b8016004401180a701c9008e04a863d01550046011808301e2000400885a30052006c01780c313c6017c2d4817b0fa6457422b87c315a618bc72d90cf02b900be07880110b46006c08e800701f6095403a4029802200bc040402180520082017c007001e01ac0394023814e004606f800b8cba4544020803d009a002c04185a324be00440118037005e00cc09985c513c205ec04c80b900b900be017804a806f168c92f85450b8a00dc4f0935b02f61a6402e80c304aa02641fe842727cd013601180410c7205ec09240238c7202ac041865d22a200f439580810b460044020804d0046030c02f80db019d008e8a8803d0e5602042d1804100a201643c087850fae008c2d480570f8e1dbc8a8803d0e5602042d186d500ba015490740578356015c0634059a2a200f4005865d0e5602042d1925f00220164046806300ba17fc099814a80c700f48a88041009a014439580810b4613bc85980ad012e027a02cc041009a01448a8803d0e5602042d1863504de423c0d5805d09de42cc0564051809a454401e872b0102168c02086d508ae18d413780510f0a1dc484781ab0ae601749938055880217a411d804880a3115c31a826f009a454401e872b010201043e587e90b9e16a42b98571211e1e043b79151007a1cac04085a30daa012411d85e90802141c063404d829e0102024c007009e02d2023c5a901050106020859b01f5010631c80aa807b1974023400b81f2090c13f800a807700a40418048803f0a041c283190636426403684b30712454401d803d02c6007c051808c803f02a400f8198807b0a041c2831b213201b42598389015e4f6473c8165054900ee140838506360e2403680cd01364f640b082b08053016c8538080800301ec000801b001200a40038075280e00ec05d831f02921a84026403b800200ec07780848077016c014400181be001c014930b007a00ec014831f02921a8400480950c76010440e87cb0ede000405a823b0bd210047168064800303f404a803d00760f4c014831f02921a8431d80410f960024000823b0bd2100408e80fb0946020c05540018d4220743b78327020e0c041828307025a0404073812902464a9c3bb84070806000201ec03b0d9a1b3c07e80eb01921a3436786cd0012031c05689e1029e14243e487b70106034401e8118807700a418f8009009d00e6092812f021d00b60c480c6805302040078021804204140408021005204c401c869f0176011c016403980120192016c13b0286057440b86e91cb61bbc0c880f100fe19ac945861500ea0b8c2f2402981020c3493c8131043100860988081061a00843cc92a31042086a010c071010100765eb80b11b3d002e15384890c69002600485e50052002c0b785c1081a104c01c855d0b42002477085990b3e00740a084e10042090c0d0816b02ce4f6401d83b31b0a) (ReplayFast.packedGroup 0 0x400580a48003001c0008157001e000c1e48009000a004c0bb8015006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32838 : (runProg 6 (evenMask 217) (s32838,get4 s32838 0) p32838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h80 h84 h94 h100 h107 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s32838 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z6864,Z1712,Z1712⟩,⟨Z2649,Z7713,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4151 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5340 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,Z6985,Z1951,Z1951⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4663,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5529 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z7161,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372⟩,⟨⟨Z553,Z4964,Z553,Z553⟩,⟨Z1485,Z5830,Z1485,Z1485⟩,⟨(R u110 Z2325 110),Z7379,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R (R Z5167 u20 20) u84 84),Z811,Z811⟩,⟨(R Z1791 u43 43),Z6895,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2691 u20 20),Z7792,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z290,(R (R (R Z4185 u20 20) u84 84) u127 127),Z290,Z290⟩,⟨(R Z1123 u94 94),Z5371,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),Z7021,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z430 65),(R (R Z4763 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1299 28),(R (R Z5597 u100 100) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u107 Z2221 107),Z7218,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3428⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z5062 u20 20) u84 84),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u62 Z1520 62),Z6151,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7456 u80 80),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4007,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z895,Z5195,Z895,Z895⟩,⟨Z1829,Z6919,Z1829,Z1829⟩,⟨Z2830,Z7829,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),Z4319,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5424,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,Z7046,Z2038,Z2038⟩,(R Z3092 u64 64)⟩,⟨⟨Z480,(R Z4841 u100 100),Z480,Z480⟩,⟨Z1379,(R Z5646 u127 127),Z1379,Z1379⟩,⟨(R u107 Z2240 107),Z7263,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3472⟩,⟨⟨Z647,(R (R Z5085 u20 20) u84 84),Z647,Z647⟩,⟨Z1585,(R Z6749 u80 80),Z1585,Z1585⟩,⟨(R u107 Z2440 107),(R Z7484 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4123 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z5245,Z958,Z958⟩,⟨(R u117 Z1903 117),(R Z6940 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2885⟩,⟨⟨(R u71 Z331 71),Z4439,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),Z5471,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2077 u100 100),Z7109,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z518 u43 43),(R (R Z4908 u20 20) u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u28 Z1401 28),(R (R Z5707 u100 100) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u107 Z2275 107),(R Z7295 u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3534⟩,⟨⟨Z683,(R (R Z5104 u20 20) u84 84),Z683,Z683⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z6790 u80 80),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u114 Z2602 114),Z7626,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1735 u50 50),Z6876,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2659,Z7726,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4162 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5345,Z1077,Z1077⟩,⟨Z1957,Z6990,Z1957,Z1957⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z386 u80 80),(R (R Z4733 u20 20) u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1248 57),Z5540,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),Z7166,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3380⟩,⟨⟨(R u28 Z558 28),(R Z4992 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5850,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2334,(R Z7419 u80 80),Z2334,Z2334⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z828 1),(R (R Z5173 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1808 107),Z6899,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u114 Z2703 114),Z7801,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z295,Z4227,Z295,Z295⟩,⟨(R (R Z1128 u94 94) u118 118),Z5380,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),Z7027,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z452,Z4768,Z452,Z452⟩,⟨Z1322,Z5605,Z1322,Z1322⟩,⟨(R u107 Z2225 107),Z7231,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3446⟩,⟨⟨Z599,(R (R Z5070 u20 20) u84 84),Z599,Z599⟩,⟨Z1560,Z6515,Z1560,Z1560⟩,⟨Z2404,(R Z7460 u80 80),Z2404,Z2404⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u114 Z908 114),Z5206,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1833,Z6924,Z1833,Z1833⟩,⟨Z2850,Z7845,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z318 71),Z4359,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5435,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z7060,Z2047,Z2047⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z485,(R Z4847 u100 100),Z485,Z485⟩,⟨Z1386,(R Z5655 u100 100),Z1386,Z1386⟩,⟨Z2254,Z7267,Z2254,Z2254⟩,Z3495⟩,⟨⟨Z652,(R (R Z5089 u20 20) u84 84),Z652,Z652⟩,⟨(R Z1601 u127 127),Z6756,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2461,Z7584,Z2461,Z2461⟩,Z3712⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4130 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z967 u84 84),Z5296,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1914 117),(R Z6945 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u7 Z335 7),Z4462,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,(R Z5493 u127 127),Z1217,Z1217⟩,⟨(R Z2081 u100 100),Z7121,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3323⟩,⟨⟨Z525,(R (R Z4914 u20 20) u84 84),Z525,Z525⟩,⟨(R u28 Z1410 28),Z5729,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2284,(R Z7301 u80 80),Z2284,Z2284⟩,Z3550⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5114 u20 20) u84 84) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6811,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7636,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z771,(R (R Z5145 u20 20) u84 84),Z771,Z771⟩,⟨(R u114 Z1757 114),(R Z6886 u80 80),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2663 u113 113),Z7771,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z267,(R (R Z4172 u20 20) u84 84),Z267,Z267⟩,⟨Z1098,(R Z5353 u100 100),Z1098,Z1098⟩,⟨Z1977,Z7005,Z1977,Z1977⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4752 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5570,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2175 110),(R Z7191 u80 80),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3386⟩,⟨⟨(R u28 Z565 28),Z5049,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1507 62),Z6029,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7436 u80 80),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3927 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z5184 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,Z6909,Z1821,Z1821⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7809,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4263,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z5396 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z7032,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z461,Z4789,Z461,Z461⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5614,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u107 Z2232 107),Z7243,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3452⟩,⟨⟨Z621,(R (R Z5074 u20 20) u84 84),Z621,Z621⟩,⟨Z1574,Z6715,Z1574,Z1574⟩,⟨(R Z2423 u43 43),(R Z7467 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4047 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z5219,Z917,Z917⟩,⟨Z1837,Z6928,Z1837,Z1837⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z322 71),(R Z4367 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5444 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,Z7066,Z2055,Z2055⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z489,Z4861,Z489,Z489⟩,⟨(R Z1390 u92 92),(R Z5669 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2258,Z7274,Z2258,Z2258⟩,Z3503⟩,⟨⟨Z663,(R (R Z5094 u20 20) u84 84),Z663,Z663⟩,⟨(R Z1605 u127 127),(R Z6764 u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7604,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4138 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1044,(R Z5315 u100 100),Z1044,Z1044⟩,⟨Z1928,Z6970,Z1928,Z1928⟩,Z2910⟩,⟨⟨(R u7 Z339 7),(R Z4494 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,(R Z5508 u127 127),Z1228,Z1228⟩,⟨(R u57 Z2093 57),Z7145,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3337⟩,⟨⟨(R u107 Z535 107),Z4923,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5767 u127 127),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2306,Z7340,Z2306,Z2306⟩,Z3569⟩,⟨⟨(R u7 Z713 7),(R (R Z5119 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6848,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z7669,Z2620,Z2620⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z779,(R (R Z5150 u20 20) u84 84),Z779,Z779⟩,⟨(R Z1787 u43 43),Z6890,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2672,Z7783,Z2672,Z2672⟩⟩,⟨⟨Z271,(R (R Z4180 u20 20) u84 84),Z271,Z271⟩,⟨Z1103,(R Z5361 u100 100),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z7015,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4757 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5588 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2216 107),(R Z7197 u80 80),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3422⟩,⟨⟨Z581,(R (R Z5058 u20 20) u84 84),Z581,Z581⟩,⟨(R u62 Z1515 62),Z6079,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7441 u80 80),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3983,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z859 u113 113),(R (R (R Z5191 u20 20) u84 84) u127 127),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1825,Z6913,Z1825,Z1825⟩,⟨(R u62 Z2786 62),Z7813,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4311 u127 127),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1145 7),(R Z5417 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z7038 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z472,Z4811,Z472,Z472⟩,⟨(R u28 Z1349 28),Z5630,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u107 Z2236 107),Z7257,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3458⟩,⟨⟨Z635,(R (R Z5078 u20 20) u84 84),Z635,Z635⟩,⟨Z1580,Z6732,Z1580,Z1580⟩,⟨(R u107 Z2428 107),(R Z7477 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4071,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),(R Z5234 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1894 u53 53),(R Z6935 u80 80),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z327 71),Z4411,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1186,Z5456,Z1186,Z1186⟩,⟨Z2070,(R Z7077 u80 80),Z2070,Z2070⟩,Z3231⟩,⟨⟨Z493,(R (R Z4904 u20 20) u84 84),Z493,Z493⟩,⟨(R u28 Z1395 28),(R Z5685 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u107 Z2269 107),Z7283,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3519⟩,⟨⟨Z673,(R (R Z5100 u20 20) u84 84),Z673,Z673⟩,⟨Z1614,(R Z6785 u80 80),Z1614,Z1614⟩,⟨(R u110 Z2482 110),Z7613,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z4144 u20 20) u84 84) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1050,(R Z5326 u127 127),Z1050,Z1050⟩,⟨(R Z1945 u46 46),Z6979,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R Z2925 u118 118) u128 128)⟩,⟨⟨(R u7 Z343 7),(R Z4587 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1232,Z5514,Z1232,Z1232⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7154,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3353⟩,⟨⟨Z547,Z4938,Z547,Z547⟩,⟨Z1470,Z5786,Z1470,Z1470⟩,⟨(R Z2319 u46 46),Z7365,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3585⟩,⟨⟨(R u7 Z720 7),(R (R Z5125 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z6856,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z7701,Z2645,Z2645⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1717,Z6865,Z1717,Z1717⟩,⟨Z2656,Z7714,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4158 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1067 117),Z5341,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 Z1952 110),Z6987,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z366 71),(R Z4671 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5530 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z7163,Z2136,Z2136⟩,Z3373⟩,⟨⟨(R u28 Z554 28),Z4966,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1487,Z5835,Z1487,Z1487⟩,⟨(R u110 Z2326 110),Z7389,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R (R Z5169 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1802 107),Z6896,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u114 Z2693 114),Z7793,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z292,(R (R (R Z4186 u20 20) u84 84) u127 127),Z292,Z292⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5372 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z7022,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018⟩,⟨⟨(R u65 Z431 65),(R (R Z4765 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1300 28),Z5598,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u107 Z2222 107),Z7220,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3430⟩,⟨⟨(R Z596 u92 92),(R (R Z5063 u20 20) u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1553,Z6433,Z1553,Z1553⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7457 u80 80),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4011,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 Z897 114),(R Z5196 u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1830,Z6920,Z1830,Z1830⟩,⟨Z2834,Z7835,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z315 7),(R Z4322 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5429,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z7048,Z2041,Z2041⟩,Z3105⟩,⟨⟨Z481,(R Z4842 u100 100),Z481,Z481⟩,⟨Z1381,(R Z5651 u127 127),Z1381,Z1381⟩,⟨(R u107 Z2241 107),Z7264,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3473⟩,⟨⟨Z649,(R (R Z5086 u20 20) u84 84),Z649,Z649⟩,⟨Z1590,Z6751,Z1590,Z1590⟩,⟨(R Z2451 u127 127),(R Z7485 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4126 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R Z5246 u127 127),Z961,Z961⟩,⟨(R u117 Z1905 117),(R Z6941 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2888⟩,⟨⟨(R u71 Z332 71),Z4441,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,(R Z5472 u127 127),Z1206,Z1206⟩,⟨(R Z2078 u100 100),Z7111,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3318⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4909 u20 20) u84 84) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u28 Z1404 28),Z5715,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u107 Z2278 107),(R Z7298 u80 80),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3545⟩,⟨⟨(R u110 Z685 110),(R (R Z5108 u20 20) u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6792 u80 80),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7627,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 Z1744 114),Z6879,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2660 u113 113),Z7728,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4163 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1078,Z5349,Z1078,Z1078⟩,⟨Z1963,Z6991,Z1963,Z1963⟩,(R u57 Z2941 57)⟩,⟨⟨Z387,Z4749,Z387,Z387⟩,⟨(R u121 Z1265 121),Z5549,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2161 u46 46),Z7168,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3382⟩,⟨⟨(R u28 Z560 28),Z5010,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5852 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2336,(R Z7422 u80 80),Z2336,Z2336⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z833,(R (R Z5175 u20 20) u84 84),Z833,Z833⟩,⟨(R Z1814 u100 100),Z6900,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7802,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z296,(R Z4251 u127 127),Z296,Z296⟩,⟨Z1129,(R Z5381 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z7028,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z453,Z4785,Z453,Z453⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5606,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u107 Z2226 107),Z7239,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3447⟩,⟨⟨Z609,(R (R Z5071 u20 20) u84 84),Z609,Z609⟩,⟨Z1563,Z6673,Z1563,Z1563⟩,⟨Z2409,(R Z7463 u80 80),Z2409,Z2409⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4023,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z909 114),Z5211,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1834,Z6925,Z1834,Z1834⟩,⟨(R Z2851 u53 53),Z7846,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z319 71),Z4361,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5436,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,Z7061,Z2052,Z2052⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z486,(R (R Z4848 u100 100) u127 127),Z486,Z486⟩,⟨Z1387,(R Z5660 u100 100),Z1387,Z1387⟩,⟨Z2255,Z7268,Z2255,Z2255⟩,Z3498⟩,⟨⟨Z653,(R (R (R Z5090 u20 20) u84 84) u100 100),Z653,Z653⟩,⟨(R Z1602 u127 127),Z6757,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2463,Z7598,Z2463,Z2463⟩,Z3713⟩⟩,⟨⟨⟨Z163,(R (R Z4131 u20 20) u84 84),Z163,Z163⟩,⟨(R Z968 u84 84),Z5305,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,Z6965,Z1919,Z1919⟩,(R Z2900 u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4467 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z5502 u127 127),Z1222,Z1222⟩,⟨(R Z2082 u100 100),Z7123,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3326⟩,⟨⟨(R u107 Z526 107),(R (R Z4918 u20 20) u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u28 Z1413 28),Z5736,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2287,(R Z7302 u80 80),Z2287,Z2287⟩,Z3551⟩,⟨⟨Z705,(R (R (R Z5115 u20 20) u84 84) u100 100),Z705,Z705⟩,⟨Z1659,Z6813,Z1659,Z1659⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7656,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z773,(R (R Z5146 u20 20) u84 84),Z773,Z773⟩,⟨(R u114 Z1758 114),Z6887,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2665 u113 113),Z7772,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z268,(R (R Z4177 u20 20) u84 84),Z268,Z268⟩,⟨Z1100,(R Z5355 u100 100),Z1100,Z1100⟩,⟨(R u7 Z1981 7),Z7006,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4753 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z5584,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2177,(R Z7193 u80 80),Z2177,Z2177⟩,Z3388⟩,⟨⟨(R u28 Z566 28),Z5054,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1509 62),Z6031,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7437 u80 80),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3978 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z5185 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z6910,Z1822,Z1822⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7810,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4283,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5400,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z7033,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z467,Z4792,Z467,Z467⟩,⟨Z1341,Z5615,Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z7244,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3454⟩,⟨⟨Z625,(R (R Z5075 u20 20) u84 84),Z625,Z625⟩,⟨Z1576,(R Z6716 u80 80),Z1576,Z1576⟩,⟨Z2425,(R Z7469 u80 80),Z2425,Z2425⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4051 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z5222,Z935,Z935⟩,⟨Z1838,Z6929,Z1838,Z1838⟩,Z2857⟩,⟨⟨(R u71 Z324 71),Z4371,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5447 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z7073 u80 80),Z2058,Z2058⟩,(R u62 Z3183 62)⟩,⟨⟨Z490,Z4866,Z490,Z490⟩,⟨(R Z1391 u92 92),(R Z5670 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2259,Z7277,Z2259,Z2259⟩,Z3505⟩,⟨⟨Z664,(R (R Z5095 u20 20) u84 84),Z664,Z664⟩,⟨Z1606,Z6774,Z1606,Z1606⟩,⟨(R (R Z2478 u46 46) u64 64),Z7605,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3737⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4139 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1046 u53 53),Z5316,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1930,Z6973,Z1930,Z1930⟩,Z2911⟩,⟨⟨(R u7 Z340 7),Z4523,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z5509 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7147,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3341⟩,⟨⟨(R u107 Z538 107),Z4924,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1447,Z5772,Z1447,Z1447⟩,⟨Z2310,Z7348,Z2310,Z2310⟩,Z3570⟩,⟨⟨(R u7 Z714 7),(R (R Z5120 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6849,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z7672,Z2623,Z2623⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,(R (R Z5154 u20 20) u84 84),Z780,Z780⟩,⟨Z1788,Z6892,Z1788,Z1788⟩,⟨Z2674,Z7787,Z2674,Z2674⟩⟩,⟨⟨Z285,(R (R Z4182 u20 20) u84 84),Z285,Z285⟩,⟨Z1105,Z5363,Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z7017,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z424 65),(R (R Z4758 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5591 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2217 107),(R Z7198 u80 80),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3424⟩,⟨⟨Z587,(R (R Z5059 u20 20) u84 84),Z587,Z587⟩,⟨(R u62 Z1516 62),Z6081,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7443 u80 80),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3990,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R (R (R Z5192 u20 20) u84 84) u127 127),Z864,Z864⟩,⟨Z1826,Z6915,Z1826,Z1826⟩,⟨(R u62 Z2787 62),Z7823,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4315,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5419 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,Z7042,Z2024,Z2024⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z476,(R Z4812 u127 127),Z476,Z476⟩,⟨(R u28 Z1350 28),(R Z5631 u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u107 Z2237 107),Z7258,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3469⟩,⟨⟨Z641,(R (R Z5080 u20 20) u84 84),Z641,Z641⟩,⟨Z1581,(R Z6733 u80 80),Z1581,Z1581⟩,⟨(R u107 Z2432 107),(R Z7479 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),(R Z5235 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1897 u53 53),(R Z6937 u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z328 71),(R Z4419 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,Z5461,Z1197,Z1197⟩,⟨Z2071,(R Z7078 u80 80),Z2071,Z2071⟩,(R Z3232 u64 64)⟩,⟨⟨Z514,(R (R Z4905 u20 20) u84 84),Z514,Z514⟩,⟨(R u28 Z1397 28),(R Z5691 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u107 Z2271 107),Z7285,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3521⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5101 u20 20) u84 84) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1617 28),(R Z6786 u80 80),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2485,Z7614,Z2485,Z2485⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4146 u20 20) u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u117 Z1053 117),Z5327,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1948 u46 46),Z6981,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R Z2926 u118 118) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4623,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1233 u84 84),Z5519,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7156,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3355⟩,⟨⟨(R u28 Z549 28),Z4939,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1471,(R Z5787 u127 127),Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z7366,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3586⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z6858,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z7702,Z2646,Z2646⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z6867,Z1723,Z1723⟩,⟨Z2657,Z7717,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4159 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,Z5342,Z1070,Z1070⟩,⟨Z1954,Z6988,Z1954,Z1954⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z367 71),Z4724,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1244 57),(R (R Z5531 u100 100) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,Z7164,Z2151,Z2151⟩,Z3375⟩,⟨⟨Z555,Z4977,Z555,Z555⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5837 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u110 Z2328 110),Z7390,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R Z5170 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,Z6897,Z1803,Z1803⟩,⟨(R u114 Z2694 114),Z7798,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z293,(R (R (R Z4187 u20 20) u84 84) u127 127),Z293,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),Z5375,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),Z7024,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z436,(R (R Z4766 u20 20) u84 84),Z436,Z436⟩,⟨(R u28 Z1302 28),Z5600,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u107 Z2223 107),Z7223,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3443⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z5065 u20 20) u84 84),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1554,Z6435,Z1554,Z1554⟩,⟨(R u110 Z2396 110),(R Z7458 u80 80),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4019,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u114 Z899 114),Z5201,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1831,Z6921,Z1831,Z1831⟩,⟨(R Z2848 u53 53),Z7838,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z316 7),Z4339,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5431 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,Z7052,Z2042,Z2042⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z482,(R Z4844 u100 100),Z482,Z482⟩,⟨Z1384,(R Z5652 u127 127),Z1384,Z1384⟩,⟨Z2242,Z7265,Z2242,Z2242⟩,Z3483⟩,⟨⟨Z650,(R (R (R Z5087 u20 20) u84 84) u127 127),Z650,Z650⟩,⟨Z1591,Z6753,Z1591,Z1591⟩,⟨Z2454,Z7535,Z2454,Z2454⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4127 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u84 84),Z5266,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1909 117),(R Z6942 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2891⟩,⟨⟨(R u71 Z333 71),Z4443,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1207 u20 20),Z5486,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2079 u100 100),Z7119,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3319⟩,⟨⟨Z522,(R (R Z4910 u20 20) u84 84),Z522,Z522⟩,⟨(R u28 Z1406 28),(R Z5716 u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2280,(R Z7299 u80 80),Z2280,Z2280⟩,Z3546⟩,⟨⟨(R u110 Z687 110),(R (R Z5112 u20 20) u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6809,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7628,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z754 u80 80),(R (R Z5140 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u114 Z1746 114),Z6884,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2661 u113 113),Z7729,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4170 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5350,Z1079,Z1079⟩,⟨(R u110 Z1968 110),Z7003,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u1 Z389 1),(R Z4750 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5550 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2162 u46 46),Z7170,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3384⟩,⟨⟨(R u28 Z563 28),Z5019,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1499 u125 125),(R Z5868 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2339,(R Z7425 u80 80),Z2339,Z2339⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z5176 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,Z6901,Z1819,Z1819⟩,⟨(R u117 Z2761 117),Z7804,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z297,Z4254,Z297,Z297⟩,⟨(R u7 Z1132 7),Z5390,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z7029,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z456,Z4786,Z456,Z456⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5607 u127 127),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u107 Z2228 107),Z7240,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3449⟩,⟨⟨Z615,(R (R (R Z5072 u20 20) u84 84) u127 127),Z615,Z615⟩,⟨Z1566,Z6683,Z1566,Z1566⟩,⟨Z2411,(R Z7464 u80 80),Z2411,Z2411⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 Z910 114),Z5212,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1835,Z6926,Z1835,Z1835⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z320 71),Z4362,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5441,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,Z7063,Z2053,Z2053⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z487,Z4852,Z487,Z487⟩,⟨(R Z1388 u92 92),(R Z5661 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2256,Z7271,Z2256,Z2256⟩,Z3500⟩,⟨⟨Z654,(R (R Z5091 u20 20) u84 84),Z654,Z654⟩,⟨(R Z1603 u127 127),Z6759,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2472,Z7601,Z2472,Z2472⟩,Z3715⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4135 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z969,Z5310,Z969,Z969⟩,⟨Z1924,Z6967,Z1924,Z1924⟩,(R Z2902 u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4469 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5506,Z1223,Z1223⟩,⟨Z2083,Z7127,Z2083,Z2083⟩,Z3328⟩,⟨⟨(R u107 Z529 107),(R (R Z4919 u20 20) u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5750,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R Z2294 u100 100),(R Z7303 u80 80),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3563⟩,⟨⟨(R u7 Z707 7),(R (R Z5116 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z6814,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7662,Z2613,Z2613⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,(R (R (R Z5147 u20 20) u84 84) u127 127),Z774,Z774⟩,⟨(R Z1760 u100 100),Z6888,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2666,Z7777,Z2666,Z2666⟩⟩,⟨⟨Z269,(R (R Z4178 u20 20) u84 84),Z269,Z269⟩,⟨Z1101,(R Z5356 u100 100),Z1101,Z1101⟩,⟨(R u7 Z1984 7),Z7011,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4755 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5586 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u110 Z2180 110),(R Z7194 u80 80),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3390⟩,⟨⟨Z574,(R Z5056 u127 127),Z574,Z574⟩,⟨(R u62 Z1510 62),Z6057,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7439 u80 80),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3615⟩⟩,⟨⟨⟨Z35,(R (R Z3979 u20 20) u84 84),Z35,Z35⟩,⟨(R u65 Z851 65),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z6911,Z1823,Z1823⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7811,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4306,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5401,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z7035,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z469,Z4797,Z469,Z469⟩,⟨(R u28 Z1346 28),(R Z5616 u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u107 Z2234 107),Z7246,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3455⟩,⟨⟨Z628,(R (R (R Z5076 u20 20) u84 84) u100 100),Z628,Z628⟩,⟨Z1578,Z6730,Z1578,Z1578⟩,⟨(R Z2426 u43 43),(R Z7470 u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4063,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R Z5223 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1844,Z6931,Z1844,Z1844⟩,Z2858⟩,⟨⟨(R u71 Z325 71),Z4379,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1177,(R Z5452 u100 100),Z1177,Z1177⟩,⟨Z2059,(R Z7074 u80 80),Z2059,Z2059⟩,(R u62 Z3192 62)⟩,⟨⟨Z491,Z4886,Z491,Z491⟩,⟨(R Z1392 u92 92),(R (R Z5671 u100 100) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2260,Z7278,Z2260,Z2260⟩,Z3506⟩,⟨⟨Z666,(R (R Z5097 u20 20) u84 84),Z666,Z666⟩,⟨(R u28 Z1611 28),(R Z6780 u80 80),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7607,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3738⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4140 u20 20) u84 84),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1047 u53 53),Z5320,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1931,Z6975,Z1931,Z1931⟩,Z2914⟩,⟨⟨(R u7 Z341 7),Z4527,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1230 u84 84),Z5511,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2117 121),Z7151,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351⟩,⟨⟨Z540,Z4935,Z540,Z540⟩,⟨Z1461,(R Z5773 u127 127),Z1461,Z1461⟩,⟨(R Z2316 u46 46),Z7350,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3581⟩,⟨⟨(R u7 Z716 7),(R (R Z5122 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6851,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z7681,Z2632,Z2632⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z783,(R (R Z5155 u20 20) u84 84),Z783,Z783⟩,⟨(R Z1789 u43 43),Z6893,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2683,Z7788,Z2683,Z2683⟩⟩,⟨⟨Z287,(R (R Z4183 u20 20) u84 84),Z287,Z287⟩,⟨Z1108,Z5365,Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z7018,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z427 65),(R (R Z4760 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1282,(R Z5595 u100 100),Z1282,Z1282⟩,⟨(R u107 Z2219 107),(R Z7200 u80 80),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3425⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R Z5060 u20 20) u84 84),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u62 Z1518 62),Z6085,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7453 u80 80),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),Z5193,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1827,Z6916,Z1827,Z1827⟩,⟨(R u62 Z2792 62),Z7825,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4317,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5421,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z7044,Z2030,Z2030⟩,Z3071⟩,⟨⟨Z477,Z4813,Z477,Z477⟩,⟨Z1358,Z5636,Z1358,Z1358⟩,⟨(R u107 Z2238 107),Z7260,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3470⟩,⟨⟨Z644,(R (R Z5081 u20 20) u84 84),Z644,Z644⟩,⟨Z1582,Z6739,Z1582,Z1582⟩,⟨(R u107 Z2434 107),(R Z7481 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5240,Z943,Z943⟩,⟨Z1898,(R Z6938 u80 80),Z1898,Z1898⟩,Z2878⟩,⟨⟨(R u71 Z329 71),Z4427,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1198,Z5462,Z1198,Z1198⟩,⟨Z2072,(R Z7079 u80 80),Z2072,Z2072⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z515 u43 43),(R (R Z4906 u20 20) u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u28 Z1398 28),(R (R Z5692 u100 100) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u107 Z2272 107),Z7286,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3524⟩,⟨⟨(R Z676 u46 46),(R (R Z5102 u20 20) u84 84),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1623 28),(R Z6788 u80 80),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u110 Z2491 110),Z7619,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3756⟩⟩,⟨⟨⟨Z194,(R (R Z4147 u20 20) u84 84),Z194,Z194⟩,⟨Z1054,(R Z5328 u100 100),Z1054,Z1054⟩,⟨(R Z1949 u46 46),Z6983,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z361 71),Z4639,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1234 u84 84),(R Z5520 u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7157,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3357⟩,⟨⟨Z551,(R Z4940 u100 100),Z551,Z551⟩,⟨Z1472,(R Z5788 u127 127),Z1472,Z1472⟩,⟨Z2321,Z7372,Z2321,Z2321⟩,Z3589⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z6859,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,Z7707,Z2647,Z2647⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1730,Z6874,Z1730,Z1730⟩,⟨Z2658,Z7725,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4160 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z5344,Z1076,Z1076⟩,⟨(R u110 Z1955 110),Z6989,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z370 71),(R Z4727 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),Z5539,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2157 u46 46),Z7165,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3378⟩,⟨⟨(R u28 Z556 28),Z4989,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5845,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u110 Z2330 110),Z7396,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1805 107),Z6898,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2697,Z7799,Z2697,Z2697⟩⟩,⟨⟨Z294,Z4203,Z294,Z294⟩,⟨(R (R Z1127 u94 94) u118 118),Z5379,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),Z7026,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z440,(R (R (R Z4767 u20 20) u84 84) u127 127),Z440,Z440⟩,⟨Z1313,Z5601,Z1313,Z1313⟩,⟨(R u107 Z2224 107),Z7225,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3445⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5066 u20 20) u84 84),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1557,Z6513,Z1557,Z1557⟩,⟨Z2401,(R Z7459 u80 80),Z2401,Z2401⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z5205,Z907,Z907⟩,⟨Z1832,Z6923,Z1832,Z1832⟩,⟨(R Z2849 u53 53),Z7844,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u7 Z317 7),Z4343,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5433,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z7059,Z2044,Z2044⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z483,(R Z4846 u100 100),Z483,Z483⟩,⟨Z1385,(R Z5653 u100 100),Z1385,Z1385⟩,⟨Z2253,Z7266,Z2253,Z2253⟩,Z3489⟩,⟨⟨Z651,(R (R Z5088 u20 20) u84 84),Z651,Z651⟩,⟨Z1600,Z6755,Z1600,Z1600⟩,⟨Z2459,Z7557,Z2459,Z2459⟩,Z3710⟩⟩,⟨⟨⟨Z141,(R (R Z4128 u20 20) u84 84),Z141,Z141⟩,⟨(R Z966 u84 84),Z5290,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1911 117),(R Z6944 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2897⟩,⟨⟨Z334,Z4459,Z334,Z334⟩,⟨Z1210,Z5492,Z1210,Z1210⟩,⟨Z2080,Z7120,Z2080,Z2080⟩,Z3322⟩,⟨⟨(R u107 Z523 107),(R (R Z4913 u20 20) u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u28 Z1407 28),Z5727,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2281,(R Z7300 u80 80),Z2281,Z2281⟩,Z3547⟩,⟨⟨(R u110 Z696 110),(R (R Z5113 u20 20) u84 84),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6810,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7629,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z770,(R (R Z5141 u20 20) u84 84),Z770,Z770⟩,⟨(R u114 Z1755 114),Z6885,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2662 u113 113),Z7769,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z247,(R (R Z4171 u20 20) u84 84),Z247,Z247⟩,⟨Z1080,(R Z5352 u100 100),Z1080,Z1080⟩,⟨(R Z1973 u118 118),Z7004,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4751 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z5565 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2173 110),Z7172,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3385⟩,⟨⟨Z564,Z5040,Z564,Z564⟩,⟨(R u62 Z1504 62),(R Z5872 u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2347 u125 125),(R Z7435 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,Z6906,Z1820,Z1820⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7808,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z298,Z4262,Z298,Z298⟩,⟨(R u7 Z1135 7),Z5394,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z7030,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z459,(R Z4787 u100 100),Z459,Z459⟩,⟨(R (R Z1339 u94 94) u122 122),Z5610,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u107 Z2230 107),Z7241,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3451⟩,⟨⟨Z620,(R (R Z5073 u20 20) u84 84),Z620,Z620⟩,⟨Z1569,Z6713,Z1569,Z1569⟩,⟨Z2415,(R Z7465 u80 80),Z2415,Z2415⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4046 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z911 u84 84),Z5214,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1836,Z6927,Z1836,Z1836⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z321 71),(R Z4366 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5442 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,Z7064,Z2054,Z2054⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z488,Z4856,Z488,Z488⟩,⟨(R Z1389 u92 92),(R Z5665 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2257,Z7273,Z2257,Z2257⟩,Z3501⟩,⟨⟨Z657,(R (R Z5092 u20 20) u84 84),Z657,Z657⟩,⟨(R Z1604 u127 127),Z6760,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7603,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4137 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1023,(R Z5312 u127 127),Z1023,Z1023⟩,⟨Z1925,Z6968,Z1925,Z1925⟩,(R Z2904 u64 64)⟩,⟨⟨(R u7 Z338 7),(R Z4487 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,(R Z5507 u127 127),Z1224,Z1224⟩,⟨(R u57 Z2089 57),Z7140,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335⟩,⟨⟨Z531,Z4921,Z531,Z531⟩,⟨(R u28 (R Z1418 u20 20) 28),(R Z5752 u127 127),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2295,Z7338,Z2295,Z2295⟩,Z3566⟩,⟨⟨(R u7 Z710 7),(R (R Z5117 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z6824,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z7668,Z2619,Z2619⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z777,(R (R Z5149 u20 20) u84 84),Z777,Z777⟩,⟨Z1765,Z6889,Z1765,Z1765⟩,⟨Z2671,Z7778,Z2671,Z2671⟩⟩,⟨⟨Z270,(R (R Z4179 u20 20) u84 84),Z270,Z270⟩,⟨Z1102,(R Z5360 u100 100),Z1102,Z1102⟩,⟨(R u7 Z1986 7),Z7012,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5587 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2186 u122 122),(R Z7195 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3415⟩,⟨⟨Z576,(R (R Z5057 u20 20) u84 84),Z576,Z576⟩,⟨(R u62 Z1513 62),Z6077,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7440 u80 80),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3980 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R Z5190 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,Z6912,Z1824,Z1824⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7812,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4308,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z5410,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z7036,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z470,Z4800,Z470,Z470⟩,⟨(R u28 Z1347 28),Z5629,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u107 Z2235 107),Z7247,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3456⟩,⟨⟨Z631,(R (R Z5077 u20 20) u84 84),Z631,Z631⟩,⟨Z1579,Z6731,Z1579,Z1579⟩,⟨(R Z2427 u43 43),(R Z7473 u80 80),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z5233,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R Z6934 u80 80),Z1871,Z1871⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z326 71),Z4391,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5453 u100 100) u127 127),Z1182,Z1182⟩,⟨Z2064,(R Z7075 u80 80),Z2064,Z2064⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨Z492,Z4887,Z492,Z492⟩,⟨Z1393,(R Z5684 u100 100),Z1393,Z1393⟩,⟨Z2262,Z7282,Z2262,Z2262⟩,Z3517⟩,⟨⟨Z669,(R (R Z5099 u20 20) u84 84),Z669,Z669⟩,⟨(R u28 Z1612 28),(R Z6784 u80 80),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u110 Z2481 110),Z7608,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1049 u53 53),Z5324,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1937,Z6976,Z1937,Z1937⟩,Z2923⟩,⟨⟨(R u7 Z342 7),(R Z4551 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1231 u84 84),Z5513,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2119 121),Z7153,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352⟩,⟨⟨Z546,Z4937,Z546,Z546⟩,⟨Z1469,Z5781,Z1469,Z1469⟩,⟨(R Z2318 u46 46),Z7364,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3582⟩,⟨⟨(R u7 Z719 7),(R (R Z5124 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6852,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,Z7700,Z2644,Z2644⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z784,(R (R (R Z5156 u20 20) u84 84) u127 127),Z784,Z784⟩,⟨(R Z1790 u43 43),Z6894,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2689 u20 20) u50 50),Z7791,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨Z289,(R (R Z4184 u20 20) u84 84),Z289,Z289⟩,⟨Z1114,Z5370,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z7019,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z428 65),(R (R Z4761 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5596 u100 100),Z1288,Z1288⟩,⟨(R u107 Z2220 107),(R Z7201 u80 80),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3427⟩,⟨⟨(R Z594 u80 80),(R (R (R Z5061 u20 20) u84 84) u100 100),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u62 Z1519 62),Z6087,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7454 u80 80),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4002 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z5194,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1828,(R Z6917 u80 80),Z1828,Z1828⟩,⟨Z2825,Z7828,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),Z4318,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),Z5423,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2035,Z7045,Z2035,Z2035⟩,(R u28 Z3091 28)⟩,⟨⟨Z478,(R Z4838 u100 100),Z478,Z478⟩,⟨Z1378,Z5645,Z1378,Z1378⟩,⟨(R u107 Z2239 107),Z7261,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3471⟩,⟨⟨Z646,(R (R Z5083 u20 20) u84 84),Z646,Z646⟩,⟨Z1584,Z6743,Z1584,Z1584⟩,⟨(R u107 Z2438 107),(R Z7482 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4119 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,Z5244,Z954,Z954⟩,⟨(R u117 Z1900 117),(R Z6939 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2884⟩,⟨⟨(R u71 Z330 71),Z4431,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),(R Z5463 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2076,(R Z7081 u80 80),Z2076,Z2076⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z517 u43 43),(R (R Z4907 u20 20) u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u28 Z1400 28),(R Z5705 u100 100),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u107 Z2274 107),Z7289,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3531⟩,⟨⟨(R Z677 u46 46),(R (R (R Z5103 u20 20) u84 84) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1630 u64 64),(R Z6789 u80 80),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7625,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4150 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1056 117),Z5338,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1950 u46 46),Z6984,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u71 Z363 71),(R Z4647 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5521 u100 100),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z7158,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3359⟩,⟨⟨(R u28 Z552 28),Z4950,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1484,Z5821,Z1484,Z1484⟩,⟨(R u110 Z2323 110),Z7378,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3591⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1706 u113 113),Z6861,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2648,Z7708,Z2648,Z2648⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32838 ok32838)
