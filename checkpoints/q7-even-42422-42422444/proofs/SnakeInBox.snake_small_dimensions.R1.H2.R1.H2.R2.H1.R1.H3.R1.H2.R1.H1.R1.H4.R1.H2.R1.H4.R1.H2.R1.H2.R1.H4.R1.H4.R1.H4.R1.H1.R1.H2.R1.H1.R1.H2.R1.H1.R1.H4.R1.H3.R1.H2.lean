import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s26508 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131955623329876) (lf 90117) (lf 90117)) (node (lf 7449468971) (lf 8855446060660679245876) (lf 7449468971) (lf 7449468971)) (node (lf 123710025162959) (lf 1130525562193559572) (lf 123710025162959) (lf 123710025162959)) (lf 3359035)) (node (node (lf 112710479093893) (lf 1035913683047874588) (lf 112710479093893) (lf 112710479093893)) (node (lf 15235342531) (lf 1080969471202115648) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642341) (lf 5460866824533992112136) (lf 66528037642341) (lf 66528037642341)) (lf 3416479)) (node (node (lf 10256777031044682629126) (lf 7822284270745919422504) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 129206509478091) (lf 8412724216084984234060) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203907735787) (lf 7305631310497920057364) (lf 140203907735787) (lf 140203907735787)) (lf 9328869448)) (node (node (lf 1008911880453079196) (lf 8265096202707324796972) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117112149942421) (lf 1053967664244621402) (lf 117112149942421) (lf 117112149942421)) (lf 2089087) (lf 136350985551916))) (node (node (node (lf 872488965) (lf 16643981402) (lf 872488965) (lf 872488965)) (node (lf 132503030833297) (lf 8265105217603160948794) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101313240) (lf 1130500273828397082) (lf 15101313240) (lf 15101313240)) (lf 3178833)) (node (node (lf 1302673) (lf 8412670146501176623132) (lf 1302673) (lf 1302673)) (node (lf 125908377182341) (lf 963886874261880904) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789404841) (lf 7969876220142187741192) (lf 132506789404841) (lf 132506789404841)) (lf 14362435670)) (node (node (lf 711654513434574986) (lf 8265060171711282511912) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 129756131049668) (lf 1026937269984641108) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129856716849) (lf 7231844337501482516506) (lf 62129856716849) (lf 62129856716849)) (lf 128652189450330)) (node (node (lf 125356406538372) (lf 8855446056262632734764) (lf 125356406538372) (lf 125356406538372)) (node (lf 122060287959250) (lf 8855473106447699329120) (lf 122060287959250) (lf 122060287959250)) (lf 3178761) (lf 12482838586))) (node (node (node (lf 73735) (lf 139653412798566) (lf 73735) (lf 73735)) (node (lf 8120606761) (lf 9372062984415078187066) (lf 8120606761) (lf 8120606761)) (node (lf 195720049893474) (lf 1130500274902138922) (lf 195720049893474) (lf 195720049893474)) (lf 3424613)) (node (node (lf 5436219409) (lf 9150611967044938924060) (lf 5436219409) (lf 5436219409)) (node (lf 117661570228418) (lf 1035951066443415624) (lf 117661570228418) (lf 117661570228418)) (node (lf 131407546245347) (lf 7231790286609372577804) (lf 131407546245347) (lf 131407546245347)) (lf 1026906486276390940)) (node (node (lf 87971467575444) (lf 9371909852132142661672) (lf 87971467575444) (lf 87971467575444)) (node (lf 13893198023) (lf 8855473099850629562452) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 8781695107665167712298) (lf 811059) (lf 811059)) (lf 125354795368476)) (node (node (lf 15637815465) (lf 98962086887476) (lf 15637815465) (lf 15637815465)) (node (lf 136904298930391) (lf 9372063014101892137072) (lf 136904298930391) (lf 136904298930391)) (lf 3195157) (lf 125357211287616))) (node (node (node (lf 221195) (lf 9150359765465805717532) (lf 221195) (lf 221195)) (node (lf 139650863153310) (lf 954868680159297600) (lf 139650863153310) (lf 139650863153310)) (node (lf 131407277777095) (lf 1130534361507938372) (lf 131407277777095) (lf 131407277777095)) (lf 3375473)) (node (node (lf 1220629) (lf 8855211866882985787432) (lf 1220629) (lf 1220629)) (node (lf 57729796874309) (lf 1117024657037197384) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177901) (lf 7453205258689818394636) (lf 16175177901) (lf 16175177901)) (lf 94567328858156)) (node (node (lf 1826975) (lf 810742495758942252) (lf 1826975) (lf 1826975)) (node (lf 5839167571) (lf 8855446079352376918102) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 8560262136579375169606) (lf 8523800679) (lf 8523800679)) (lf 125355600674856)) (node (node (lf 1417261) (lf 8634031088580233429044) (lf 1417261) (lf 1417261)) (node (lf 745501) (lf 1103463281961631756) (lf 745501) (lf 745501)) (lf 3195179) (lf 17046683720)))) (node (node (node (node (lf 155659) (lf 123159664394326) (lf 155659) (lf 155659)) (node (lf 62125695672361) (lf 7896071256936496496698) (lf 62125695672361) (lf 62125695672361)) (node (lf 1144037465621446862) (lf 137999446966294) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3440961)) (node (node (lf 7527046280383705464964) (lf 7896125283639350624284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 5903624711100845686792) (lf 66527500738601) (lf 66527500738601)) (lf 3441023)) (node (node (lf 1269787) (lf 8633941009990616088616) (lf 1269787) (lf 1269787)) (node (lf 1053955576194228362) (lf 9150593979034708475980) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 140203773485287) (lf 8560081965106489327636) (lf 140203773485287) (lf 140203773485287)) (lf 128652189450312)) (node (node (lf 11611218053) (lf 8855392013067104190508) (lf 11611218053) (lf 11611218053)) (node (lf 1098995421161226388) (lf 1053968763756265562) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 210015244632158) (lf 12080185396))) (node (node (node (lf 4630618117) (lf 128657893703776) (lf 4630618117) (lf 4630618117)) (node (lf 132504104607889) (lf 1053944574500356154) (lf 132504104607889) (lf 132504104607889)) (node (lf 6913040483) (lf 137999044706330) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 1695903) (lf 8265105201110486532124) (lf 1695903) (lf 1695903)) (node (lf 1026937276495052932) (lf 1080980466318344264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835899561) (lf 8560181037701221892104) (lf 136904835899561) (lf 136904835899561)) (lf 15436177510)) (node (node (lf 1286173) (lf 954855486019764264) (lf 1286173) (lf 1286173)) (node (lf 129756131000460) (lf 1117009263874228308) (lf 129756131000460) (lf 129756131000460)) (node (lf 1657386792661942320) (lf 8560181047596826542106) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1080992562758418538)) (node (node (lf 1384489) (lf 8855491092258906521644) (lf 1384489) (lf 1384489)) (node (lf 53332287348821) (lf 9372026976508780085344) (lf 53332287348821) (lf 53332287348821)) (lf 3326217) (lf 12482986042))) (node (node (node (lf 9740061023700435124228) (lf 136355548954736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1531963) (lf 1008911876090298432) (lf 1531963) (lf 1531963)) (node (lf 15638241507) (lf 138000118448170) (lf 15638241507) (lf 15638241507)) (lf 3359079)) (node (node (lf 10805715081) (lf 8855491083462813499420) (lf 10805715081) (lf 10805715081)) (node (lf 1035945575865442498) (lf 1035953265466703944) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 129207851638955) (lf 7969660049559096819724) (lf 129207851638955) (lf 129207851638955)) (lf 1144000076588236828)) (node (node (lf 1302559) (lf 1116985074618417192) (lf 1302559) (lf 1302559)) (node (lf 16040714439) (lf 9150639019429028773972) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 8781695110963702595632) (lf 2007267) (lf 2007267)) (lf 136349911810076)) (node (node (lf 32438747504683) (lf 1144013269854912564) (lf 32438747504683) (lf 32438747504683)) (node (lf 1117015867454570708) (lf 1130488177992351752) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3277079) (lf 136352327729216))) (node (node (node (lf 1269899) (lf 8264952078723155656732) (lf 1269899) (lf 1269899)) (node (lf 12953460897) (lf 8855392024062220468288) (lf 12953460897) (lf 12953460897)) (node (lf 15504007367) (lf 1130531063107223622) (lf 15504007367) (lf 15504007367)) (lf 3482023)) (node (node (lf 117108525670547) (lf 7822230227550390878248) (lf 117108525670547) (lf 117108525670547)) (node (lf 57729259970569) (lf 8412670172889455689804) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855504637150434525356) (lf 8560172032700990390284) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1144008872681259052)) (node (node (lf 10625756950164884652048) (lf 864785692495446060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295916739) (lf 9371981935014948159574) (lf 14295916739) (lf 14295916739)) (node (lf 8121032793) (lf 999917870841004112) (lf 8121032793) (lf 8121032793)) (lf 136350717116456)) (node (node (lf 164929965760524) (lf 963869282344288308) (lf 164929965760524) (lf 164929965760524)) (node (lf 696397) (lf 1130491476795719692) (lf 696397) (lf 696397)) (lf 3522861) (lf 123158993305676)))) (node (node (node (node (lf 1138821) (lf 131955757547606) (lf 1138821) (lf 1138821)) (node (lf 91882494582086001678942224) (lf 102260621770810) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9371954918370892693662) (lf 138001997414422) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162439)) (node (node (lf 385041) (lf 8486421093999130017820) (lf 385041) (lf 385041)) (node (lf 55531042054213) (lf 9150639008433912496192) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129453998121) (lf 8559955857719852957704) (lf 62129453998121) (lf 62129453998121)) (lf 11275427880)) (node (node (lf 50031738740763) (lf 918826688061177896) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535388921925) (lf 963886874530332756) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262788374758) (lf 909808493958610964) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 112159514902604)) (node (node (lf 15369314437) (lf 8265105209906579554348) (lf 15369314437) (lf 15369314437)) (node (lf 48934106488855) (lf 1080992560946430042) (lf 48934106488855) (lf 48934106488855)) (lf 3219847) (lf 12080332852))) (node (node (node (lf 1122437) (lf 126459138850916) (lf 1122437) (lf 1122437)) (node (lf 1080969475564830864) (lf 9150611983537613340730) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15772459235) (lf 1130496975696117792) (lf 15772459235) (lf 15772459235)) (lf 3424599)) (node (node (lf 2214731789) (lf 1053928081825939484) (lf 2214731789) (lf 2214731789)) (node (lf 56630687899719) (lf 1008923970718318664) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129425576) (lf 8191327221019652587528) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 16644137080)) (node (node (lf 15944730714125) (lf 8855392010868080934952) (lf 15944730714125) (lf 15944730714125)) (node (lf 6376005711) (lf 8634085149367948017748) (lf 6376005711) (lf 6376005711)) (node (lf 132507057856689) (lf 8191327234213792120864) (lf 132507057856689) (lf 132507057856689)) (lf 98966515908636)) (node (node (lf 7046766601) (lf 9372062976718496792620) (lf 7046766601) (lf 7046766601)) (node (lf 66526963769431) (lf 8855491123045232099428) (lf 66526963769431) (lf 66526963769431)) (lf 3326221) (lf 136351925076026))) (node (node (node (lf 9740205152083120300038) (lf 756690504137375772) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 137451504222362) (lf 1116998268757803072) (lf 137451504222362) (lf 137451504222362)) (node (lf 15906676933) (lf 1130511270421233712) (lf 15906676933) (lf 15906676933)) (lf 3228009)) (node (node (lf 1204243) (lf 9372062967922403770396) (lf 1204243) (lf 1204243)) (node (lf 40136939708425) (lf 1144039658134208584) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224435015574619766954) (lf 6272586616372495335436) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 92368305455144)) (node (node (lf 2080595991) (lf 9150593959243499175976) (lf 2080595991) (lf 2080595991)) (node (lf 53331750395977) (lf 9372062998708729348180) (lf 53331750395977) (lf 53331750395977)) (node (lf 137455329886418) (lf 8560199085085080240196) (lf 137455329886418) (lf 137455329886418)) (lf 102265856147496)) (node (node (lf 90068884478223274941366282) (lf 8265060178308352278580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376087627) (lf 1130511267736879112) (lf 6376087627) (lf 6376087627)) (lf 3195163) (lf 14362001480))) (node (node (node (lf 42334217805837) (lf 9150422815860589019164) (lf 42334217805837) (lf 42334217805837)) (node (lf 5033730115) (lf 8265105220901695832128) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 1130534361910591562) (lf 62129454243941) (lf 62129454243941)) (lf 3252619)) (node (node (lf 117110136348821) (lf 8633886966795087544360) (lf 117110136348821) (lf 117110136348821)) (node (lf 57730333745161) (lf 9371900864724097204300) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574823) (lf 8781695091172493295628) (lf 69826572574823) (lf 69826572574823)) (lf 98965375369268)) (node (node (lf 123705863954589) (lf 1008900880974020652) (lf 123705863954589) (lf 123705863954589)) (node (lf 963886882651390098) (lf 9372062999808240975958) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712106200) (lf 8560289168072744091736) (lf 16712106200) (lf 16712106200)) (lf 105564659515436)) (node (node (lf 15906218155) (lf 1026919677798596660) (lf 15906218155) (lf 15906218155)) (node (lf 1826911) (lf 1130514566540247052) (lf 1826911) (lf 1826911)) (lf 3309873) (lf 136353133035596)))) (node (node (node (node (lf 1597579) (lf 15301640282) (lf 1597579) (lf 1597579)) (node (lf 106114751766697) (lf 8265096210403906191418) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332689952801) (lf 138004279394326) (lf 53332689952801) (lf 53332689952801)) (lf 3293511)) (node (node (lf 647199) (lf 9371864809538799108124) (lf 647199) (lf 647199)) (node (lf 125907840311491) (lf 954875276826345544) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404901) (lf 792708306576998408) (lf 132506789404901) (lf 132506789404901)) (lf 12886040640)) (node (node (lf 85232590957989897410068490) (lf 1080956277062434856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5436448837) (lf 8855401042256591503444) (lf 5436448837) (lf 5436448837)) (node (lf 1144045712696983758) (lf 999917870841004054) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1080980468130512980)) (node (node (lf 15369412741) (lf 1026915279752085548) (lf 15369412741) (lf 15369412741)) (node (lf 119311441748167) (lf 1144046255204073562) (lf 119311441748167) (lf 119311441748167)) (lf 3350935) (lf 128654940913716))) (node (node (node (lf 13221601413) (lf 139653278580836) (lf 13221601413) (lf 13221601413)) (node (lf 169328347856916) (lf 9371981919621785370682) (lf 169328347856916) (lf 169328347856916)) (node (lf 15772442819) (lf 137999447359520) (lf 15772442819) (lf 15772442819)) (lf 3318163)) (node (node (lf 3288473609) (lf 8634085118581622439964) (lf 3288473609) (lf 3288473609)) (node (lf 98531217821735768159698950) (lf 123151745499208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459)) (lf 918820090991050759)) (node (node (lf 88521223397517) (lf 8265105207707556298792) (lf 88521223397517) (lf 88521223397517)) (node (lf 7449731147) (lf 8855464092651374805076) (lf 7449731147) (lf 7449731147)) (node (lf 132507124957360) (lf 8560172049193664806954) (lf 132507124957360) (lf 132507124957360)) (lf 116558702215196)) (node (node (lf 11879653513) (lf 7822284277342989189172) (lf 11879653513) (lf 11879653513)) (node (lf 66526426865737) (lf 9150666050922397696102) (lf 66526426865737) (lf 66526426865737)) (lf 3260687) (lf 116561118134336))) (node (node (node (lf 11275411588) (lf 7084324429206577840156) (lf 11275411588) (lf 11275411588)) (node (lf 2089153) (lf 8265060184905422045248) (lf 2089153) (lf 2089153)) (node (lf 108203214782563847118798918) (lf 1130525564072607792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441003)) (node (node (lf 10403094675) (lf 7895981175048344272936) (lf 10403094675) (lf 10403094675)) (node (lf 57730333745223) (lf 1144040757645852744) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726093) (lf 7969687071156861091852) (lf 15906726093) (lf 15906726093)) (lf 1080956277062172683)) (node (node (lf 1319071) (lf 8855491090059883266088) (lf 1319071) (lf 1319071)) (node (lf 101553901350691461298487368) (lf 1080981565830021206) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2007221) (lf 8781695121958818873412) (lf 2007221) (lf 2007221)) (lf 116559507521576)) (node (node (lf 128655344107691) (lf 954862083089530932) (lf 128655344107691) (lf 128655344107691)) (node (lf 12765570287405265141786) (lf 1130522262853320712) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244321) (lf 15435874376))) (node (node (node (lf 95118293082253) (lf 9150449837458353291292) (lf 95118293082253) (lf 95118293082253)) (node (lf 14161584323) (lf 9371909865326282195008) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 1130534362850115672) (lf 66528037642343) (lf 66528037642343)) (lf 3449251)) (node (node (lf 954862087519248530) (lf 8855274917277769089064) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 99739700883462732043010058) (lf 1053954470105006156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324271) (lf 7453178241490100633620) (lf 69826438324271) (lf 69826438324271)) (lf 1080966174479351866)) (node (node (lf 123708011454621) (lf 918828888023990316) (lf 123708011454621) (lf 123708011454621)) (node (lf 5704818709) (lf 1080987063388209242) (lf 5704818709) (lf 5704818709)) (lf 2056379) (lf 11543461932)) (node (node (lf 15906218125) (lf 1116991671688183860) (lf 15906218125) (lf 15906218125)) (node (lf 69825498701911) (lf 137998641578004) (lf 69825498701911) (lf 69825498701911)) (lf 3522869) (lf 123159530176596))))) (node (node (node (node (node (lf 155653) (lf 136353669906516) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 9150593965840568942644) (lf 1450033) (lf 1450033)) (node (lf 140202833862871) (lf 1103509461987557396) (lf 140202833862871) (lf 140202833862871)) (lf 3391803)) (node (node (lf 112711552966797) (lf 1053928081825792028) (lf 112711552966797) (lf 112711552966797)) (node (lf 14161633475) (lf 1116998268757950528) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227529) (lf 5682227753418909384712) (lf 62129454227529) (lf 62129454227529)) (lf 3359103)) (node (node (lf 1252047976952643590) (lf 7896071247040891846696) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 129206375243971) (lf 8486511192379956658252) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090831) (lf 7453205263087864905748) (lf 132507192090831) (lf 132507192090831)) (lf 123154631229512)) (node (node (lf 1008911880453079184) (lf 8412670155297269645356) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119311307415701) (lf 1080989262411497562) (lf 119311307415701) (lf 119311307415701)) (lf 1720444884563640414) (lf 139649520484396))) (node (node (node (lf 1409359877) (lf 17046683738) (lf 1409359877) (lf 1409359877)) (node (lf 106114751733905) (lf 1008908577555562554) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101313184) (lf 1130511268944838682) (lf 15101313184) (lf 15101313184)) (lf 3211601)) (node (node (lf 1695889) (lf 8855392004271011168284) (lf 1695889) (lf 1695889)) (node (lf 1026937276964839618) (lf 116554273030216) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136904835915945) (lf 8560172030501967134728) (lf 136904835915945) (lf 136904835915945)) (lf 1138778)) (node (node (lf 837756402579759242) (lf 8412634124301227360296) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 112713499443340) (lf 1035944469373599828) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129454063665) (lf 7305631313796454940698) (lf 62129454063665) (lf 62129454063665)) (lf 131950724382810)) (node (node (lf 125356406571140) (lf 9150593961442522431532) (lf 125356406571140) (lf 125356406571140)) (node (lf 118761685926086) (lf 9371981940512506298464) (lf 118761685926086) (lf 118761685926086)) (lf 3227913) (lf 112162668904506))) (node (node (node (lf 188423) (lf 131957099724906) (lf 188423) (lf 188423)) (node (lf 8120705065) (lf 954868679756546112) (lf 8120705065) (lf 8120705065)) (node (lf 1603338648727339076) (lf 1130511270018580522) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457381)) (node (node (lf 9731940489) (lf 9371972895929856196636) (lf 9731940489) (lf 9731940489)) (node (lf 126457663250626) (lf 1053965465221333064) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407411962059) (lf 7305577262904345001996) (lf 131407411962059) (lf 131407411962059)) (lf 1035913685531148316)) (node (node (lf 87971467575436) (lf 1008898681950912552) (lf 87971467575436) (lf 87971467575436)) (node (lf 14966972619) (lf 9150621005030519259220) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 972874282441506864) (lf 679987) (lf 679987)) (lf 126454307012636)) (node (node (lf 15637749897) (lf 1008905279020531764) (lf 15637749897) (lf 15637749897)) (node (lf 136904298930389) (lf 1130480481410842632) (lf 136904298930389) (lf 136904298930389)) (lf 3162391) (lf 126456722931776))) (node (node (node (lf 352267) (lf 7527082315773431414812) (lf 352267) (lf 352267)) (node (lf 1581121) (lf 8265096213702441074752) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 1130514570432561222) (lf 16040927463) (lf 16040927463)) (lf 3408241)) (node (node (lf 46732801187861) (lf 9150359772062875484200) (lf 46732801187861) (lf 46732801187861)) (node (lf 44535120437257) (lf 1144046255204073544) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 7969714092754625363980) (lf 15906676941) (lf 15906676941)) (lf 1035922481624170540)) (node (node (lf 1318945) (lf 7896017206044386557996) (lf 1318945) (lf 1318945)) (node (lf 6107603027) (lf 9150593984532266614870) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 8781650087062056714310) (lf 8523800663) (lf 8523800663)) (lf 126455112319016)) (node (node (lf 26941055131661) (lf 8855392017465150701620) (lf 26941055131661) (lf 26941055131661)) (node (lf 794709) (lf 1130484879725854732) (lf 794709) (lf 794709)) (lf 3375405) (lf 116561923440716)))) (node (node (node (node (lf 548875) (lf 125358687682646) (lf 548875) (lf 548875)) (node (lf 62126769446957) (lf 9150449853951027707962) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008928926440472734) (lf 138000118136854) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3522881)) (node (node (lf 7527046286980976582794) (lf 918820091930968092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 55530236715075) (lf 9371954901322555981888) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731139051561) (lf 7231790284410349322248) (lf 57731139051561) (lf 57731139051561)) (lf 3473791)) (node (node (lf 32437539397651) (lf 8855301938875533361192) (lf 32437539397651) (lf 32437539397651)) (node (lf 1053954476615417994) (lf 9371954907919625748556) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407411994831) (lf 7305793440084505690132) (lf 131407411994831) (lf 131407411994831)) (lf 131950724382792)) (node (node (lf 15369347241) (lf 9150539918246993887276) (lf 15369347241) (lf 15369347241)) (node (lf 1098997070629994644) (lf 1080990361923141722) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 17114718431) (lf 112162266251316))) (node (node (node (lf 4630683653) (lf 131956428636256) (lf 4630683653) (lf 4630683653)) (node (lf 864788446778294416) (lf 1116994970223067194) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 7181475939) (lf 1130525562596212762) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 113260302041226) (lf 9150548916650155622428) (lf 113260302041226) (lf 113260302041226)) (node (lf 8412670172895966150788) (lf 1117009263874179144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803241) (lf 8560199052099731406856) (lf 136905372803241) (lf 136905372803241)) (lf 15704342539)) (node (node (lf 18143888236565) (lf 8265096200508301541416) (lf 18143888236565) (lf 18143888236565)) (node (lf 1695823) (lf 1144030862041104468) (lf 1695823) (lf 1695823)) (node (lf 1657386792259289136) (lf 8191327230915257237530) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1144042957541720170)) (node (node (lf 3288670217) (lf 9150638997438796218412) (lf 3288670217) (lf 3288670217)) (node (lf 48934106603593) (lf 9372063005305799114848) (lf 48934106603593) (lf 48934106603593)) (lf 3178765) (lf 123157785346106))) (node (node (node (lf 9740205138888510980100) (lf 139654083887216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 172627285327898) (lf 1026926274868215872) (lf 172627285327898) (lf 172627285327898)) (node (lf 15369789637) (lf 1130525563669954602) (lf 15369789637) (lf 15369789637)) (lf 3408231)) (node (node (lf 11879456905) (lf 9150638988642703196188) (lf 11879456905) (lf 11879456905)) (node (lf 44535120453701) (lf 1053967664244621384) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234498250) (lf 8191020978444014092300) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 774711504212951080)) (node (node (lf 2214846491) (lf 1144006672785293352) (lf 2214846491) (lf 2214846491)) (node (lf 16040845519) (lf 9371999948313946046548) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 891820483728162884) (lf 2056419) (lf 2056419)) (lf 139648446742556)) (node (node (lf 58827026571307) (lf 7822338320538517733428) (lf 58827026571307) (lf 58827026571307)) (node (lf 136354006221012) (lf 1130491476527284232) (lf 136354006221012) (lf 136354006221012)) (lf 3293463) (lf 139650862661696))) (node (node (node (lf 1400971) (lf 7822257242551085383708) (lf 1400971) (lf 1400971)) (node (lf 12953452704) (lf 9150539929242110165056) (lf 12953452704) (lf 12953452704)) (node (lf 16040911047) (lf 1130534361642156102) (lf 16040911047) (lf 16040911047)) (lf 3359091)) (node (node (lf 117110136283283) (lf 810740297943646248) (lf 117110136283283) (lf 117110136283283)) (node (lf 57730333810761) (lf 8486457149184428113996) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 1044912086343876620) (lf 1957999) (lf 1957999)) (lf 864790093830291508)) (node (node (lf 87046201075363972919820304) (lf 9150449846254446313516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295916691) (lf 9150639020528540401750) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264484952) (lf 1044953867785797712) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 139649252048936)) (node (node (lf 11879686315) (lf 8855401024664405458996) (lf 11879686315) (lf 11879686315)) (node (lf 696349) (lf 1130496974353940492) (lf 696349) (lf 696349)) (lf 3178801) (lf 126457528238156)))) (node (node (node (node (lf 1204357) (lf 136353804124246) (lf 1204357) (lf 1204357)) (node (lf 91882494649641645491191824) (lf 1053944574500208698) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1144036915261587614) (lf 138002265882646) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3211591)) (node (node (lf 253963) (lf 8633995046589074866204) (lf 253963) (lf 253963)) (node (lf 55531042086981) (lf 9150666030031676768320) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500509225) (lf 891787497707847688) (lf 66527500509225) (lf 66527500509225)) (lf 11543863340)) (node (node (lf 50031738707987) (lf 954855485617012776) (lf 50031738707987) (lf 50031738707987)) (node (lf 5436448843) (lf 8265105231896812109908) (lf 5436448843) (lf 5436448843)) (node (lf 1080995317913796814) (lf 8191327227616722354196) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1008918476045942860)) (node (node (lf 12148121733) (lf 9150548925446248644652) (lf 12148121733) (lf 12148121733)) (node (lf 52232641372183) (lf 1117021358502264922) (lf 52232641372183) (lf 52232641372183)) (lf 3252619) (lf 123157382692916))) (node (node (node (lf 13221568645) (lf 128658162139236) (lf 13221568645) (lf 13221568645)) (node (lf 3959857203) (lf 8634112156672061128762) (lf 3959857203) (lf 3959857203)) (node (lf 15369789635) (lf 1130500274231050272) (lf 15369789635) (lf 15369789635)) (lf 3490135)) (node (node (lf 3288473613) (lf 1080949679992815644) (lf 3288473613) (lf 3288473613)) (node (lf 98530627489893313900199942) (lf 1053959967663112264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465768) (lf 8560262102494514708488) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 17046790270)) (node (node (lf 18143888187405) (lf 9150539916047970631720) (lf 18143888187405) (lf 18143888187405)) (node (lf 7449747535) (lf 8855446078252865290324) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990184) (lf 8560262115688654241824) (lf 132507124990184) (lf 132507124990184)) (lf 105563585773596)) (node (node (lf 1450153) (lf 837768492777685044) (lf 1450153) (lf 1450153)) (node (lf 66526426882121) (lf 9150639028225121796196) (lf 66526426882121) (lf 66526426882121)) (lf 3162383) (lf 139650460008506))) (node (node (node (lf 92368641532036) (lf 756690505345335324) (lf 92368641532036) (lf 92368641532036)) (node (lf 1581243) (lf 1144019866924679232) (lf 1581243) (lf 1581243)) (node (lf 9003074085041039229124) (lf 1130512369932877872) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309929)) (node (node (lf 1543675923) (lf 6862963506918730334248) (lf 1543675923) (lf 1543675923)) (node (lf 48933703852103) (lf 1053968763756265544) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444022773874507946) (lf 7231817308207136849932) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 92368305602600)) (node (node (lf 6375596059) (lf 9371954888128416448552) (lf 6375596059) (lf 6375596059)) (node (lf 62127843418185) (lf 1008923970718351446) (lf 62127843418185) (lf 62127843418185)) (node (lf 2040053) (lf 972885277557784644) (lf 2040053) (lf 2040053)) (lf 105564391079976)) (node (node (lf 90068884532267570048622602) (lf 8633995059783214399540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376087579) (lf 1130512367248523272) (lf 6376087579) (lf 6376087579)) (lf 3244315) (lf 737352))) (node (node (node (lf 80999653353768227677749252) (lf 7527136358968959959068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 5033746499) (lf 8634040102376557953088) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 138003608223824) (lf 66527500755045) (lf 66527500755045)) (lf 3375481)) (node (node (lf 117110136283269) (lf 9150395800859894513704) (lf 117110136283269) (lf 117110136283269)) (node (lf 1663051) (lf 1008918473160212556) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 6272586620770541846548) (lf 69826572574767) (lf 69826572574767)) (lf 1080962875944468532)) (node (node (lf 123708011454623) (lf 1035922479140896812) (lf 123708011454623) (lf 123708011454623)) (node (lf 1744981) (lf 1026943867054456922) (lf 1744981) (lf 1744981)) (node (lf 136905574121688) (lf 8781695132953935151192) (lf 136905574121688) (lf 136905574121688)) (lf 11543314476)) (node (node (lf 11879686285) (lf 1035926877187555380) (lf 11879686285) (lf 11879686285)) (node (lf 53332690034775) (lf 137998105182220) (lf 53332690034775) (lf 53332690034775)) (lf 3326257) (lf 139651667968076)))) (node (node (node (node (lf 1597587) (lf 15435874394) (lf 1597587) (lf 1597587)) (node (lf 132503030833321) (lf 8412670162993851039802) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510223393) (lf 138004682096662) (lf 6510223393) (lf 6510223393)) (lf 3342663)) (node (node (lf 647215) (lf 7896161312436369653788) (lf 647215) (lf 647215)) (node (lf 125908377182403) (lf 112156226453576) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835916005) (lf 8560081958509419560968) (lf 136904835916005) (lf 136904835916005)) (lf 1138760)) (node (node (lf 102815008792731) (lf 1116985074618269736) (lf 102815008792731) (lf 102815008792731)) (node (lf 44535388872717) (lf 9150548947436481200212) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 1044953867785797654) (lf 1974385) (lf 1974385)) (lf 123154631229530)) (node (node (lf 98967590600836) (lf 1053936877918961708) (lf 98967590600836) (lf 98967590600836)) (node (lf 122610110881991) (lf 1144050653250650202) (lf 122610110881991) (lf 122610110881991)) (lf 3449251) (lf 131953475846196))) (node (node (node (lf 1220741) (lf 128658296356966) (lf 1220741) (lf 1220741)) (node (lf 16376045716) (lf 8855491099955487916090) (lf 16376045716) (lf 16376045716)) (node (lf 1053968771944571074) (lf 1130525562998865952) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3514795)) (node (node (lf 5435957257) (lf 8855446047466539712540) (lf 5435957257) (lf 5435957257)) (node (lf 127007486173379) (lf 128649974726728) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545429098570) (lf 5903624713299868942348) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 918820095219302428)) (node (node (lf 86322065875085) (lf 8634040089182418419752) (lf 86322065875085) (lf 86322065875085)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 132506990739632) (lf 8560181056392919564330) (lf 132506990739632) (lf 132506990739632)) (lf 117658213859356)) (node (node (lf 15637815465) (lf 9371810779537410097204) (lf 15637815465) (lf 15637815465)) (node (lf 66526963769417) (lf 9372063008604333998182) (lf 66526963769417) (lf 66526963769417)) (lf 3293455) (lf 117660629778496))) (node (node (node (lf 11275468937) (lf 774704902646890524) (lf 11275468937) (lf 11275468937)) (node (lf 1532063) (lf 8633995066380284166208) (lf 1532063) (lf 1532063)) (node (lf 13208400242012188368994) (lf 1130531061630828592) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3162479)) (node (node (lf 14161191059) (lf 774711500924616744) (lf 14161191059) (lf 14161191059)) (node (lf 48933166964745) (lf 1080992560946430024) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 6272613637970259607564) (lf 15906726061) (lf 15906726061)) (lf 1080956278874701864)) (node (node (lf 14966595743) (lf 9150638995239772962856) (lf 14966595743) (lf 14966595743)) (node (lf 101553310987325458780586000) (lf 1117010363385856086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 8560199086184591867974) (lf 8523817079) (lf 8523817079)) (lf 117659019165736)) (node (node (lf 128654404575370) (lf 8265096207105371308084) (lf 128654404575370) (lf 128654404575370)) (node (lf 794715) (lf 1130525561388253192) (lf 794715) (lf 794715)) (lf 3277089) (lf 15704342600))) (node (node (node (lf 112710479126669) (lf 918820090991411228) (lf 112710479126669) (lf 112710479126669)) (node (lf 15235326147) (lf 1008911876090445888) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243913) (lf 1130531064717836382) (lf 62129454243913) (lf 62129454243913)) (lf 3473785)) (node (node (lf 954862087049461892) (lf 9150422822457658785832) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99740291179273090748661770) (lf 1080976068271882316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 7969687075554907602964) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 105562445135936)) (node (node (lf 123708011454609) (lf 9150503889449974857772) (lf 123708011454609) (lf 123708011454609)) (node (lf 12544182333624451366932) (lf 1117015860944044122) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2056429) (lf 123156845821996)) (node (node (lf 1062946280693907596) (lf 1144013269855060020) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332690001951) (lf 1130488178797658132) (lf 53332690001951) (lf 53332690001951)) (lf 3178809) (lf 125358553464916))))) (node (node (node (node (node (lf 548869) (lf 139652204838996) (lf 548869) (lf 548869)) (node (lf 26941189365801) (lf 9371954894725486215220) (lf 26941189365801) (lf 26941189365801)) (node (lf 123710025162911) (lf 1130534358286712852) (lf 123710025162911) (lf 123710025162911)) (lf 3350935)) (node (node (lf 6346382602072256233604) (lf 1116978477548503068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15235375299) (lf 1144019866924826688) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227497) (lf 5903588682303826657288) (lf 62129454227497) (lf 62129454227497)) (lf 3383707)) (node (node (lf 1252047977422446598) (lf 8265006128515753967656) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 927853687049044106) (lf 8634085144969901506636) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192058063) (lf 7969714097152671875092) (lf 132507192058063) (lf 132507192058063)) (lf 125353654517832)) (node (node (lf 1008911880453062800) (lf 8486457131592242069548) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1098997070630109380) (lf 1117018059967332442) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 210015244697710) (lf 102266661453876))) (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607913) (lf 1026922976333479994) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101264032) (lf 1130512368456482842) (lf 15101264032) (lf 15101264032)) (lf 3244369)) (node (node (lf 1302667) (lf 9150539909450900865052) (lf 1302667) (lf 1302667)) (node (lf 954875284410613892) (lf 1008922871206674504) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136905372803301) (lf 891787498379329544) (lf 136905372803301) (lf 136905372803301)) (lf 15033524320)) (node (node (lf 837755303000948874) (lf 9150503887250951602216) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 129756131049612) (lf 1053958868151517268) (lf 129756131049612) (lf 129756131049612)) (node (lf 1657386792662138960) (lf 7453205266386399789082) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 136347495645191)) (node (node (lf 1892521) (lf 8855473077860397006892) (lf 1892521) (lf 1892521)) (node (lf 122060220809414) (lf 8855491120846208843872) (lf 122060220809414) (lf 122060220809414)) (lf 3260681) (lf 116560715481146))) (node (node (node (lf 581639) (lf 136355146301546) (lf 581639) (lf 581639)) (node (lf 171528109326376) (lf 963875879145504832) (lf 171528109326376) (lf 171528109326376)) (node (lf 195719848542276) (lf 1130512369530224682) (lf 195719848542276) (lf 195719848542276)) (lf 3506533)) (node (node (lf 10805715085) (lf 8634112140179386712092) (lf 10805715085) (lf 10805715085)) (node (lf 126458200121538) (lf 1117015860944044104) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407411962027) (lf 7453151215494289850380) (lf 131407411962027) (lf 131407411962027)) (lf 1053928084040663068)) (node (node (lf 86321998758028) (lf 1053934678895706152) (lf 86321998758028) (lf 86321998758028)) (node (lf 16040714443) (lf 9371981933915436531796) (lf 16040714443) (lf 16040714443)) (node (lf 1666396739890462770) (lf 8560262124484747264048) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 128653330300956)) (node (node (lf 128104984289417) (lf 1080962874132201524) (lf 128104984289417) (lf 128104984289417)) (node (lf 1117015867454570708) (lf 1130484879457419272) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211543) (lf 128655746220096))) (node (node (node (lf 614411) (lf 7822230220953321111580) (lf 614411) (lf 614411)) (node (lf 4362477601) (lf 8412670166292385923136) (lf 4362477601) (lf 4362477601)) (node (lf 15638257863) (lf 138001997496390) (lf 15638257863) (lf 15638257863)) (lf 3441009)) (node (node (lf 10182836931262867980292) (lf 9371720700947792756776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 57730333745221) (lf 954875277229064268) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 7453250294686092181516) (lf 15906676909) (lf 15906676909)) (lf 1053936880133685292)) (node (node (lf 53330676293661) (lf 864785691287486508) (lf 53330676293661) (lf 53330676293661)) (node (lf 6107619411) (lf 9150611998930776129622) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 8781695123058330501190) (lf 7986798679) (lf 7986798679)) (lf 128654135607336)) (node (node (lf 164929965760554) (lf 9150539922645040398388) (lf 164929965760554) (lf 164929965760554)) (node (lf 794701) (lf 137998104707084) (lf 794701) (lf 794701)) (lf 3391789) (lf 117661435084876)))) (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (node (lf 62126769446953) (lf 918836583665827898) (lf 62126769446953) (lf 62126769446953)) (node (lf 1144037465621446814) (lf 138000520839190) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3547567)) (node (node (lf 7527046286980775231620) (lf 8265060165114212745244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 46734412161093) (lf 8855473088855513284672) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 7305577260705321746440) (lf 66528037642313) (lf 66528037642313)) (lf 3539327)) (node (node (lf 50029725442067) (lf 9150449844055423057960) (lf 50029725442067) (lf 50029725442067)) (node (lf 1053955576127045770) (lf 9150611993433217990732) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203773485263) (lf 882786896194338836) (lf 140203773485263) (lf 140203773485263)) (lf 139647305891912)) (node (node (lf 12148088965) (lf 9371900847131911159852) (lf 12148088965) (lf 12148088965)) (node (lf 1761367) (lf 1117019159478976602) (lf 1761367) (lf 1761367)) (lf 140204511707358) (lf 116560312827956))) (node (node (node (lf 9463472261) (lf 136354475212896) (lf 9463472261) (lf 9463472261)) (node (lf 1080969475564863656) (lf 1144016568389943354) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7181492323) (lf 1130531060154433562) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 1187857) (lf 1008892084881145884) (lf 1187857) (lf 1187857)) (node (lf 1026937276964839556) (lf 1144030862041055304) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1117024664621465828) (lf 972852292208951304) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 15704612970)) (node (node (lf 18143888236557) (lf 8412670153098246389800) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436465227) (lf 8412724220483030745172) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107241) (lf 8560262112390119358490) (lf 132507192107241) (lf 132507192107241)) (lf 92369446043676)) (node (node (lf 7046832169) (lf 9150666019036560490540) (lf 7046832169) (lf 7046832169)) (node (lf 66526426882133) (lf 8855473108646722584676) (lf 66526426882133) (lf 66526426882133)) (lf 3195149) (lf 126456320278586))) (node (node (node (lf 79791760605864921497911300) (lf 139654620758136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1414162721943142426) (lf 1053947873035092032) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15906709733) (lf 1130531061228175402) (lf 15906709733) (lf 15906709733)) (lf 3424615)) (node (node (lf 11879587985) (lf 9371999917527620468764) (lf 11879587985) (lf 11879587985)) (node (lf 48933166964805) (lf 1080989262411497544) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234498218) (lf 8559955859918876213260) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 810740301231980584)) (node (node (lf 2214846487) (lf 8634085125178692206632) (lf 2214846487) (lf 2214846487)) (node (lf 1071978770998051014) (lf 9150666041026793046100) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056403) (lf 7969885260326791331908) (lf 2056403) (lf 2056403)) (lf 94569274638376)) (node (node (lf 58827831877675) (lf 7896125296833490157620) (lf 58827831877675) (lf 58827831877675)) (node (lf 136354476007638) (lf 1130496974085505032) (lf 136354476007638) (lf 136354476007638)) (lf 3326231) (lf 13690830920))) (node (node (node (lf 1663115) (lf 837755298638151708) (lf 1663115) (lf 1663115)) (node (lf 1597507) (lf 9371900858127027437632) (lf 1597507) (lf 1597507)) (node (lf 1071984270166999238) (lf 138002265931850) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3391859)) (node (node (lf 99516339626117) (lf 8264952085320225423400) (lf 99516339626117) (lf 99516339626117)) (node (lf 48933703852041) (lf 8855392030659290234956) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 8191327223218675843084) (lf 62129856929895) (lf 62129856929895)) (lf 98965375221812)) (node (node (lf 10625756967207516225552) (lf 9371810775139363586092) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14430134467) (lf 9150666042126304673878) (lf 14430134467) (lf 14430134467)) (node (lf 136905574121688) (lf 1071975465952673872) (lf 136905574121688) (lf 136905574121688)) (lf 98967589650476)) (node (node (lf 130304007577771) (lf 9371909858729212428340) (lf 130304007577771) (lf 130304007577771)) (node (lf 630813) (lf 1130500272888872972) (lf 630813) (lf 630813)) (lf 3211569) (lf 128656551526476)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (node (lf 91882494649641645491159056) (lf 1116994970222919738) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1843297) (lf 16844980246) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 385035) (lf 8855355975473992138780) (lf 385035) (lf 385035)) (node (lf 97926681079912863791333380) (lf 9372026958916594040896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 5903651732698609958920) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 12080734260)) (node (node (lf 85231410240267290920763402) (lf 1008898681950765096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 44535388921869) (lf 8486466160781729382484) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788374734) (lf 8560262109091584475156) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 116557561413716)) (node (node (lf 15369412781) (lf 9371909854331165917228) (lf 15369412781) (lf 15369412781)) (node (lf 103367511432038939215151174) (lf 1144042956669141082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3285391) (lf 125356405981236))) (node (node (node (lf 10000375941) (lf 131956697071716) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 8855473085556978401338) (lf 1482805) (lf 1482805)) (node (lf 15772475619) (lf 1130512368859136032) (lf 15772475619) (lf 15772475619)) (lf 3359067)) (node (node (lf 5435957261) (lf 1116978477548650524) (lf 5435957261) (lf 5435957261)) (node (lf 98531217785703672605851654) (lf 1117010363385823304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621449384) (lf 8781695088973470040072) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 756690508633669660)) (node (node (lf 2214830093) (lf 9371900844932887904296) (lf 2214830093) (lf 2214830093)) (node (lf 5302214727) (lf 9150593983432754987092) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919587504) (lf 8781695102167609573408) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 10469572636)) (node (node (lf 1384585) (lf 8264979113515059462196) (lf 1384585) (lf 1384585)) (node (lf 53332287332425) (lf 9150666049822886068324) (lf 53332287332425) (lf 53332287332425)) (lf 3211535) (lf 12885491776))) (node (node (node (lf 9664798852) (lf 8264898035527627112476) (lf 9664798852) (lf 9664798852)) (node (lf 12953542815) (lf 7822338327135587500096) (lf 12953542815) (lf 12953542815)) (node (lf 1892455) (lf 1130514568956166192) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 1812111379) (lf 7084324435803647606824) (lf 1812111379) (lf 1812111379)) (node (lf 57729796874311) (lf 1080990361923141704) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175177963) (lf 7305604284502109274124) (lf 16175177963) (lf 16175177963)) (lf 1026913083346157608)) (node (node (lf 6375596055) (lf 8855464068462118993960) (lf 6375596055) (lf 6375596055)) (node (lf 62128917192781) (lf 1035945568885227606) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 1044942872669454404) (lf 2007269) (lf 2007269)) (lf 11274879016)) (node (node (lf 129205167038635) (lf 9150503893848021368884) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107521051) (lf 1130514566271811592) (lf 6107521051) (lf 6107521051)) (lf 3178785) (lf 15033172040))) (node (node (node (lf 81000833945388945089052676) (lf 864776896402423836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 13356277955) (lf 8855401031261475225664) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 138004279394384) (lf 57731273498697) (lf 57731273498697)) (lf 3408249)) (node (node (lf 810733704834072708) (lf 9371756729744811786280) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 58829979623499) (lf 1026932871938129996) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 7231817312605183361044) (lf 69826438324327) (lf 69826438324327)) (lf 102263910105146)) (node (node (lf 106113677893777) (lf 1080958476085690412) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973385285) (lf 1035951066443415642) (lf 5973385285) (lf 5973385285)) (node (lf 2089211) (lf 8781695136252470034526) (lf 2089211) (lf 2089211)) (lf 116559775957036)) (node (node (lf 15906250925) (lf 1053941275965472820) (lf 15906250925) (lf 15906250925)) (node (lf 69825498701915) (lf 1130525561656688652) (lf 69825498701915) (lf 69825498701915)) (lf 3391797) (lf 117661971955796)))) (node (node (node (node (lf 106662426919044) (lf 15704342618) (lf 106662426919044) (lf 106662426919044)) (node (lf 106114751766673) (lf 9150539925943575281722) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287299617) (lf 1130491477735243802) (lf 53332287299617) (lf 53332287299617)) (lf 3162443)) (node (node (lf 81605370723245044590002182) (lf 954848888949997596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 125908377247941) (lf 1008918473160097864) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608659625) (lf 7305793433487435923464) (lf 128108608659625) (lf 128108608659625)) (lf 13691347020)) (node (node (lf 102814874558611) (lf 7822338313941447966760) (lf 102814874558611) (lf 102814874558611)) (node (lf 130305886871749) (lf 9371909876321398472788) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913489) (lf 1071984262045827094) (lf 62129856913489) (lf 62129856913489)) (lf 125353654517850)) (node (node (lf 125356406571176) (lf 1116987273641672748) (lf 125356406571176) (lf 125356406571176)) (node (lf 122609976631495) (lf 9150612004428334268512) (lf 122609976631495) (lf 122609976631495)) (lf 3482023) (lf 136351522422836))) (node (node (node (lf 13221666949) (lf 131956831289446) (lf 13221666949) (lf 13221666949)) (node (lf 4362510377) (lf 9371999934020294885434) (lf 4362510377) (lf 4362510377)) (node (lf 1876069) (lf 1130531060557086752) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 3288604689) (lf 9150593952646429409308) (lf 3288604689) (lf 3288604689)) (node (lf 127008023044291) (lf 136347495645256) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 6272559594774731063308) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85771235835932)) (node (node (lf 88521223348365) (lf 8855401018067335692328) (lf 88521223348365) (lf 88521223348365)) (node (lf 7449731143) (lf 9371972926716181774420) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 8781541985277836836906) (lf 974947) (lf 974947)) (lf 10469720092)) (node (node (lf 15637749897) (lf 918833285130944564) (lf 15637749897) (lf 15637749897)) (node (lf 123709622509781) (lf 9150666053121420951658) (lf 123709622509781) (lf 123709622509781)) (lf 3326223) (lf 12885639232))) (node (node (node (lf 92368641532036) (lf 7527046286976412385308) (lf 92368641532036) (lf 92368641532036)) (node (lf 2089147) (lf 9150503900445091135552) (lf 2089147) (lf 2089147)) (node (lf 131407277777123) (lf 1130534360165761072) (lf 131407277777123) (lf 131407277777123)) (lf 3244399)) (node (node (lf 14161240211) (lf 8264916056523206393896) (lf 14161240211) (lf 14161240211)) (node (lf 57729259986953) (lf 1117021358502264904) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177957) (lf 7231844329804901122060) (lf 16175177957) (lf 16175177957)) (lf 837764098019508268)) (node (node (lf 1302683) (lf 9150666016837537234984) (lf 1302683) (lf 1302683)) (node (lf 101553901283135817486237712) (lf 1144031961552732246) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 972886377069412422) (lf 8121147495) (lf 8121147495)) (lf 11275026472)) (node (node (lf 1053944578930204810) (lf 8412670159695316156468) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 745557) (lf 1130531058946473992) (lf 745557) (lf 745557)) (lf 3293473) (lf 16107044936))) (node (node (node (lf 112711552868493) (lf 954848888547246108) (lf 112711552868493) (lf 112711552868493)) (node (lf 13624729795) (lf 1026926274868363328) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 1130534363252768862) (lf 66527500755017) (lf 66527500755017)) (lf 3187075)) (node (node (lf 954862087519248516) (lf 864783492264230952) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 99740291233317385788735498) (lf 1117004865827717196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332299202606) (lf 6272613642368306118676) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 112155286896647)) (node (node (lf 864779649745649808) (lf 7896161321232462676012) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119311307530437) (lf 1144037459110920282) (lf 119311307530437) (lf 119311307530437)) (lf 2007277) (lf 126455380754476)) (node (node (lf 3288719403) (lf 8412724202890844700724) (lf 3288719403) (lf 3288719403)) (node (lf 69825364451415) (lf 1130496974890811412) (lf 69825364451415) (lf 69825364451415)) (lf 3277113) (lf 126458065109076))))) (node (node (node (node (node (lf 286727) (lf 14362034262) (lf 286727) (lf 286727)) (node (lf 35737416605737) (lf 9372062981116543303732) (lf 35737416605737) (lf 35737416605737)) (node (lf 140202833862863) (lf 137999044263958) (lf 140202833862863) (lf 140202833862863)) (lf 3408193)) (node (node (lf 7526974222789667537028) (lf 7822338307344378200092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8338874188302428700867) (lf 8855446067257749012544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738633) (lf 5682263782215928414216) (lf 66527500738633) (lf 66527500738633)) (lf 3408255)) (node (node (lf 10256777031044682629126) (lf 8412580081105698816040) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8634004080183119200394) (lf 8855446073854818779212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735759) (lf 8560054943508725055508) (lf 140203907735759) (lf 140203907735759)) (lf 126453166161992)) (node (node (lf 12148121769) (lf 8634031084182186917932) (lf 12148121769) (lf 12148121769)) (node (lf 1098997070630109332) (lf 1144039658134208602) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 210015244697694) (lf 105565196386356))) (node (node (node (lf 1409392645) (lf 126458870415456) (lf 1409392645) (lf 1409392645)) (node (lf 132503030800529) (lf 1035930175722438714) (lf 132503030800529) (lf 132503030800529)) (node (lf 1859683) (lf 1130514567479771162) (lf 1859683) (lf 1859683)) (lf 3342673)) (node (node (lf 1695883) (lf 9371900838335818137628) (lf 1695883) (lf 1695883)) (node (lf 1026932878448541828) (lf 1053958868151468104) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388457) (lf 7969885227341442498568) (lf 132506789388457) (lf 132506789388457)) (lf 15301959780)) (node (node (lf 837756402512576650) (lf 7896161319033439420456) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1062962225558880396) (lf 1080980466318393428) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662138928) (lf 7969714100451206758426) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1080989264223535204)) (node (node (lf 1884328) (lf 9150620983040286703660) (lf 1884328) (lf 1884328)) (node (lf 1777753) (lf 9371999954911015813216) (lf 1777753) (lf 1777753)) (lf 3293449) (lf 117660227125306))) (node (node (node (lf 1122313) (lf 139653681234026) (lf 1122313) (lf 1122313)) (node (lf 171531867521064) (lf 105559156654144) (lf 171531867521064) (lf 171531867521064)) (node (lf 195720049893444) (lf 1130514568553513002) (lf 195720049893444) (lf 195720049893444)) (lf 3539301)) (node (node (lf 11879456909) (lf 9150620974244193681436) (lf 11879456909) (lf 11879456909)) (node (lf 126458200178887) (lf 1144037459110920264) (lf 126458200178887) (lf 126458200178887)) (node (lf 131407411765419) (lf 666609716033650700) (lf 131407411765419) (lf 131407411765419)) (lf 1080949681804935196)) (node (node (lf 87971467526284) (lf 1080956277062582312) (lf 87971467526284) (lf 87971467526284)) (node (lf 14966972615) (lf 8855491114249139077204) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 8781623053369664536624) (lf 2056437) (lf 2056437)) (lf 131951865233436)) (node (node (lf 1400875) (lf 1116991671688036404) (lf 1400875) (lf 1400875)) (node (lf 123159866687700) (lf 137997836271624) (lf 123159866687700) (lf 123159866687700)) (lf 3227927) (lf 131954281152576))) (node (node (node (lf 1155211) (lf 810733700873879580) (lf 1155211) (lf 1155211)) (node (lf 175926222913568) (lf 8634031095177303195712) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911075) (lf 1130525565549002822) (lf 16040911075) (lf 16040911075)) (lf 3457393)) (node (node (lf 99516339626131) (lf 810740296735686696) (lf 99516339626131) (lf 99516339626131)) (node (lf 48933166948361) (lf 8265096220299510841420) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906480301) (lf 882782498147827724) (lf 15906480301) (lf 15906480301)) (lf 1080958477897957420)) (node (node (lf 10625612834976808796176) (lf 7896071249239915102252) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14430150867) (lf 9150621006130030886998) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 8560262138778398425162) (lf 2039929) (lf 2039929)) (lf 131952670539816)) (node (node (lf 164929764409356) (lf 9371900851529957670964) (lf 164929764409356) (lf 164929764409356)) (node (lf 794653) (lf 1130488178260787212) (lf 794653) (lf 794653)) (lf 3440941) (lf 13690945612)))) (node (node (node (node (lf 548883) (lf 128657222615126) (lf 548883) (lf 548883)) (node (lf 91880723694654925561987088) (lf 954865381221662778) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1144037465621381278) (lf 138001863180310) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3178821)) (node (node (lf 253969) (lf 8412634117704157593628) (lf 253969) (lf 253969)) (node (lf 55530505183301) (lf 8855491103254022799424) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642281) (lf 666607517010395144) (lf 66528037642281) (lf 66528037642281)) (lf 10470121500)) (node (node (lf 50031738724379) (lf 9371810772940340330536) (lf 50031738724379) (lf 50031738724379)) (node (lf 1679437) (lf 8634112166567665778764) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 891794095449096212) (lf 140203773452495) (lf 140203773452495)) (lf 954875280517398604)) (node (node (lf 15369412777) (lf 963864884297777196) (lf 15369412777) (lf 15369412777)) (node (lf 52232775720983) (lf 1144040757645852762) (lf 52232775720983) (lf 52232775720983)) (lf 3187075) (lf 117659824472116))) (node (node (node (lf 10000343173) (lf 139653010145376) (lf 10000343173) (lf 10000343173)) (node (lf 1080961228892078224) (lf 9371954898024021098554) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15504023779) (lf 1130534358689366042) (lf 15504023779) (lf 15504023779)) (lf 3408215)) (node (node (lf 1140957193) (lf 1026906483659063324) (lf 1140957193) (lf 1140957193)) (node (lf 1630279) (lf 117653784674376) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 1044909887320621064) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 16107266160)) (node (node (lf 2214830107) (lf 8634031081983163662376) (lf 2214830107) (lf 2214830107)) (node (lf 5436465223) (lf 8486511196778003169364) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074417) (lf 8781695098869074690074) (lf 132507192074417) (lf 132507192074417)) (lf 94568469331996)) (node (node (lf 57727649128457) (lf 9372026947921477763116) (lf 57727649128457) (lf 57727649128457)) (node (lf 53332287348809) (lf 9150621013826612281444) (lf 53332287348809) (lf 53332287348809)) (lf 3244301) (lf 131953878499386))) (node (node (node (lf 9740205152082650513412) (lf 6346436651858344083484) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12550758555) (lf 1080969471201968192) (lf 12550758555) (lf 12550758555)) (node (lf 15638241477) (lf 1130534359763107882) (lf 15638241477) (lf 15638241477)) (lf 3457383)) (node (node (lf 792721505079361672) (lf 9150666010240467468316) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 57729259987013) (lf 1117018059967332424) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 8781316788803793485836) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 864783496760524840)) (node (node (lf 6375612447) (lf 8855446054063609479208) (lf 6375612447) (lf 6375612447)) (node (lf 62127843434569) (lf 9372026969911710318676) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859795) (lf 8560181070686570725444) (lf 1859795) (lf 1859795)) (lf 98967321215016)) (node (node (lf 58827831894059) (lf 918833286070501428) (lf 58827831894059) (lf 58827831894059)) (node (lf 136354476007636) (lf 1130500272620437512) (lf 136354476007636) (lf 136354476007636)) (lf 3162395) (lf 14227767368))) (node (node (node (lf 1155085) (lf 8264979100320919928860) (lf 1155085) (lf 1155085)) (node (lf 4765294659) (lf 963875879414054976) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 1130525565817438282) (lf 1908841) (lf 1908841)) (lf 3506547)) (node (node (lf 117108525670533) (lf 8486313014205142695976) (lf 117108525670533) (lf 117108525670533)) (node (lf 57729796874249) (lf 9150539935839179931724) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574827) (lf 8560262104693537964044) (lf 69826572574827) (lf 69826572574827)) (lf 918833289358835764)) (node (node (lf 106113677910173) (lf 954857684640268332) (lf 106113677910173) (lf 106113677910173)) (node (lf 14430134419) (lf 9372026971011221946454) (lf 14430134419) (lf 14430134419)) (node (lf 16712106216) (lf 1071984262045827152) (lf 16712106216) (lf 16712106216)) (lf 102266124582956)) (node (node (lf 11611234445) (lf 1008905279020679220) (lf 11611234445) (lf 11611234445)) (node (lf 12839366270349736509468) (lf 1130512367516958732) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3244337) (lf 131955086458956)))) (node (node (node (node (lf 1204363) (lf 15033172058) (lf 1204363) (lf 1204363)) (node (lf 91882494649641645356941328) (lf 954865381624414266) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 53332690018385) (lf 138003608223766) (lf 53332690018385) (lf 53332690018385)) (lf 3260743)) (node (node (lf 385055) (lf 9150503880653881835548) (lf 385055) (lf 385055)) (node (lf 117111747289283) (lf 9372062987713613070400) (lf 117111747289283) (lf 117111747289283)) (node (lf 108807751488355205487591464) (lf 8560054936911655288840) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 12483387450)) (node (node (lf 85232590831888008332066826) (lf 1026913080728682536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336231399437) (lf 8634040113371674230868) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788341966) (lf 8781623037976501747732) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 1026937272601968724)) (node (node (lf 15369347205) (lf 1008900880974168108) (lf 15369347205) (lf 15369347205)) (node (lf 122610110882003) (lf 1117024657037197402) (lf 122610110882003) (lf 122610110882003)) (lf 3318163) (lf 126455917625396))) (node (node (node (lf 1155205) (lf 136354743648356) (lf 1155205) (lf 1155205)) (node (lf 3557187605) (lf 9150620990736868098106) (lf 3557187605) (lf 3557187605)) (node (lf 15504007363) (lf 1130514567882424352) (lf 15504007363) (lf 15504007363)) (lf 3178845)) (node (node (lf 2214731785) (lf 1144000075715526684) (lf 2214731785) (lf 2214731785)) (node (lf 98531217821735768226848774) (lf 1144031961552699464) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 666609712141336588) (lf 1925227) (lf 1925227)) (lf 85771235688476)) (node (node (lf 88521223397525) (lf 963862685274521640) (lf 88521223397525) (lf 88521223397525)) (node (lf 6375989323) (lf 9371954912317672259668) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990128) (lf 7969786166841337839658) (lf 132507124990128) (lf 132507124990128)) (lf 112160655638556)) (node (node (lf 1908905) (lf 7527136372163099492404) (lf 1908905) (lf 1908905)) (node (lf 66526963769429) (lf 9150639029324633423974) (lf 66526963769429) (lf 66526963769429)) (lf 3244303) (lf 112163071557696))) (node (node (node (lf 92368641532036) (lf 8486258964412544385052) (lf 92368641532036) (lf 92368641532036)) (node (lf 1581215) (lf 918839883140268096) (lf 1581215) (lf 1581215)) (node (lf 61029942616135) (lf 138000521101360) (lf 61029942616135) (lf 61029942616135)) (lf 3391851)) (node (node (lf 1812127763) (lf 774711499716657192) (lf 1812127763) (lf 1812127763)) (node (lf 44535120453641) (lf 1117019159478976584) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726117) (lf 7453178237092054122508) (lf 15906726117) (lf 15906726117)) (lf 1053934681110429736)) (node (node (lf 10805829787) (lf 9150611973642008690728) (lf 10805829787) (lf 10805829787)) (node (lf 62128917192777) (lf 1053959967663145046) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007253) (lf 8560262135479863541828) (lf 2007253) (lf 2007253)) (lf 112161460944936)) (node (node (lf 102266125508746) (lf 9371864822732938641460) (lf 102266125508746) (lf 102266125508746)) (node (lf 52232909840411) (lf 137997836746760) (lf 52232909840411) (lf 52232909840411)) (lf 3211553) (lf 15301640264))) (node (node (node (lf 81000834017446539126980612) (lf 8265006121918684200988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 13624713411) (lf 9150548936441364922432) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 138004682096720) (lf 57731273498665) (lf 57731273498665)) (lf 3424633)) (node (node (lf 954848892909928580) (lf 8264979106917989695528) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 58829979607107) (lf 1035940071327088716) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 7305604288900155785236) (lf 69826438324303) (lf 69826438324303)) (lf 1053944576715079738)) (node (node (lf 123705863938193) (lf 1116987273641525292) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933972254741) (lf 1053965465221333082) (lf 48933972254741) (lf 48933972254741)) (lf 2056427) (lf 117659287601196)) (node (node (lf 130304007577741) (lf 1080962874132348980) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332690001999) (lf 1130534357749841932) (lf 53332690001999) (lf 53332690001999)) (lf 3473717) (lf 14227816532)))) (node (node (node (node (lf 1089541) (lf 16107044954) (lf 1089541) (lf 1089541)) (node (lf 132504104607917) (lf 963872580879171642) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025179297) (lf 1130496975293464602) (lf 123710025179297) (lf 123710025179297)) (lf 3195211)) (node (node (lf 1187979) (lf 8265096193911231774748) (lf 1187979) (lf 1187979)) (node (lf 117111747289221) (lf 1117004865827602504) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803303) (lf 882780299124572168) (lf 136905372803303) (lf 136905372803303)) (lf 14228217940)) (node (node (lf 6862900449933387776138) (lf 918826689000734760) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 112713566560397) (lf 1008922871206723668) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 6272613645666841002010) (lf 62129856913457) (lf 62129856913457)) (lf 126453166162010)) (node (node (lf 125355869667460) (lf 1144008871808548908) (lf 125355869667460) (lf 125355869667460)) (node (lf 999917878962176198) (lf 8634112177562782056544) (lf 999917878962176198) (lf 999917878962176198)) (lf 3383707) (lf 139650057355316))) (node (node (node (lf 1613957) (lf 136354877866086) (lf 1613957) (lf 1613957)) (node (lf 8120705077) (lf 9150666026733141884986) (lf 8120705077) (lf 8120705077)) (node (lf 1603338648727339076) (lf 1130534359092019232) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391845)) (node (node (lf 5436088337) (lf 9371954881531346681884) (lf 5436088337) (lf 5436088337)) (node (lf 127008023109831) (lf 139646433181768) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630361895557480490) (lf 6493920523659648335884) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008892084880637959)) (node (node (lf 720662262378037388) (lf 9150548923247225389096) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7449862223) (lf 8634112170965712289876) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 8560262121186212380714) (lf 974899) (lf 974899)) (lf 123155772080156)) (node (node (lf 11879653513) (lf 954862082686779444) (lf 11879653513) (lf 11879653513)) (node (lf 136903762043093) (lf 9372063010803357253738) (lf 136903762043093) (lf 136903762043093)) (lf 3178773) (lf 123158187999296))) (node (node (node (lf 106507) (lf 774704903854850076) (lf 106507) (lf 106507)) (node (lf 2089119) (lf 7896161332227578953792) (lf 2089119) (lf 2089119)) (node (lf 15638257891) (lf 1130525565414785092) (lf 15638257891) (lf 15638257891)) (lf 3285391)) (node (node (lf 115459056894099) (lf 8633850937998068514856) (lf 115459056894099) (lf 115459056894099)) (node (lf 48933703852101) (lf 1144042956669141064) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177933) (lf 7305631306099873546252) (lf 16175177933) (lf 16175177933)) (lf 94567328710700)) (node (node (lf 14966579355) (lf 9372062974519473537064) (lf 14966579355) (lf 14966579355)) (node (lf 101553901350691461298454544) (lf 8486511197877514797142) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147479) (lf 1044943972181082182) (lf 8121147479) (lf 8121147479)) (lf 123156577386536)) (node (node (lf 128655344099466) (lf 8486457135990288580660) (lf 128655344099466) (lf 128655344099466)) (node (lf 745549) (lf 1130534357481406472) (lf 745549) (lf 745549)) (lf 3162411) (lf 16643981384))) (node (node (node (lf 95118293049477) (lf 85767947354140) (lf 95118293049477) (lf 95118293049477)) (node (lf 14161600707) (lf 1053947873035239488) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 1130534363923857512) (lf 66527500754985) (lf 66527500754985)) (lf 3219847)) (node (node (lf 1252017190627065862) (lf 7527136365566029725736) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 113813212455107) (lf 1144026463994593356) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090855) (lf 7231844334202947633172) (lf 132507192090855) (lf 132507192090855)) (lf 112159514787912)) (node (node (lf 1008894837821505680) (lf 954857685043019820) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119311307530389) (lf 1035953265466703962) (lf 119311307530389) (lf 119311307530389)) (lf 16779215084) (lf 131952938975276)) (node (node (lf 7449485359) (lf 8486511179185817124916) (lf 7449485359) (lf 7449485359)) (node (lf 69825364418639) (lf 1130500273425743892) (lf 69825364418639) (lf 69825364418639)) (lf 3309881) (lf 128657088397396))))))
set_option maxRecDepth 524288 in
private def p26508 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16442ea85d102d2045c08a83f5039e2332630c027063e268c61f8bf703c215e42ba826104c63184094812d1c0e30ba630c0b11be6017c0b385d70b2216b4039801f0042364c5ef4a298cfe17422e7c02703d60c7e2bd85790aee07ec0ecc06b03bd0356013857b0af215dc2ba809f0142098410e80d503be07ea06ac0270af202842ba8261043a031413540279bf6313c01381d9134631740f18bf7018a37ec62781d91346317401381e317ee019c01b8085027230bc09480271bf6313c0ec89a318ba078c5fb8067006e021409e8c05011207f40ac806301aa173c60d804302a203fc2e285c70b22164c2e885b7022e027418f8c71065a31da18fc30f0aee15d46d9831f18d6318463b8045065e09bc1658a2918fa0d0c2078413082a0e346c84de78cfa1842514c32f008a054c04e85b30b6e163c2c986210c2a0d6c1f982b2934705642bc857504d209822e7c1d902b215e42ba826103b209a46f38c5c83b3009c6fd8c4f187e37cc0ec80a102c2057463e8c1b185e1a0c4d18df701ae010c03185790aee15d4700809d0392072c51e81151452173c1fa858f1c2317540b44e0181ae010c7004e0d80c607f413280bd1c1937ae2bc85751bd5383e2bc857504c202ac131832b1c1b059c704c09d135617520eccc3f1be615e42ba8c1b00860984131826b03b203fc2e1858f0baa38240b380ad016202dc5fb8bdf0372382e01680569c1304a47038c2f134604b40638bf69c0f15e4702c0690245268e4d1812d00ce2fda701c0d7013a38062d985b50b6e163c2c885930baa17442e38169022e0fcc0804c7f82ba37922e0c5c30cfa16822b6c67f0b81009e01381a90ada151c63f823b0076067a63fc1a90339009e3bc802718fd37f6342866a9bf715e42bb81dd80d607726fbc0bf18ed379e0608c76804f37dc2bc8575004e09820ecc0d101ae379a013cc1b1bee1d34013856d0af215dc0ec8c4f1bf630bc06b8dfd1bfd36860368da09bfb170c2c785ab00c637f400f803b006e06d46028bf717be02bc09880729bff010c07f4dfd8b86163c2fd81a304c608d41224dfb8af2151c03481270026036411d81a29bf305e42114df78aee15340b0815d02b231f461783fd07ea0f5c6388db3074a108c4c84df58d0e195e34086568bdb004c0cf4027804e30bc049c1511835009e6f98c3f0292024c047856d0af201a40918127026e04a409c8013180a2fdc01380730b5a16442f68df50352067a6facdf3187e052404b808f0af215d4130826304d2083c62e4df3829a306a6f8c20f1bdf02742f589ab8cfa16ca4d1c129025604b46028bf712f700d404246838aee0cec19b859f98d636cc638456d8ada167c333c547095215ba2cfc56d0a8e15bc2b6859d8936069a2cdc68b0a4e15c62ce86668adb15c42b68575136215dc4d5846f12ee37bc5ef8df10b3e12644d3842d0ac21a0c326859b0d121612341c46f12f611622cfc8e30aea26c44d681ab18ba149c1178661019a167c63b868306ae16244d183f1084537c623784a7093a26b44d3842d0ac2161434186890b3e166c330864d0a4a0b5c22c4def806201640e28c5d030a30fc135826512d515b6237856d074e25d463f4ded806201626f5c0cb1bc309ac1304c7f8aea1e0a63cc03100ad25ee16b8c7692eb156c2c289739b0215aa2b8c57b0ae225ec4b9853312e925ce4b98c7e92f731fc2bd847d091a124c29989a5034a23822b8c54b0a8e15ec229803f12ee31fc2bd8c770a660bbc4d68bdf0a46364c62e456d8a8e31e46f085710ada31fc4bb82eb18ed15c66f085770ae225ec4d54de9802a066a4bdc46f1bc231e42ba8977136225ec4d68499134e15842168de90d12166c326845905a631da6f4c5750b0a26c24bdcde1133a15d44d8846f0a9a25ec29286610b3e1a0c2c483f107fa0e844c94de79bca30ba4bdc97718f215ec2bb82d305be0bb41a9835718d631845ef897b134636cc6ee8033064a127406180569bcb15e46f1c069024d378663c856918fe06dc63c856918fe306c2a68ddf074631ac1c887769bbf11940d34ddd84ea0b0c1a384208ae3151c2b84ddb8af215dc2ba8519015209826ecc57b1baf089429d4dd58aae0efc2b84dd38aae15fa6e8c07b0651373e2ae847d0ad537362ad85868beb1a042fa4dcb8ab208ea6e4c56505620e526e3c553093e15ba31ac6850c6937160bc84248c5b1a143164229845202aa6e1c01b087536ee2a585490afd25ce23c8dbb034a25ca6e0c5830a4a36fe34186850cc136f62aa83849b77123424788d69b73004c00d82a49b6f09440edc06b03b5070e0e180589b6b09f46c64db380da0d0413e830c9b6336c465682d5194d36c66d58caf05b23292128c57904a136be2ba857e9b5b028c054817e9b570bac1698ca89b53185c6d3c65f0b913696053801c9b470d041604da186860c326cfc5331b3b0d2c0554d9b81b60dc26ccc54f0741061606480548303061405081808ae7154c2b94d978aa615c26cac5710969364e06581bf00ad3646159835b1b1f184433e86209b1b01b41a083049b172f541eb8bda881b09d41614409881a02a42044d89833200726c3c6750c7f1a0431f4d8589ce15fa6c1c0db01ba05026c0c6731aff1a143414d7d81ba04826bdc36906d600726bcc20b0a55291652283b107662922522ca45077629c26bbc20b03c9) (q (ReplayFast.packedGroup 6 0x1dfe100806303522fb46068c5706661dfa47cc4f5135d1dfe3bf81b5179d1dfe0218021015e26aa006c31f1bf615e42ba826b04c205840ae800d126e2fb2006c1430402018c0d4877f03c602cc47c893b067e010c04e85b70b26171c006400780c6078c0598006921336cc63345f18b22023c18f8dfb004e31045f585f100be07fc4848c0b18f206d45e645f1811e0c7c6fd8beb1882009c2bd85790aea052413085f1181638040aa8e07189605e4207853718920d0c2908325188e0c543f74591811e0c7c6fd80270b2231045f581ff00be02cc2f88159181621644848959128238024acc043187d24261998c4890b3034406b8c7f183d17c662080b300be07fc2bc857504d630c4130814902c205746058c4b1212307a2c8c027011e0c7c2bc857500c6080454685f104d609840a4816102ba050c3bf81e311f20cfc05981e30b223024603826510b123e661d8c2b127a216609688588b23010c1008063013a16dc2c985c701fe003406b8c2a801b010c2bb80ff020a003406b83930b2230946d98c268eff2fa45f28bf5189e2f9a2f8ca8d004e023c18f857b0af215dc2ba815904c217c43bf853717e614844708bc3035625640e688f898f3010c05c81ab013a16cc2db858f0b2616842e38c4d8092237e00180fe8427084c04e477f8af614dc5f985210efd17c62bd85770aea078c2f888df18670744470c0c918f117c60f1826300c6010c619815111c206ac62680c90be20ccc5eb4c4d83c6098c0318577189a02ac008806d0dca12e40298bd4989b054463c8e149867250447081ab179203240188e1a91c315ec2bb857511bf237c47284ef0a6e2382546c027011e0c7c5f6893702b23034021820100c6315c05a8333128230847018a0981ae30fa4a0c5471bca381c09b80130476066a02ec02f0192017249bc20100c615e42ba826b18660984058814902c205746068c591842242619f812d1bc1023e01b80670126009c2bd85c5011e05240b0815d02b209ac5048909036a06dc0d28535128230246068c1904ca147c49b4941951a0cfc1358e17008625046198c2118822f3c06b8201016e30fa54ace19013925060218e1700ce07fc54a8265128224dc0f0851f010a31340948e0c952b010c60e8bcb01ae02e461f4a8f8ce2171a49bc5770aea24da546c26b0aee15d462c8c7b127a147c49bca95151e13d45464909941209ac03380931c2e00dc2a681a71c2607fc70e8465074a242424c819f03c224ec02189371876319c19e8940926f0cfc02181ff1c2e250460e8c3507260f4c49b4941817a09946f8493b9812305c05e8265067e001a484c54d074a242449d893d12820e4c1328c089283099461a493d84ca30ea49dc5770aea24ec4a084ef12793876135857b0aee152c29a846d1b6624241328c31187a30dc28f84b912b124262bb85751212243c277890a9c33171c33885b6941309ac0338093006e06a40d38e131c32119402b854d074a15e40e8804303562f2c5e48bd3179a2f6c132833d07262824537810f1c1938660d48057035606b45ee4e139c2e30cc6108c41181a3164100804301ae0cfc07f85c70b2616dc04e80b71c3d023e2e2803700ce024c01385790aea0984055826304d60cac6c88e1303c2385c04781a91c32386c70e8c41181a080402180d700ae2f3c07f85c70b2616dc04e80bb18ad387e02b8bce9c3b06a402b81d103563856021832b0be307fc70a8bd7013a1484109c5bb0426165e2cb85f09c3706a461081ab00ae2f2270cc1a91c06015c0e8815118b706ac5e441d183562f1a047c32b0af615e42bb81d1011e025c7008e03041e17ac2c7865b0bbe0d1c1a1853718b6054460a8c130a4212e451d81111721316e2bb8c29184e309429084b912b213ec0db84571859177e2ca8c2b02aa301a2cac15102a6305a0e8c32b0af615dc0e88c211882303406b85951b660d1c62a853718ae316425c83d71722251428e81b718b516560218c530bbe06d40db8bcf18b6115c16e80ff0b8617242c785950b42185c0278c51800a0ad22efcc530086152c0d3846d00ae2f3c07f85c30b1e16842fd8245046a06842278c51004a0b4402741d19c2e0cac00381d1036a38520e8c0571c29001e0ff8577041e37c42f58007008601142c78c0b1822177c6d981d10972304a70bc06100c6307a70ac0c101722f5a709c03700ce15ec2a6854b0a8e02246fb823b01be066c0d18da5036e0a642294e03984205446064e01983e05446054df780ce04f44bd4df38cfa170a6f0c0431c0526ae024809d1356168262ec393020d313e06b8043067e02f461fc09d183716dc5fbc5930b8e03fa2c8c20100c615dc19c84b9133607442f085910b6a027405e8c1d07ae30ea2e2c5790aea02840628de0812715e42bb81de804f024c0a485c5004e07bc627806303e631740fe816118fa1a0c60d804302b230fc05e809d0b6e164c2e3815d185e173e06b80fe81ab054407f40938af215d413085c50b9e30fc6c88c2f004e07cc62e8bf717be02e402081ef189e07f4031806701aa078413181ab01560cac0498df09b2304e47034c61804601225fbc5c5006e035402a45cf82c6171401381f30af215d46f045c597ee009c18f89a3187e02c402f85cf189e31840b0815d18fa306c6178143025a035c02186831be615dc2ba8e01013a03fc2e185c50b1e) (ReplayFast.packedGroup 6 0x3022611ca210b1e057405480a50aee38a41868e1504ee308a718cc3102562ff2717c041020130b6020801f185938b61c98c129c53024c0ae88db8246236c6174e1989720bf270ac5b70ce218542d9867d0b4209b4020802505a2013415a81a91c2930b60268c198352069a510c58f067a009a2c7c58f06760cbc0b08c728b1f02a42bb85750a3211546f582af02ba024c70b81490af2153460c8123183e30b4614815902c20b7460e8423074a301c61581b108320e4c2c781cf1441306605485770aea146422a8deb0292386463a816105ae30647148c7a9c33386471582dd029201040ac8c090362035c1c980510b820402715c16102b230ea70cc16105ba02a42ba85770a3211540208e2b036201442d0867d0c220ad41398e189c570b7405485770aea146422a81491c5638a606b8e289c5702a42bb85750a2a146c0208c15083206c41af8051135e1892714c041072604046d482b69c3715d42bb8e1a8b1f01042c74e1981520294020857718de36cc1868c6704da09dc70c4e259b6631ba638c393134931ae63580a90aee15d428a800697ef035c5fb4c6b9c4a001a2f8c5f118d60cd46384e258af63892713c5b3013938966f5853a9c471064177835e921324246374e199c32317a336c6810cda1512710c38d082a102270fc4190726288270ec0a90aea15dc19a833918ce31f470dc46b0a31386616882b49c2b11540d34e1388320d7a6f5c0a90aea15dc2318518989b01042d385cb18991a0e19f86829bcb2a3c2e9461b8c0a186a62dc1491c0e24da049c06b01252fee063822a946728cc0b34547808202bc2a345af814208aa2a3c073009626bc2d741238d56151c09181571b22362a4b4c5050af614ca4a0cde501b2051a2a3c6ab00d225a40d485470af22fec0cd894102452fee0348579002600ec01b8125024e055c0a346038d02180a5f3c041016e05340b380ff04772a3c2ec412397ce1aac4b481a90a8e09ac627815d0476048a5f3c6ab0aea15e40ae82608d5725a43558c2118b637ac5fd896903523142355cdeb17f625a40d486ab005e032c02b46ab92d206a45e4804117ce098c4d18c1d036202dc61681a7180e24dc2328463184a30bc19e85750aee211c355881d0d5a024c60f8201013a16cc2db867d0ce217542e3816d020a10541fa8e0d871a102461545b18c4e18142d84be79c1a01044b481a90aea15dc2bc89a3183a09845f380b7029205846038c2b0096168433e85c30c3a041407f83930012003c6128db3184e0cdc17e83fd15bd38364b481a9036230b40d38c2908ca0b5c6124be780422f9c700c0c703e608aa374c067018e07cc3744df78f321ffc07187449bd703846f589690352151c2bb8df7048221142b781c31792069c24d8465034230943ed803f05a2308a6fbc5770f3137ae2a3823a9bb305644d18547189e31fc6c8823b00260c7c0cd412380d215e40938123002603640cd81f3028d19de33c86768b7716ec04e4d8b93460c7a4b4c57712d21d925fccc07189e2fe262ac4a10a7530f62bd85369867158c1fc858692d315d42bb857912d209840d281b7036637644cac511000d25a60d282570366376c00349418476055c06c8126927b2374135402d805a030c02a48e582ba15d42bb85790406001c700826091bb03146fb48db983e12e4613484f8406213c00340c9814203246f548d99b162f2246ac35505ea31b2427c5790aea23541308c55034e080c13585750a9a11ac23188d3074a213c6198e0d11b226541c981ad18d1236610188d31c1a15341d285470ade13ac46c899d07fa264a46cce0d035a31a463a897507260e9c20b84211321234e2ba857b0aee0d2c29d8514909f236c2bc88d30aea2394101826b0a9a0e9446c83fd109e2504615484f821e213c0bc83db11b9235662a82030aea15dc2a680a902c2056428c826b08d6118c1d288d5127a25a447288db07fa23624b6c0d7134925a60d68265187923562ba896d11aa25a44b383fd1c1b06b463d4e038696103a62ac203000e15d42bb8c551c03069428881b71bb137f60218c4b188a21640aa8c5c98ab06946ed4c51805e0162627c0d918fd25ee05080a512f5084e2ba85770a22146428d832b042530fe61b814d182524de49b8c0702963022546cc31029a302a0e1c031038528e62bb8c471b663112519c5d9135f19c42d149a98aee2f546d98bd2934b010c04e8e19020d18063428600927709dc1944937829a054460e45ad8cfe16b247ccd7f0c791fb6220877f8a8a37f431e46e9806e0212372c67f0bc116ae0bc826a80eb052c096809d00ea16cc33e85aa8dc715e42bb8575147213bc51945f186720cf463145998c3602742cc85bc8b2716dc04e458f813a16cc2db858f0b26168430a8c51009916463388614811f0d0c209400d84e60e4c15c4007804e15ec2bc85770aea023c18f85910be2001c0a48261034a09ac0068bed181a380c0aa8e0718b205e42078c570686315419284b9062a1fb2006c00d03c615ec29b86e30a42147c0db8c748dc715dc2ba89a511f226a2006c57b0aee15d429b8bf30a4220f442584f51085001e01385f10402018c2c881a9011e0c7c6fd85790aea00340ac8261034a1dfc0038be5036a2f0c63c833317e5001e131857503c6001c1958333067e1b8c055817b081e31ca371c5770aea1ba437284f50dc5))) (q (q (ReplayFast.packedGroup 6 0x3044100896c89e7042c2ba857b0aee15e470d85150a32118c130853b18d2089417781b10ea9052e089814b000e0ae62ba857b0aee30020a5c2af07a615d40858113082601840208a210296268c27980270be218441008a13013a0ae46364a13821224da15cc273071a01042db86710c2a0ae4504c4550e5706cc0d3461181263122279c10b0aea15dc2bc85150a5e31d413082dd0d3608a20a5c10b07a615d4089840f1442024c20a8413071a0184020832f05ae172401384f3188e268c1008c37029625b460944f38082044c1e985750216104c1c6840f082a0b5c2e48027065e01842bb857904e60acc30886150cfa19c431085b706be0d6c18a82f509e602740888a1289e7024c2ba8577040213cc5f5872b10b3031c05545c9865e15d42bb85150a32146c22a85c88dc715dc186c06d0619172615b8d8f06bd170e28d85750aee15e451e84f10b91044e1e9834b000e0f4c1a381130696009c19580610082268c61a814b012631142e18c1082270f4c1a5800707a6044c1a580270656018402089a31872052c0498c49182a170e1008a0882270f4c1a5800707a60d2c01385c304020d0c19580610212010408989a3126e2824609411382260f4c1a580270b860b5c371411387a60d0c08585750af2043c089885904c2268c1318c3717ce304a42cc32b00c20f4c1a580270b8608040208111013a16dc33886150b6619f431082d70aea09cc2e882b3071a102420a835f09e22fc2371c5770af212e450945c387a60d2c2e180068b9315e43718a348b870f4c1a1832b0146029c08580410aea15e40498c4704e609844d1826318622a3460580d717ce03fc094812d1c62170c2e48beb006a19f432f80870c42185c1878858981f15d42bd85770666167c600cc010a2928860368577061a09dc184857b144202aa600c51908c614ea42cc0410aea0b5c1598e2106b51a0e2ba83470826103c055839b019a10921e9c57710b20f4c3418db318ce30046078c23029630ec4d18006984731f4100833d00c2010404e85b70ce2171c2f04c0f817631ca600c3d30126312a5fac5cf18292fc62ba8577147313b456f4a2f934630e2510c0c7065125ee2bb84ef09e21b8c08788c490b315dc1e9868300da36cc1a28309061a319c187826d04ee317c1688c73065e02ec2ba85770a2a146428d845506ba363c2e9468387a60f5463745d1865a010413985d08ba701042e8c2d70569045e08b809c8b4718841ae458f83fa31e208bc5b7135e0132085c1590215043670d8c648217042c05d80b71871042e0ae80a90aee042c0868c251b66386c714410d82b20584086815d0126385c0a480410b1e168c0138201181621642e8811717ee174a2e8c0930b46163c0138201186231ac2dec1290b79168e2c7810b0d0604340ae80931c2e05240208577013a16d433f85d10c3e009c2d18117001e035c6088c0b1b6628ba2d1c15d0126385c0a48041013a16d433f861f021a31ac2bb897b144236cc2d1800f01ae28be70c8c128b4715dc5108db318d625ec0ae80931c2e0524020809d0b6e19c42e385b50cfe187c08685a3181230dc70c8101071a28ba2d1c5771b6604a40ae80931c2e0524020809d0b6e19c42e385b50cfe187c0868c6b025a38cc717838d145e38642d14a2f815209b41604a218252042c6358c35025a1ba45f7497b8252024c61885bd825a1ba45f541698b7a0272086c15902c2042c0ae80931c2e052402081690d06163c0138201013a16dc33885c7021a17862e78c16821b0434049810b02d205742c7802704021a0c70b81490aee0f5c2f08db3186e378460945e1821605740498e17029230d46f08c10821b05740498e1702161a0c0a4804102d2163c0138201013a16d433f85e10aee04a4087810d12f6319a086c12902ba024c70b8c6b02161a0c0a4804102d2163c0138201013a16dc33885c70aee0f5c0868db3186e04b42d1c6e917e10436086810f029215d42bc8c111c5e0fcc1fe8423145d163e0858683015201046f58e1b0b1e31a43128c65036219c417785a300a11a0e054857714421a0c6338e1d1c49288670d8c67066231924bdcc3b1b6604ac0968c6f18022fd425c897b03c2074a2cfc5770b3d163e08580a90aea15dc28a8deb1c36146c6338c3518d2388c632416994720f5c625410b82ba024c70b81490082163c510810b185e307c61182010139042e0b08159021615e46078a210b1e05740498e170292010471b809d02d238ac06b8a1105ae3052607c1611442163c0ae80931c2e05240208027181e02741008c4301ae302a085c10b1442163c0ae80931c2e05240208e1502d202740b08e37855e15d42bb854d074a38dc013416982ba024c70b81490b6616d433e867f0baa174408b80d71812058460b81690832305270aca210b1e05740498e17029201040898c0f013a0584621c093029202a405280410aee009c1008c0b18960e4c1eb8e2f188e1724186865f04da09dc30b82b305a2310a607c1610b6e19c42e381490082173c51080a9014a15dc60b83d718260c3470a8277181d042e087810b02b238ae0b0858f004e0abc04985750aee15341d28e2b1c6f08046058c4b07262d5c27c8b5c9c5731ac0948a2102ba024c70b8149008202742db86710b8e38ac0968e331c5e0e4c71ac6e917e938ce3748be49c5705240208e2b18ba) (ReplayFast.packedGroup 6 0x744034810b024e03447038129189e15d41308263001e048c4d182f70b2a051c10081cf0396009c3d4876f0696020c10f84230f461ebc46a87aa83a315e4085857504c2003c09185770b32307c0fe81cf039630844d180ff0a2a08a410f86dc81ff30a460e8c070af215341a5834918560e942118e1f1849011e08585750af2098402085f100d2381c09380d10b9e09ac0ba80ab0656011c04e806300ca13e2023c0410b6616dc33e86710b42171c07f800f0082011c5fc8c0d03a231822e7c57900d2042c09380d11c0e04a42ba826104c6024c02089a305ee1654051832b00c6383c04e85cf181117c6049800f184e166470b8c070be2308463c832b066a386c61245f1821615d42bc826104c6003c02089a3183a30a4196809d0b6616dc33e86710baa171c0b68105082a106470645e186960ae22e7c04118351726290835c8b6b0d1415c459f883e0e8a17bc57905ed166600788da8b2b302c5f38c3085ef01a4703812701b202ac06380cd028d077e0078c1f181615e4034810b024e03645fe8023024601041a2834b069213e462581df05ee0b5c1c9804b0566163e6f385a083bf15dc2bc81df188913e62bb857903be311a279c04100ca16642e8400f801e02e405d8c57001e02ec05b8a2e821b28a4309400f821a001c086800f06560ae2007c10d000e13cc007810d09f207f403082b9182a173c2e480d702a231c227cc00f0c2113ce007810d18ad003e086800f06560cbc1968c0e801f0434003800f021a0184084821301260ae41a583490bbe30442c78c448427314c1a48e1a82271164336864a801f0434003800f021a0ae2007c10d000e0d2c2ca83450696024c16b82af021a044c08580410aea15dc2bc854d04c2098c1d284f3001e07f427c8b57039e287a007c2d7021a0184020809d0b6e19c430a85c7001e13e41098c79182d084e1098e2c89f331641c98c0c89e70abc6258c47181609cc6fe83930b9a186c15942fd8aea15dc5cc8b9109ea2e2a109c061008202742db86710c2a16d433f861f0b6619f431082d7022615d42bb82730ba20bf41598455071a1444109851b039a0d7c20a8a2c821b042c279832b09f216f408680270672167a2dec4f906560cd42cfca2118d913e6195832f06660cb42cf8e1b1442318a279c5bd09e6024c030804109f2178408680270be231222f0c061008231242f085f1840202742db86710b8e01045fa45e198ee173e1a48c6489f313cc049811300c2042c2ba85cf0bc2009c2f880d709f230042098611071a08044d245e18af2042c2ba82610aee14542978229044a1b4c63a45cf934613cc049811300c201042e780270be213e46008343189231b410085e089f30abc2a683f1074a13e22f8c4f31829178604e810711a616d227cc0610aea15dc06b839316ae2d7427c89a48b9f0abc03085770a9a0d2c2e48423074a312460a8a2d01ae0e4c5ab81cf134917261a58c7289e713cc2dec9a3142513ce2e7809300c2042c2ba89a30b7a172427980270bc2104c207838d0be117860308041189617841008a948b9316f408585750af2098413189a30b9e024c089857707e228d421180271c36145461a822908321c6a2dec10b0aea173c0898061008215dc16b85bd0dc217240138c230402103c04e84150b6619f455d8909157d17262bc810b0aea09842bb85150b9214bc114822518f61b4e0d886d28dc316f4157810b0aea15e413082631346173c04981130aee15341f88a3508460e940138a2d0a2a08a410f8721039a1b822e4c2d7021601042ba8413081e0e3420a85c88b9f024c030810b008215d42bc89a304c2284c1318be517d6009c51a8bf1040202742db86710b8e17841a385cf1821178602085e0946b01840208a3d040202742d985b70cfa19c42ea85c70b9e28d251ec041147a302c5fb85d897d701041a5834918ce304461a84190b9e08ee11d816c97cb042c2ba857904c2098c4d18a130126044c030804105ae2f940138beb18020d0c2de8201013a16cc2da85b70cfa19fc33885d50c3e18542e3800f071a102420a810702da30da083c2731c31003e159800f04e6041c60945bd821615d42bc826104c6268c0498c311816035c2de8be69803308c6254beb85ae0abc0898061008215341f88c01074a080404e85b30b6e19f433885d50c2a2fac1c98a35946a30225f5c5750aee2faa5f2c10b0aea15e4130826313460d2c5f28c3b182e035c5f38129025a38d25f2c54d0aea0abc1a583a51346108c509809302260184020857718022f9404e8a2d039e30b65ca8b7707f22d5a516c5750af228b451183f9143d2f961a289a3142601042db86710b8e2f9460980d718b92f962db86710c2a16d433f861f0b6619f42d082d7021615d42bc82610146029c0898061008215dc13985d105660be422a8393061e0c542888c2d17ca087c0444c018a9a0abc1d284231862302c20c839316a52fc6625834718892fae5ab82b709ea2d7251ecc31146b10640b6490989de18841af48d38cfe187a184c06d06110f4e2bb8331065a2422089c113029702dc05c80bb145e315a089c3d30aea15dc089814b000e146423188d2829728d40a583d30aea042c089840f0826268c632839b084928d60a5811309e6001c08983d30aea042c209840f029613cc013833301260e3403089a3142617c6212839b188a)) (q (ReplayFast.packedGroup 6 0x311e0ac80aa863b0c742bf4c45819a056c05542c786920b1a621c1eb03ad310600d8c211af603da61fc48709022b5261dc47908fa11cc5664b8b86ce2e2a222c42b088930e661480ab00d2094261bc3150622330261ac527186315c433d4c2f89a613641824c2b818a331a614c06b0155309e26c84cc984b034c06b8cb8822b054408a8de50201308e01f801c984310dc2a84c1d843a139c03e81fa98370cf422b82b4982f148410a4c1587360d1c1634bf986822fe2609c24f03ad30460638088981f36042c34c0d8106051a605c4290881302622d8c078c3e18f2600c63f08811fb621487ec81fb12242b540f981fa004c07c4bff89de16125fec4d50afd2fe613e82c297ef10fc5fac6410cb10ab626e853a85470a8c00a82ac97e709dc1524bf18aee15fa5f6c29d07112fae2a78453007e09e41524be986ce0e1a5f3c6270bc52f962ac857e97bf0e9c2104bdd8862132a5edc55915292f66112826a97af15540ef4bd581de0e225e9c43300392f462838bcf884605c60bb817101552f362ba81ca9797087c1354bc9894a15ba5e3c5550afd2f1610f8536978719dc32c4b8b81e20e1a54ac4db0afd2a3603380c5015516b6009819a80e7059c2d68072927700e404345f1861224ec186439d868e055c1ce85f102ee102a51ec043072600346d48100947710d42654a35804a0b4415a858f009528ce2738326945f147422b84fa945b154400e8433034528a606c8157026e047a510c2eb0ad2125a342c4d70d09287e01d80fa942710ec2a849a98806108213fc28104fe15424bdc65f054924de1b383849213141c2c648e586920b0a46fc5310afd236e26c84d091b310c422948d58a02133a466c52f045d232611587a983ea15fa3d1c1f70afd1dbe128826084ab0954055472182c23672370c43509a1140e28180aa8dbb137c2bf45d7807e0a922d6c5ad0bad1b4e32f82a88d030d2c34046ab84ea0b02342c43109a11a062c585168b7f16fc072467f84ea0e6c160467d8aa615fa2dfcdf30b7d19e61c981008ce318ec70845a38c76168a337c58b082519ae4d7804c8c6709bc15a45458c661512334c0210b81197e13d82790aa1170602485c101a907e60fc857e8cb7100c2c64655889a15fa018c03100a9194e2b4824680eb02c403a402f805e0152279c33509e50cde1988e12820f0194083400d866e0032328c46f1b61193e01d81a08ba70cbc2e9400f801e2362326c2ed1b550136020804c80930104024404f8082013a025c041009501460208050822b018408a407780be01da08cc06102310ad602282b480e7017c03942fb80ca0bea159c04505650ade02282b68203010c08041038086040a082c04302090be603282f883a7018c0e946498cf21932318c6790c61190633c86408bcb1a042f246438ce2194231dc67d1c4d187633e865a8c1b19f430e460b8c1a182a2fcc60d0bf117a630685e88c6718ec319462b8c7618aa31cc6690c9d18de33486428c231a1430846278d0a195230fc6850c91181630286268c2b18e432945ff8c7217fa2fec65f0bf9176e32f85da8a8b19bc2a246118cd615121f7c63707dd074605b804103a1035606b804301a9030e0618e0a860b01b4182408d80ce0232044c06701110c1e0368306861701b418544cd8aee13320ebc06b03ad16362ba858c870f155c1c344d18aee1342043c067010d021603380848117019c04544538aaa114a1c5c55707150e162ab83848713155c1c444cf8aee133a269c57709a5132e2bb84ca8adf154c2b745f180d235f2090c0690241047e034811e824b01a409243d3865e0f4a2f0c00f1351177e13e8da2830b00cc0c245cf801e2f7a2e3c00f17b5170e0078bd88b73003c5eb45b7801e2f522dac00f17a516ce0078bd08b33003c5e74595801e2f322a3c00f179513e60078bc685fb003c5e242f7801e2f0a109c00f179108160078bdc83bf138c2bf41d1946601220e7c4390039072e26c857e8297052c096812b1989052e67081311a05049e0188184812b1aac2ba8577024e02542ba8577021e23344bd88c8812b15dc2bc8094824f2e5417e84f11711048e0188d928217042c61c80b517d1042e05f80b117e503fe23d8dc0813b16e404e4057838a015a04ac5c31475011e0078bcb017e2f5a007c5750af2042c023826104c6003c07f89a3126e02541a182f681ff03fc007c10b0aea15e41308123001e09ac09388e51bb1049e00780070216048c0348e070af215d4130826b02ea02ac1a58047181a055462c400f8246042c2ba857904c2098c04989a305ee003c04a834b004d048e0498047126e177c2cc89a30bc1003e023800f02462a3425c8c3e812b15e4034810b024e03447038129008e02545f3815518750256604814f182d011e023809501ff16d40034095808e052c08585750af20984131809300da268c04a8e07024e173c17b812901a20d142ca8201004d025608580470296268c2ba857904c2024c2bb8db300da003c0918041184a385c60f8c07185216f416b8095013a08040e78c2f01fe08a428a4095808216cc2db867d0ce216842e388df0095011e0a5810b0aea15e41308093008e026c0e880691c0e313c09484f9000e09ac6c88175063e02ac04a81fd109e18440ef820511ca1d7204ac095001e048c5ff8c4117da084c62b802303960b5c2a344f98af2) (ReplayFast.packedGroup 6 0x3b961a2851892a308f44a84ee384a205740904ee18aea15422a2c23306ca151276fc16510493b762ab8dae9db7155c70c4ed980da35ec1c2838704ee358e074801c96d72e4c5de8b6b177e2b746b18bb69daf37945e18eba9dab120424389c49cfb01b400e80f51cf93b4e1dd87d69da312042418adc97ab0a7c5ea4ecf8cb219047084ecd82f238826b1c4f11ac53b2e12188e8921f08fc120890e96ff13d45bf4ec9802a0682763c23f0f713b1611f8a849d87120c52347c5847e1f12760c36d00392f1e2bc8bc69d7f08fc5304ea99d52276275ec23f14fd3aee23c8e169d73153c1cf4eb7891a15aa75ac4f108f225d2759c4810a4d3ac61a285149d5f0f6c4fc4ead8cc614926b1c3fd1ac53aae2b084f10b053aa61ed89da98e310ac6384ea79d4e2d1a6b1c2b11ac53a9e2788b3e95ab13bc27a8ad4974313bc27a8ba0968313bc27a8b409d4b038c3a54ea39b361542750c01d0ca30dbc2a8464d8ca2193274fc3fd16bd3a761b783a49d3703042d14e99847e299a12ac21f1d2e0c3413b8329043e3a5c036807d04a93a5e1a285369d2b09043b24b4589da2d12749c2b108b13a46277848112e527b6705856b0abe27b2569cad315b53a3e1d38d969d1b13bc4ba4e8b94ce08fc5a44e899786385a743c4831c250ea61da83b707522ad2742c3b507521f4272fc6770ad5392e1da83b7138d30262388c089c8f15847254e3d817638f260bc0c1182d28f60aa8a3c945f0cf451744f3817613ca64ac2dd192939167228e468233054c08c4e158aae385261fc473187d315e0ad8c56822b035c08a4337817e0cda083c335020d0036022800c9caf00fc72f415f82be395a741c4711815015e06580568b8b031c2e24c1f80c2018c0498c1e9d0315e473fc15d1c092f7626b8bdc9cb7057c72d4e5388be394a73ec277071139ee15383848cff0d1c33f4e798786365a73bc55f0ad539d62b185829ce7128c2b74e7188de15ba737c49b0add11de23b8c0a9cdb004c0d04c2f985e1332693c34b02c2162c2074cd987ba33623c2c23f0f0933661f583e91115317666c8c5d1a4d39ae2b2855f0ac62eea734c7391ccf0f741f487e68e731fdc1f087388923120c2484e65890611ec2468bae95b30b5c6a74a3995a628e456c4ad389e213bc5694e43885e11b266ac4790fb119464ab8650959f1ed411f87888c9b255c657864d1965255e7218cd492231244567848f122d1246248848d12ad0a4e149829112212c3e587828f15a530ee238848309022b5a564cacf18762b22731c4471cc3368c2934e5f838207ac227819e9cbb197c00e49738ab625cc2c14e5b81ba378a72cc58d04c1395e1a1840e9cab136421c83030995232606688c8981310a460584f11811394e0dd81a6807300e404241c581960712629c12918a501ce05880729ca30dc42a84cd9826604ac66c467982aa19e26a7cd4f05c60ba46af4d4f9a960bbc6a74e4f879e0f341b38388992b0b5464a4e4d98621492725c4f108b139262788c4a85b30b641728c9c9c8f391c6a682f11a9d391e17382e91ac1391616882dd05b6355a721c2db05ae0b746b54d2399520b346514cdf89c215fa66accd505da0bbc6b04cd59aba0bc46af4c95859e327a644c54f074501d60308074990f10a421f45438a86348c0988cde8a8704cc0958cd48a7f150c29f839497db0d9c5f64c8589ce020c194496d82a225b2641cc83191232040968c869907320c64281311929320e099812b190518be31f862e8a8b10a42a24e4189ba114a685c3611b91323616b82e31a15322e64682cb191528d61378a349c7f09640c145458aca15146e441c5838a016a71ec5a50c2e0b5c1598005009538ee26384c908d938e613782cd056519ae33586249c6f00cc02c4e359b4a0b0a719c46518b138c63a48733047e1cc2717c0a90146060a716c50b086a11b2715c1ed03b613541174e298146162c28c43d784ee0c1208cc3d7023116ee02181550b75389e1b682850aa138962ac8d849c4705ec2114e218286051c06c8de29c3f100c1de84209c3b19d470dc63f087d38662bc857e9c2f15742b54e1586ce1542709c2911c2310ac21f4e0f851e121c21f4e0d8aea15dc28880269c17156c2b54e078286050401a808897e7114c01f8bf29bfb13bc5fbc42b17ee12ea6f5c42b0c7a189c25d4de589da10b425d4de189ce020c0fd4dd9840e07a26d8c03901191b86036806b0dc136ae272857e9b4719043324d9386a614926c8c6a307e61a926c0c22f04d50f061e08d969afb0f843514d1f9afe1612671c06d00d61a1403380190022136467148d589aa2352681c4d109a6135428b4cfd89d61612679c4df18f5338e154832699c30fb41f087108bef18dc2fb4c6980ce01ac10f8c6899b712e42934c7380ce01a46394c7d877a2fa263dc06d00ce0c9263bc42b088131d60e68c6780d6319c63a812d026233f263acc6700ce01ac65e812b19b531ce0bc814298e312142204c6f89d610ac0e684bc98db1a3c34a80e30d3d31ae010804888bb11742a84c6989c207ea633c06700d601a46688d1f026633ca631cc6304892356036806b11a9319624484810db5318e2ff85a698c3048c1354c5f80ce01a40a14c5d8262338a496c4dd0afd244e496891d051e244a62cc1b7034d315e20f841098a70574127811e989715842c24c49819a)))) (q (q (ReplayFast.packedGroup 6 0x2cd6246876687532cd41d48f5f10052cd659a8f6f16c52cd65898b351ee30ecc5524f6f875a0ee45584f6d80d236da5b1cac507562d8a4fcc9f9076227a27b5c42d09da12f27b4c0f11b953d9e1ed89c09ecb0d4c7264f638f260ec43c749bb818e08ba47ac8f513753d861e683849ebf0ec41dd87d09ebb027c052818318bd047608e8db69eb71f541d988089eb301a403381449eaf2a0c1ef8a5c9eab05040a280c503053d4e143801c9e973d2440b492d8aaa24b279acf4b1e6a2f0a7a8c20b14dd3d3e1fc8a6e9e973d2c40b4f4d932e082c5a985630b0a1a2c2b8852906a62ae27a5cf351e9139d61fe8e749e930f7c3f44f4786ce0efc1c24f4589e211e42924f4389de158c2c24f4189de12ec29e85848c13082c2f3860903d201bc0a3816304cd3c9e79f8f269e6b155479a4f3f87c60f6c5924f279e2e2cc273ec2b11c8d2b6e7938adb16ed2ec613b830a960b0d9c73e4adb87be2c12565cadb090212345654adb9762121c56d4f3d90520f6c40e4f3589c63862793c3e507b62be274cc3e71e4d1dbe2bc8e1484ab09543b78e991e693bd61f283db15e939f61df839e8edf09542ab85790ede108c74c830b0036005414182771cfa0e2409b857f09c236da3b7c76f1dea2c2679e83df07b62c2279ecb7b07ca2bf22a0c54104713cee5c283db17393be61fe83f516c522f676c8b7b07c222f276cc3db07ce22d23b7cef5061224243b74e8993ba2f0e1ed89e187ca1f9a4eec9d107be27ba3b7c2531dea0c2c13b8283061202a412a85570af21dbc4ee8ef506160a0c00a82550aae0bcc4f088691db20e9c3cf8e891dd21e5a4f0c2551b66277477a8309068a0c2c141827705e62bfc4f883851df23cec77b8bc313c13cee4ff83db13e53b8e77180d904a127f62438ace93e327c41ed89fc90d33cec43483e113dd3cee1ed83e710cd277612989dc95ff3cec1ed83e515fd277612e8ef5061609dc1418309015209542ab85791e7a1dbe21189dd071204dc2bf84e103b61dba79ecef5047e296279dcb0b07be2df252ccf3b14b20f7c53d4f3b87b60f9452b4f37948e3cc624383bb08823bee6c3856a90ef21d41ed887693bb02a44ee4ef584aa3a662ab8e8b89be38625f3c4dd085e126422949e1874e373c56749dd814619660be8422850b0a24070838884ab0a1426f8ef50cb2277414284df164a09544f08be707b62cc24f0c65913ba3a2a12ac65913ba2d2432c89dd13c20a1412a8e98850b19644ee830b050a0a0c79889dd0cb23bec4f04f319e622d224eecf3709be3bd44ee4f3996460f7c5754df589ea3bdc6fa8c4a9e6f277479ac30b05060a147984f3387be2bc2798c5530af2154212ac4df04a9277612989dc978b0d944be489f89c22f1244ec89d07b60f8444f489d963e0f9c44e4eef94c20f6c53149dd8cb21ee432c89dd10052bbe1ef8aee93bb08fc4ee4ea996520f6c59a49dd84ba19647548bc713b93aa632c89e513ce3aa44ec82f31e62137c2118421074e3a244ef8f330be23bbc04183e110c93cce26f865913720d1429984a11d953a2677b84731d113cc632c89d91e5f0f7c4e54ea98cb23aa2796c3dd17253cae26f867c8cb3097432c4f2989c238625e3c4dd178d388e1f58e228cb3196426f830b002a138426e81a29e470f741f48af48cb33bd41f586591e460f744fa8b93116237e475e4f2787b622c2791c6591e2f0f741f18b769c470f741f188ac8cb33bd432c4be79bf2388a32ccbc71e2e0fac32c8f0f05e63c8c21184211dde0e9c05183451d2e14cc79383dd1e5226745c288b517ce05e427a822b09422e32794c46f1c1619d431f823f1e5605e47944f2b9c4621d2794ca471dfe29f2793c3dd17363c9c45b4f2387ba0fa466c842315fa05e47914f1d87ba0fa457f4f0f87ba1e42777c06d061a17c400a80c5179e021232ccf1707d60bcc7878eef1e52108478e84eb068a17c404183dd115e22d421584bb0cb2190477f887e9e3b0e9c5e285370a66086c23783dd1e3a382c33a863f047e31dc53e4f2986120d145e283dd07d23c8c78c4eef9e1e3c5c1f583dd07d227c44fc8867139e020c2f8832908420d1414483a70a6611bc7778e109e1f3c5c1f58f0f07ba2e6c45b84231e4f05e47624f2589ea15842c14f23847e295a78bc2531e2d3c861ee8b849e37121c4e04f179e2e3c6c78fc3e307ba2dea78eca83047a252278dc3e307ba08fc53d4f1987d22bf278bc3dd07c627ba78ac3dd07d20f8c5794f1387ba0f8c5be4f1187ba2e6a787c3dd13f523d612188f49c47388c21182691d2d3c3606280849c470c3400a85f11c460212785c3e9112d2fd61d3839e97cf10ac25d8bf517cd3c265e184ba855f0abc22c4f07885a13d474949bf877626fa782c4a70a752f9e215844508820a2423783290a6614ec03784eb040612ec5f381e89e0708a41354f01844e02aa77fc4871c253bf61f68ae89df708fc1298a66811b00dc0464ef98932390a255c4ab0add3bde21684f5097533f667e85329deb154c70c48879dea3bdc44383e5113d3bde1f383ed15cd3bd61f483e307d62232779c037010d229645283ed15dd3bc62398e16920b09044824951847e2542777cd871c153bb62af8a789dd70a1421d4e8b9d162782492c23d124923fe12088fe94b708fc52d4ab3875a0ee45594ee98af23082773c4f51895) (q (ReplayFast.packedGroup 6 0x13bc7d743639636262c5358b4d0ac60f64594428b9e222d4212ac4df064a09541a185f08213094c2bc8f2b05160f740848a6716962d1c58b83fd06ca0d8c2418b170ac6261c10585870d0e1a24345863f0c6215c42238395059614aa1b1c3dd154d04261ee85791e5604241b18b190ac60ff41b28aa916262c642b1858686c710ac1ee84ef0c0e120c31485270a4a18d41b1897d0ac60ff42c186870d1218fc33686311c220b2c29f46358c12082c52f462989de30c41e88b1e8c1313bc2b183fd06ca2c4c2c1460787ba290c550896f0ac60f661fe8a70821303f42bc8f2b14da263458e8b4f04160d9455684830c0e36dc084842307e231dc31e86470c7e18d42f4866307b2336c6bb46078af23cac5a7848314da2634105816304ce181c31f8c76851715e4795828b16ae29fc5928b9106c22aec1488483133603841bd86290c6e111a145c60901fa15e4795828b103e13bc3e98e87090618f431f8d7f0cc6149c2c285631ea2263a145c5791e560c3c20a812907de2c445308b270c1a3df42778aa30906149c3318c31163e18fc1ff8e1105160be2304c5791e562d745ca899f16562a145cc8361157e0a4474386450c8218ac1bd80e10c112bbe05184129407280c1ee8aee94073c6459449f18efe3a0a20dcbd10b190d8e1b18bc481fb03f479a882504a6106c07e8f3507b63d3c53e8f69047e27c220dc0fd08363cd479d49c99392383c4eb40fd84a63c6c501823f01fa1efa78dc0fd083620b277fc5511d8b10dc00e4b138d0e1a2431f863118ee3ee42224a7189de082c34685829407280c07e8792940b35fc1fe858694073da407e8829140603f44ed4a0384a629c45018a0501fa04747b685791d8a2c4c77f875f1e3631dc31e8d7f1dce0f747984f1b962615642398f1b104d3cc62ac8b2f1e373d347da4eff84861efa762c0fd102d2c4e7b78f71162529c65018a050ab603f459b84870fa9281653880fd1ed209745024ebf852e0e22538c0fd04ba265a501c0fd083629c45014c33807e067a538cf6914e103f61ed80fc93f308fc12e87ca81fb094c07e48eb939e383c4e046779e36382c33a863f1dfe270207ecfbb1f6e03f447587910cee156c2bc8e15084e3cc411f8a468cef3edc7dd86770f2123ae7dd8fb713f23e4a07ec0fd11d63eec2ad823f14fe10ac79b49f987c63afa475c0fd1f7619de12e8ec481fb3eec7db841b1f7e27e44f4855b01fa1a2461940fd8cee03f477888eb034a27ca7dfcfb704ba27ea7dec25d10993eee1ed841b10413ee616783949f6f3da47a74fb5831a00727d9c3db0fed3ec611f89fa9e9308fc4f34a7194e23d227d7c68d0b093eb626f83289f3b0f744ce4f4d86da30827a4c41b1d513d0e1f18b3a9d9f120475dcf9d1aed347e7678fa096e7122459bc56b1517361c63b4a7188363c7a52cc3dd0f7926461ee8b728cc3347c330441b9322106c79a88249323106c4148991083637544eec81707ba1fe24d0c485041a398463b499184a626424cbcf13166d264620d89911e92264420d825d1f5a277457f8a5915e6265c5bc84ab1d75265e20d84ef1e99264620d825d0af23cac5388997105e2a2c4c889a10ac60ff42c386870c7e31dc2418970951720ac10584ef0d1a1624543c3fd101129c65458a7b14e22a1c2b183fd09de160c343863f18ee120c5244997932e2de45be8f43041613bc346c42b0d0e18fc2f28657088a07a434684ba9e872d4c5bc8f4316f93eb67b48fac9303265c1ee89809f5b3cd46e5803b033e06dc7d5c3c70ae53c5603680aa97432e8478a8ba88837094c20d4fa587c62d2a7a3c3bf17d123e62c188f918ed27860db856e88370f6c4f083db08363d741f187f7077e3d1c5f480e901de0a5c00e4f4f87b60f8c3fb441b88363cd4761c3db1031398e2418e628d1b01bc14482f30645106e20d852987b61de220dcfab0af23cac76183db103e0f6c4038fa704160f6c2b1881d09de160c345868d0ae2182c294841b04cd2d661fa83f916b13b0e2bc8f2b1e9e3e941ed8a7f1f5a1a1c31f8ec318ed3eb65378a7f0ac613bc2c14fab84ba3e8a7d4c3db07c625fa7d3c3f507f2201a7d2c3db15013d3e1fa8f4e9f470f6c4114fa1885612f27cfc1e71f3b31dc7cdc5e90c8d2d8e1f18b629f2b0f8c7ca4f9987c60f6c5514f979b4614aa7c9c3e31f253e561ed8b2096470f6c5914f9387b627624cdcb8113362e4422386410c113e4623a8c0a9f1f197c1534f8d84fe0b227c5c3a107460d1c20749ef93de1f3a1d5c3ab0fa93e261b68d889dc30db47704f8785e60c827c2c34306113e0e10485269f030db42a84f7f85e60a2419043ab875620224f7c3af0fe9276e4ed83dd13dd3df6593820b12fd3d161ed83e316553d06105852696172cdc1f48b0a960f0fa45834f1589da2e8a75dc23d128530c63308d7f0b112c7e33186610cae35fc7a049cb87c60f944e549d193b60fa44e8430786860c1a573cf4518623aea572cf1515c905060a08145018a0222572cae707ca0f6c5724ae795ce0f7c58f4e4b8aaa10bc2a84aa595320f945524a63876e0ee43ea49c79efa298a4dfc9bf138e280c1da89e4937f3dfc72589be9eff270c1dc89da9efb0eec5214f7b959e1f7a7bcc3e307ba29ea7bbc23f04821d4a7bac82d0fbe0ed44014f73847a1da2480c23f048224025b1c3db164d) (ReplayFast.packedGroup 6 0x20c19249c58f96213411f879e938327045288a6b076a2a224e0c9c707720edc524499b8f220ff43c7499394b21ee24c3cfa7150e205a4b3ce8513dd258e41183f3102925863ce8f730f911d3e121874e92a324cc11e89e4920b036c2a848f582b20982474c23d0f951a3647a8a068c5303640a1458792a2241454441718aaa2fc203cc171015601e47104527880a0e921bac55d16d1095626d8bf0827323a41d687ba823b094c08483a701fa047426f842508421dd409c8db6823b04241d383750a4e047412a8f690f3208fc53983b31499095608483a7023a365c422411d82120e9c1ba852704ba04747b4862904aa161c1d9823f12c5161e11f896084ab259c1d98964823b10ac08483a706ea149c12e811d1b2e264c4bb8255136226b42b1848307fa13bc2c3858305be386c34345278a4e03f2314c68d0c5208fc4f583b3138918a611f879f0c5227a41d989c08d1b28b4346855b18ee18f46bf8bff149e0ecc53a468d94a60ecc53c411d81fa04241d38375023a149e4e98c7c823b04744ef8848823b047412e820b13be0954426852709de2ad43468e74823b04241d3811d1b2e2a4a08ec375130e03f42ab811d1eda15e45028109133613bc12e89df04aa294453b84830ac60ff447c499b874e09746cb8a96930f3da41bac10906ea27341ba898713be3cb24c3c109074e365c5a443758212261c3b983a713360ee412e87dd09022964105837507ba3844411863f09de198c759499b84ba275c4f189e7133629a24f3c9e7090229b42ad89ed98ee18f46bf8bfe930f04241d3898713da3a3c7ce49ed9b2e262a4c3c9ed02120974747898693db04241d38d971005279e3148f4893c7278c5304629841613bc3148eb293bf3a3c08449d781fa372c4e9c9df1b6d1dd619285f105fe36823b9c77507721dca4e6c7ff07721f6a4e4c775075a1dda475c8eb0ced26f65598aa707662c5a475c3dd0f9e0ecc3fa48e994860ecc52f46778cee0ee41d68aae8cef2c441d98aa28c0f0a5c6d2842102c2104a08dc82107ba200a084c25311d6273433b81090c0e046c47489bd1391273633b810901fa181c08d88e9077a23ac4e4c5571d1627f44e48ebd07be296a4e4ca8b13e923ae2c0867713f2046a33bc1090aae181c745811b11d2097433b89bd11d627b43398d7f01fa10841f88dcd13ad23ae24388ea937b155c07e8e8b0af2279a475c5571d1626f233bc0fd077a26f44e9848713da19cc33a863f085627244758e0f0cee27324dec9c107be26f24face0b0ad608fc776460794ce046c12e89f50c0e27d43e2811a8c0f08fc30387ca94cf046c4fa823f145b121c2408a4e93eb046c47487991daa09743cf8e8d0f35279e63e836701de3e3c1c2411b8212155c4f38e8b02360e524e9c9d307be27d24ebc9fb07be275a4f3c8e90212155c07e85791eda04744f38a0598fa0d9c0778a2c93cf279c08484e91db5279e08d884504ba046c12a87c90fbe212442685270f01046e6cb81090aae03f41e1811b1d160e5641083df0fe104de2b08b66823704747b6810901fa09742ab85790afe13a408d8bd504b60e5412881371cba0e2209bc3bd070604dc09d8423011e0c8a1cac24f1b6d046e2bc80fd0212155c2bf84e9023a09741de836906fe36dc08d8395028e108c0408da508250e5612e80fd02120ef41e1854f1b6e0df420f8139064636cc75889e716d603f408483c30a9e0df41918db313ce0bcc12e83bd04aa0e547de49e7834a12d423649df826e10924cfc421084a101c0b8497f84ea0b1225dc42b097523a67b48108903b11d45dc46778ac62812304c4870912120448c43959bea2d9c5dc860915ad09561ca8b9a8213094c08487ff07ba2072084c25507ba267c084897f04ba09544748fb1047e19da4cfc10904ba09541ee8a850ab6267c59b48e98ab23a2c733425584ba25fc0848a6714fe04244f18255047e3cba12ac109047e095403d84df0212279c2ad8b7311d22a047788e0b13be11bc299850504b630e2540c6731afe3b9c0d289de94ff29b42ad8b37090e290a533c7f70ab23a2c1ef87e293c708fc4ec499f890e291a4cdc23f13c525fe4bf810893132c9c1ef8aec92ff25fc12e83dd1312207c1ee881d09020f744cd8e8d133d266e24083dd041629c44114989950a29fc4cd8a8092ff1ffc215825d14ce25fc4c4898d09023a442778e0b07a23c22533ca6710021204105880514e313bc61a8e0a94cf29a4536899b8902181e2ad8b36888b13b47494109821211143038a02888b042430382530889263e31f8eac888b200c796825d100615e44c784df17ca09541ee806f150626745cd8abd0522111431e86471afe17a47738dd903d22e344a4820318a9263e4018f9d04ba200c4c3c63507ba200c5cd8b97041613bc55e897d8522398a31ac3dd1505149e241820b09de18a42934607878203f22c3c6290a4904260848a030af219f429f84e886c70d8c1ee8f328a7f15bc1ecc49f18b10d8e78e8b2a82130974084825306c63cb45a443639eda03f42bc828b06c6137c5f2825509be01ec29f83d907ba2c6a1ecc53f0ac60f7403783d9131514fe037899d16b6158c1ecc3d9023604e421184130696367c29b846f040631dc295cf9b03d10f6612881c703ce3e7c2f1846f1afe33f21b1c28b06c60f741caca83133a2d6c5cb820b0ac6))) (q (q (ReplayFast.packedGroup 6 0x139c3bd84d91052305c4158c21104a15bc2378c770c8e17a412c87bf1aee073412e87aa986320b4604cc09186130d61f487f8982f305c618c1a50ebd305e6e38c1698433d2c610842f09c6114c14e89dc9843127424d875f182f30244164c0f853a0e12604c24304b21efa5ffcf97088d111623d844497f70104021804519252fe605c81af0a462c4a5f8c1ed04592f4663e83bd178f00f41c24bc5869614525cac227034e250621a8940972311c427885611b812dee27f8a3a96e7297c4264a1183b6372c5ee81a2941b073450682f514212dae147843e96cf2d9c098812b19b92d9e66981331a412d5e5ab8cc296bb332467d812d1a092d5e680812d19ed2d462458bb4968f12e43844b2b835e0142594c019054d0f5e1a183d6964b118c0d3420f83c607f41074b1f88be154258ece8104252c5e0098b1696370bf42bf4b1980c601846684a5b83fe37bc52d4b1780360a9a11dc14d047637fa589c1fd04292c2e26d867c95df0d0413e82c895af06740cf8abb8076372a544c4dd151129e626b8a78956b0cb41ae4ab3807e068a2c1c55d09ea160a4e4c9c90f012ab62ac8c20955315dc26c867c931f13bc4c78c76954f0d4c1478aa58a4a368c21f4aa38d0e2ffa550c4f11d06368c7594a9d9af60e1254bc6390d152a2e6bf8e48951308942538534950f13ac44f44a9895215ba542c0c1066237c22e4c0c10b91045e0208116950311942064a7f865e0e4471c4335866a09cc1594a7988621332334c0af0cd129de25b851294eb0b446aa4a7387e227aa536c2330c2117c66058d871c2d0c2618484df0be1299e23581a694bf15846044a5d865e38f252dc1ff182d250626a89409467020c5194a538aea24b244ece231139294617180250095293610e80aa945b00f46dc80f68a0f141c0554a1f8a3214ca507c78d04821d624fec1d709992796033806d064d0b3e7228ca1059e32ca4f1cbf90641275e1d189c10741275625389d389ba375a4dbc23f0d292586219829b08a500ae01581a512c125be0bc8bd892c3155426e802b094e375c0d989d6924b0f741f48710921f1a941dd869a826f156c09b490182f2051a47fc16104c11e1e55283e307d22a721acc17504d500ae015819506b1055e0ab8de28e9f051c0a180d9143d1a3601e80fa8b0f3be44878b7a8adb0db414343759cd60dd2015c02b1ed20d661ac817192c21e1c7bb874e80570d6401581710ada188a0b8c02b06b205c42b6c4dd0aaa38642bf819900b215b417b417186b229441ac802b02e213741928329053225bc371892c82e30d640b8858713a624944db45878d1a24042c383e911fd24961f4892513a926de1f48a5c91ff23fc4db48f1828e050c07388f08adb08ac2b641e5839a07921dac599076a0bda4b7c3771d2d25b614d83690711250627f84cc91e301a400e47c98f922c2a08ac06d0229235e2bf89410285213e27589748c472f9c01f819a845727e41154377814608aa1acc02b09ba15542bf83590aaa13742bf837702ea016c17b89a30adb16641dacdfb109e078c2ca43778aaa05dc2bf4359843e0c7a0e4c15d1bc505de0a18c4f028d045613b801c818705dc3cf40098202002431d402b80ce00ac08a81c9018605e46fc8425079610142008f02839313742aa80f10afe15341c48199089e0a740ca89fd0111030e5e381150186065426e85550afe15dc0ee8595079e170c7ba89e5139a07343d583b70f4905de120876a822b00ac2aa84dd0afe00dc08a85c50112087c29d849918b1045601b8083033500ae0158f690056278c5f384dd0aaa1a342bf854d0aee0e141d38a2c81cb35ec1c440478aaa15442aa86511f1100ae5e389e317ce030c26e851b0252155447883b5149a08d42bf85770b6606640ee85b90b2a018c015813b027a084c2128423008e0f2c60a838d0b6a13e419782cb11ae04540e4896c805716e42d9857705fa00ac2e182df06ee283c55381cd12dd00ae2dc85b3082a00ac0bb841f079602241e9838d061e0c8417985e104de0b2c1598d8f06b100ae17e802b0b7210540948423008e30542da84f9065e0b2c069835f01ca15b43114a4d949a29467bd8961077224023a8c0a115dd04de7358136876b019c3a88a5112ca0ed2528c75100ce2594526c4dd0aaa2fc434689e317ce28b64b085870f0f3ddc3c34a05879e170a4e0c34705851d4647884dd0866030c2aa817103ba28141d489c106da27947ba89cd0aa2090c2ca81cd0ea1281600a819b01860f3c4f7c5c317c927a6121876a91e3278c5f384dd0aaa07cc4f442cf859e329a477c8e50a71161e11f8587048623c427a88ee93c713744f18499145a28124b2c9ef1b11235e4b288d7048625da516c4dd03e614ea502cbfb0a7527f6063853a8b0f161c4ba44bd8c4e12f24dccf5f1eb524064808ecb1371265e7a2899693f3028413049ef81ce372a4f1c9e317f627ba4fac0e7003927be26e855513d327a429b49eb8ab6303c70549e99bb615fa4f3c0a30a3127963b98f7493c707cc22784dd0aaa275a4efc5190a71275e2bf8ddb0a6926fe3e783b70fa925462e1857e921f0fe45ad47c987c60f94578417189ba05c209cc1390f911a36346890f12be08f454b48e79af6007407483868b0f090c11f88ef08fa239a1dac9c1137e08fc4df89c112a2161c11e83b51235274e4a88a6a938f) (ReplayFast.packedGroup 6 0x32ec0938c80924b057412781d9098a19446f149099be6041465b48f185ba3332004c6250c422a3c00448c3819602aa08fc129023d163e16e81b1056a163c02847278cbe308a024cbe317c20124391c01f004a007432f8cc08cbb09945894643829a32da30ec1ff199e06f459245f385aa070c666400b80160d7a2d1c1b5034d0fee05d804c830b17ac0918cbe81830304291835e82bf0b5c1658c81030a3302005c2d7067a174c2e882b7001633141fd815f199513f606a8cb889f7070c64044b7865e331a1ebc0c1198d0c761998cc6860f2f8c5f0857e82bf0cbc0af865d0c3a164431082b50b9209bc18783d71981057e0ff852101820cbc27d84fd096e160418382b50b2218941af841502be32e40a88cb6860f2f8c5f0826d04de0c1c18e8cc08017002c0ff852101820cbc02281690b46181439145eb835a115c16a852101820cbc2f582b50b2217ca2f5c52101820b5419785eb0be7189439345eb84de3304002852103fe03042f5821103c2115c16a89af0c86013424a8c81087a00cc0da819e8bd7115c16a81ff0a42030419785ef0bd617cc2c8861d0c0a306c15b8a2f09fa17241af826d04e60fe425b830f198a0c1c6654753997e07fc290832f0352030416b81b7199a230c2cb821103c21d4a461c6190b4e306c002804c8ea7115c30a8495087a28d46608dcb15651c9e2e4872387ca0d7a38ec51d198d167e2cf83a48a0f141c29b471b8e36328416b8d528e370b2c1688cac8e333dd438bc9bf14c60eec3fc47159b961c4e01d80f68e230f8457a46f991860f845c346f1873215420b3c0b702cd1b5636a8804862f1fc43c5823f0f6d0c461888d11062e331a188c31b06223312335c0bb0cd61bc237bc40712111bce01f82aa8de30c4455a46ed8066014a373c27705511b5e0ae82508dab3a943cf41658ebe1d4c0b2872c8d9b0b5c1658ca28d972fcc15146b58aee2f9234cc3eb07da2baa29ac23f0d99052e0788f58827f04fc34c8d9f0e461234380413f827e1a646cf8cfd0df2123437a413f827e1a640a586f2827f14d437682490dce2ddc21e86991b3e065436b848f031e019c034813f0d6a1b2c63a86d48ddb1a6429a806700d20f8437681430d8d1bb61f0814b0a6a367c0338019002e00442468d8f0dda03c435b46ef89c61c42373c6990de11b5e0338069027e1b1c3738c668d3314d40a586988d7b0734036806700d601a40388ce519a20bd408786f68d7731745ae469980ce006400886990dae23c435e83df0d751b5e67986ee8d7733cc35d469999e633820a5c713046a14d46cf801700221a6438b812901ea052c38a84df0e221a9c243869a8dab1b5c5bb86d48e2b367c03586a30d3a0bd43568b770e31052e036806700d2052c38a8d250266335a38bc53500ce01a40a1868e8d3308d400b801101f61c5c38985351b3e01ac34c87198d4e250423986a88e2f08d429a8011002e03ec3898d9f16ee1a660338069027e1a645e582530d1e1ab43498c750d2d1c56036806700d2052c67c47138a6a367c357848d0de2123c0338069028608d4008801701ea1adc5bb8c670d32094c35686910d2e07340c586928e230a744f246f39b3e1bcc24686ec8a6b14d46cf86af091a1a6a378c6af1b3e120435346d18da21c4c1ed87108da30f7c1f2871a8a6b1b446cf85350e1d1bbe37883df0ddd1a6611f86988a6b14d400886d118d2068a29ac6d108de1c546348a5304d213745bb80a7002214d428c81a503351c563688d9f0e1f26dc34c46d18da2029404f817d1eb203c43878cf30db51c3e6cf870f0d4e1204357470f814a027c368817d1eb203c42ac8cfd0db602942718daf04c11b6e492871507be1c3a368cdcb014a027c632817f01e21b6c36884df15c91b466e580a5013e31940bf80f10da2367c38b84810e460f7438c46db8e4e0044368819f03661b6c5f247178e3a0f7438b46db813e019c00886da8da31c9c04f80670022063c368805309ba2f9413483b498cb1c9c6328da1031e13743684da18022067c0bc8da309be06946708da09b47367c6d184810d831c741f086c09b471c8c1f086c69b43367c36184730d81319604f806700222f9413486db80aa0ed2368cd9f18ca1b6c24686d098cb367c24786ae8e4f367c6348195030e319436a848f0e4d31966328d9e9b1f03dc47880fa8bc7019c034813f1b1d12f60f281cd097a178a6cfce710d61353e23782dd1a9d363e633868e9a43029c05283c3077e102a682c0111a0a06825abc4e318f5150e2a18b569a0b019c03584e503f5340e053806d00d6340a08cc367077a0e8a086c59105690036006810d02311b9e3738729039a1be267ec06900d609425bec4e308a521b6270867c90d721b41f083dd10d521b643683eb142d21be4378a2307ce21b2437c3e107b621ba45bc8b707ce2df253dc329064a0a241798dfc90ef21dc1f383e114f52dde035806d0d092a9e063808691733a6445c83e116ed120e2418aa69863372c01d8c3099f710640a7816c99ef154c2ab83ca99bb361c7414cdb8eaa121c3b04cd384821d52649c2410ebd3156120876098730ee43c4477f8efe10fa307cde70c1d261e1db882692c7261c4b1882e94b7030452d424d846607341264c3183aa067a610c1cd1d75305e1cd85de981330244168553182e36ba39fc73f07c2205a60bcc311e96)) (q (ReplayFast.packedGroup 6 0x15a42b987de81730e4465b409d8b5218142d0860d065a10346608c37004a19ac13885c905f6146c53b8cce801b003466181a708aa09bc04e8ccf063a02e451a409d88aa118c6668cc701760cbc2c7400d834e11540008be317c2299c6ef827f0136333c6668123063a04fc38e8c81003a06c4663801f01760bbc08885a70b5218543028a21092a0d74664843d061e00346608d8d062100361be82a28003075466184b70476332c04e8cb9196e005c05b8001199e0d2c055858b0cba1d42000c001198e07546618cb701a2061464082d7001a115415b86171b4e040a006c1851902075466181a70e561d4a000ccc7017232dc00680d1000232040938cbb029a061466781b912b1061604e8cb901ba07546618be317c228bc0d3855108be0614666400183aa330c65b839119920e34663823b199602e400680d1000225640a68cbb083e092405184090476332c20f80b71c7d09261c681d5198632dc1c88cc90096333c04e8cb901ba005c5f18be1188a32fc3a985eb034e154422f8ccc80970d2c2c58c568003075466182d70476332c00d80b700ca0004662804b06860c142d4840b061e181420a835a847732dc0aa81d519860e4c04e8cb901ba00340688be317c202e44d2806300ca32f4662824f03b213242a841b980c6019465e8cc50372074e26381d88373074c04ec0b900c232dc0a8800d008606e404e8da701a237fa0dcc1d5037102f628d8521017907b601280bb0cd60d74662830f1b6907560ea8347199632dc1958155198e02ec068800d06823314032895883ab006c16182c106de2f8c5f0809a83a30f5c5288b2b19822a0466641b9896e330a05cc0bb198d026e2348550812306e465f8cc70a460b543ee400d83a2333c05c8cc3001a026c06880b717c62f84048845508c6119c284850b199a194465b8413199619e42e6861b0b760b5466340918172330c04b809101a2069c0d48cb703aa06d464041d59bfe369c2d2805118b223c20e8c0b91986003404d809109d608040ff8cbd197e0744662827303aa069c0dc81bb1902333422b858e83ab28ec0d284d509b62fc412981d683a300341008cbd099207fc65f84eb0172330c04d80910e56115423684fb146a395c66040b9801a2f8c5f080b9198a07540e88cce83ab006c23584c303a9074605c8cc5068200341008cbd0992006c5f18be115e902e60e881ed199e08040ff80b883db32dc00d846b15660dbc32e80de83ab194455941d3849e32e20e8cdcb05e6006c0e88ccf08d623920e8c00d002613ac1008bdd197a07540d1400d801a333c1008cbd03fe32fc0ed81ed060d05a60e88100801b0344006834906960d146638cc3199633140b48cb7072619e40e8cda9066905a616b85f31901003604d8091002e02dc5f18be1015600340ec8cbd03fa32fc4618c8102d21154231846708d6333466185510b1e06c406e8cb7000a170465c41698a26089c0d3400d97c62f840068169037b119c2a8400d8036092406880b701ba0dbc65b830d197233140b4845508d6330c006866f199505a612e8518829f010c65b411f829a03440018c25023e0742088c0bb17c62f845288cc10cbe012c16b82ef05da330c6668cc91ca6119437882c480af02dc4618011027e015c6664107867a011410080630222053c65d810703662f8c5f088c88223018c100833d0e56011405d81690c360b5c22a85bb196d041e13180bb04d232ec0a78e0914c5035e0dd822f03c2394c5f18be10686282466285d10c261b9446981eb197a080425c810709e6074c12481111972396c2a840bd8d02333a004c00901ae333400a8057197e18740938cbb017a09f4662806504ea3304663832306220cb40de8cc9083a0b7c1ad86fd0c42190c31d41bd88ca305206bc00904fa09d46608cc706460c4417087cc80130d1c0938cbb13820b041c6839b199232dc2358465199e333409f80d7198e0ccc00440d7816e07fc05f4009829a010c05d841d0a3a0bac004835e817f230c65f40bb817602fc4db40b9997e310c65e40b7816e035c64081b3036e32fc66680b9037a168455a8b2a837b37cc0ae814989fa32da06bc0b7034a29740de81b9196e095c0938cbb197e0994666814901ae0e3408285cb0bfe091c3e1847d0f69035e65f8bf3024e32ec13280bd01ae035411d85cb082a17fc12386530ace096e1e68cc8816f2e5465b8a5d0292320419c80b704b633241c781051b4e169402882f105b633347198cc28673056465d425b94ba096c5ae8cce84b7320405b81490672305c000800312b207fc1008cbf04b632f260bca5d016e17045f9c15d19710e3e664838f17e5297652e81a9172b028402d41ad835a32fa52ecb95199a316465b8b95199a11946408a5d17e705846654a5d99860e4c0a481051b4e29746634b95836232025aec1a708c633345338cc30142016c64082dd0ea90cfe6d4810486730cf419f83391986332c60b8cc48b770e4c15b4215867e06f40dc8ccd197e07fc28f80bd04ca16ec2cb821495eb1944160425b84b6310a55ac2ef198d2ace1a482c894c702ec67d4a2f837206f465f85eb199926fe0df8cbe924b148474d465d97c62f8432880d1003601a41c68be317c2119c0d381a9124a32f408185cb0b9a165c30d88e519863a7439086811c5202b428d8b95098632fc662865d066a32ec0af8c2a936f) (ReplayFast.packedGroup 6 0x196c2af8806817710dc15e846c816f02dc05cc55b104502de05b8c090a1e02e405d8e1f0806096437d8a61179e0fac43a40bb8172157c12c8a6e8173090c0d2875c816f157440d40ad87d22bda04ec01b002a03d204cc9870ff9025e1f98b6e81232d541fc8b7480cb2de45ac8b9880c71f8c3f483b70fe10186120879a80af15546d540518e360b8c653404d886a10c4256404b88e210a45524049846609340e681e7026208e2020c367181d00ce2bc857504c1007e2438446801b3c7c754400b89ce271a004c4ed085a12f2002cac9187e30ec57040038a22145c1a284d0800300240018005019e001404f8009190200045f18be103660032001c01f000600140668cbf03fe333c04b8cb70016330c01985a112120e3405c83931992012c6654033800a30ac0048c81019a32fc0058cc305ae02b4028400b800607fc6678097000a02b4051809f001232040008be317c211ac7c6838d009224242d04003800612dc6618005001232040208033036606940268cbb18560cc4005404d801232040918110808306a4019c1a7063a331c667832f08d6330a00fc0050352027c0048c8100022f8c5f0801e8007001404f8009190200045f18be1000606a400fc1ab197e0036393800d1981000e65b8003003e000c02085a11bce32dc0aa8ccb009a00cc02b8cc3000a30ac65b809f001232040008be317c21c9c66082e3020609bc53f8455056633240d3838d0ea6012c6674057800a30ac65b81551996054465c800919022f8c5f08099073a026a001c04d196e000c002404d97c62f840318061197a32e41278c13152a0762020c005196e053465d8c2b02aa332c0568009190229440288cc102be0bb4661867f199100ce65b8005019a32ec0a68003998e02b405180091902010431d89ab0b42000c0128051134a330416b838d0d56330a00fc14d1975002e04c8cca800b331c01982030012320405b8005199a04fc0d782ef0156002c0328cc30bd6333c1a583451996331405e8cb7072605a419a80030c3616a4026400b8012320466682ef0066148c0d782030016330c2358539034a2462005c4550656002464082ef0066148c0d783d7016e17ac667834b068a142c6658cc50ba218642c885970c4a030419b84151976060c1318bf9042e32f40f081da800b00cc1018009190238cc6618c5908aa118c667875303fe148400581ab07ae0024640804d003e001401285d3198218642278597033e0784108400b8a420cbc0048c8105ae0f5c2d085a91bce18140054033997e00cc666805708ca1caa02bc057016e02446148cbc8123071c0488cc5198600246408cc705ae015c0198ccd016e06ec7298b250156134c5a38cce8123015c05b8f1480af00cc02b8ccd17c62f8404887a91199024666180091902331c019805717c62f846678091198a0d0c6658107197a38ac2bf4091998600246408cc7199e00cc6668be317c20bcc1a688df01ad015e0e08ccc809b0b5c1fd40339412002464081b10e5600cc667813f016e02ac0268cc3198e002464082dd027e00045f18be10e4e330408180250c3616a41fd404d865600041a382bb057e332c026801f1b4901360048c81198e0bbc28e80bb07f6169c2d486150c0a125c1af8567082a105c12d4033827e02dc055813f198e00246408345198a0d2466185d10c3616a417780bb0066047c0264033801232040008be317c21c8a004c5a308aa00cc02b8009197d015e66380330b4611540488cc300ae333c0e18ccd027e02dc19782d501560d1404e8cc50c4a09cc0864033838633340658cbf198e024466182d5065e168c22a8001017e03043128591056a040c1398cc1198a00cc08a40bf80ae333c66381271976105420c8d27199500260488cc300ae333c00481c3199a04fc0938cbb016e041466380ab198a02ec19782d5069609cc66582b50832164431280bf06b502462d1805708d6333a02bc09100ad02fe3768c368123028c004805a80af070c666809100ae06b2048c1c3199a04fc05b80bf0386333428f820309d600240938cbb198e14e4321814f06661b641328a5a801326fc66381a9024e32ec1328cb7029a00240488cc28013070c666852307ae049c65d800902da17642ee8a8f0b2e2c4c10b8cbd03c2304c0a44009824e32ec20c80088123049c65d82650386333416a809117b21ed2004c009199504161a288c282070cbc1658632813b049c65d832f0696332c0e185f3083203046664065997e0d046628065068e332c1a48ccf07ae00040d381a9017a027464081271976085465b409d85de027205ec155196d0276020806503fe0cac4928117186e007c13a8da481331cac60a8cc905da0d1c65f809d05920e3465b81d10b4216a46f98605034e06a40828099020602f466681ed1502330204ecc1904ea3304012827d198a305466482ed068e02ec04e804c823f06c466684630e55044665e8cbf03fa018c32183d70002044465b8c7904ca047c0248691034a1aa208fc32b016e16842d28df30bb637fc082816d023e0e3420a83f704ba10446654123834a32fc13281ab0c860f5c00080b700d6044465b80490f8616841298df3023e37fa088c2650356190c0b183d7000232dc62685970bfe091c0888cbd0bc601242d085a51be6176c06a816718a632e2088c45504ca0f5c589847918b23332081c46f074e))))) (q (q (q (ReplayFast.packedGroup 6 0xb22321c0f30c851aae2a78437072239ea340c3dd07c6288a1c7c1a5071e090c66d467f8a9e11a41d2467989be14ca337c58b1b95197616d865c88d711ac1d14391978e0e1a1c7c391071d176e1dc85da8cd70b6c1de865d854e24da329c815075a201231dc12717b1120631d8481090e1f7231dc63b1069190e075801c8c7712343eb4633875a1fea312c3eb07ba22ba310c0e901c918761f283e315d1186e08b85508c330db477f461782f61806111826a8bb3036407b45a18b42180443f441d8bb2107230ac73507d61f3a2ffc4df0a7517e61de89368b9b0a4c1fa83fd1561048e0e681228b7f10d4613450b8aee16021a0c57717b509c62858e2d068228ea103c25904ba17e423b85cd0c2a1f5c30b8271040e0dde2df87b4840f365c7b4856f077e127c1bb85ff0f42186c30c83e710b6220c10388808c3724541f3885086ef140426a88d50b1a097c1bb461992e22b041038ac28c2f173425585f88b7f16fc3c4461588ee39e42fcc2590bf1184e01f8d7a84e315d423b82710b9917e67bd85f908ee3da439a460f844602aa304c63d0c4e3e82302c3671dfd18061ef887a8b9b17342fcc3e10fa517362e687348bef0e241b58369032600720abc70107b61c0a0a2c1570289173612c825d0b9917ce54f83df157917363da87dd08ee17dc3eb87a10be608cc11e8dd50eaa1f4473987d90b9a0d943e945f38be617e42fb8e7908ed17fe52483db148d17e67b389c28bef3dec2f9cf6908ed141e063808a883b107454c43778816028c1bb85068bd7195c32545e3838214da2eec4391dc108ee11d81af0239176e1ee83e9153517661f583e910f5174e2ac80c08ba3080431d45cd885215944f845cb89ce36ba2e4c3e3158917062ac81668b7f08f43aa45bb87ba0f8c55c45b18aea15a22d4c43513f911de23b87ce8b4f154c6c2433f867e31da2d1c1cd1d9d11de1ee87d2840f11dc103833f867e191a17ac2f517ed16861f683e11535166e2ab80c08b2f135c70c4591839e15420abc157028d163e14b8384849f093c702458b81da27d22c4ceb7091a3d92222c42d0889160626c8be48ad3137c5f245499b0e321a2a0c4ed1e8114ae078838a8a4713ac7a0451f89ca19f228ec4e117c9143e2768524887f10a4238843e809318f432386010bd217e4024420f841e32bc53a8d5e841f2b641078ca889fb03740a044918a3a148c6a3439395962ecc7688bbc867f17a40f242d585aa18244888acd0926255216ac2d515c22d444ae42d589222444242891a852b01c4000426f87c62c8a0dac1b51bd9040e18d8029059609bc081860f052905560aa8393067e0b5227dc6c50d8e13bc364435b814a33f4130432d874632242a684f2862b081c10689ac80ef0cb418a835b0b6201da279cf811d4113462af8b3685070a0c55644c992ba238c105890c82b710940ad8420898f0e046cd44c38f8e08fc3cd44bd96da0ac45dc44b7896e326c2908cae896f147428f8c98892f0554542449597422e92244c3ad100111e60358d9c88cf0fd41f98ab688af356469c84b91aa10d761ae8d98883b0fb41f4887c882f22941f58f0a81c71d1c071879a881b35b428f8d4281a7034c2df80d483ff26e43ef41ed83fe07b21fdc53b064a031c01c43f786d20dac7da4039864a00e419043d788ea10a45b543b580222ca21d5c40507410e762a780de87371e143d843918912124c525438f920e121c47e437590f20f84541435f87c21ef21aec9c119110d660c4801c815f02bc635434390061d24071879c86771f1c3b3823d0f350ce641b83378f2a08fc3e043358a1230ba199c3ed11590cc62c38b9a81fb06bc07e41e788e2079a197c4dd1e090b5619d85ba841f0b5436640b38166083a08ec43d0239042621e810884fb152413e40b7882a02da18ec31f07690c462c58bc4860f137c19042fb8aee2c2a09bc581026d0ade2b382b6806b04f401a42dd89ae236202fc05f16310b6e1b38bd08593006462042bb8e1e1ac215bc55b06e90ad6475811a8567137c74b4293955e2afc1fc8ab8851f031449d428d80760072028c0510e360b6c16982cd193d0146028828d05ce0b7c652428d9a960bb464e405180a2353213ec54b020d09c62708dd281fb08ec07e425b89c60a744b08e410a9e0e245ea8d62849b088c1ac424989ce374a123c09d054d08ee2738e188473393475b42178aae1b7210ac42908ea116200fc28f003d01460288d5c842311042fb81d083ff07fc5dc84f5177907fe27784f1176d07b65dd8bc109da2efa06bc20901ad079e2148eab152e391a025c4f1009507564b383ab0ff10746119823883730da40d8c36b1b1106be26c8e18835b18fc2fa8541088106162cd858882db03bc1c18f5282d3027421d4163880e143c2c641498292058c491416784fe0b020b1c91302920a3448b415f81da039c762414f807a1b4a0a4c293122504c63a187fd01c61e5a091c4ef1f41048601d80370289047e0e68f6a822f036c7604111955a0072086c0d9024100d60628035010d041e13f82c4820b161c5d54005800a3994082848708fa2eb2082ce65176a10f4732881c803f007c2438efa81af12142788e6108ed033e2958440819b2e1c5bf8b80819713545bd89411b6a38ea060c57717f902fe270821f0a7502f614f8388817302dc05c855d18122dd205bc0b9016e) (q (ReplayFast.packedGroup 6 0x21d61f683df10e9220e4418f951321218e43183df10cd234e215877e919b1c0c6c447e78fce0ecc3f283df100d1f9e3e683df0fa51cde39b83ed07c21f9a39bc73d07be1cda454c88b0e611cee45483e116a51cd639d83b30e6923263c683b70f25230e2178e148e3b03bc0748bd2822b321408a800a8a1f1c7407b40e381c62002189cde50626143a445c3e10f211d1e3a3888a8f8f1d0476f87c084b7096c3e340bb885e02ea0d8c14b0361093e0ae824e898f09e4263470388661c0a0b6c37f02d922de2bc8ea08e371c6c41f41b996ee06e212dc6ef04b511162b284448f4f0f844e7408981e2063c0a588b712de02221d6c7b907721ed2155c7a5075a1e9a01ec65f007a0aaa456c575115922fe2ac81931f1d22de1fb8ebf0cdd1b162508dad0d8922c61d987ba915f15641b38c7d05b603ac77f481f903e0f6c41548ad9d8a1b1a453c3b91001229621b8ee089a300c456f8ad109a22ada3a5c74b07c2208a450cfa5174d226e59e83dd170d22566be868e911f22dc1ed83e1117d22361d983b911360f84588488187b61a8a340c72111023c5c0e68680910322040e68a1707b62862441cf951659220679f8b3090ff20141f5874a90fb21f445883df112521f61f083ed15f121ee3688385071612461b48642881b1244206462982f218a448044fd8af6154448284fc90f320941f387408db31b6449583e51239088e1b48d88811305e42d5866f0432088c00d801509d202245f28c7f0285216e246875383e63042388c75307da1c42244c48910211d1e1ed888c871f0e3c3a3461d8a26196a1facf2315d20f7c590409181220fd474f44818c3a1204580485793962742428c851114e0fa444c485187d60fb457847139b9617b4389481d87be0f945ba47c789ba0a742ff87b18dd20ca23d4c55509ba36bc01547a1818a07ea0d8c0f112da06c41c3479d98fa027432e47958f2a22541ef88b28f2b0fb41f08afa8f1310bc36446058aae18123c2cd4f192a32741708ca48dc704fc23786e28eab190c6e54753915e0f7c447474795da0fb4451449387d60f74459438f87d60fa444a435d87721fea0b0c3dd14f900c60b0838f031e00c4249825906b91c867d489808e070a645be4493834a05820b2c90501ed0586018870304b205841218164891b00dc01d814682c3124c24681608e0700c4529838e8dc73c0415646c9853a2df2249c1610926242a34cc55509c636ba23ec36b091d088610c85aa806308840d28031091a3352018c2210062069441e847d0fb919e65b1882a8cb31c0c58183e9165d13fe27f8b3307ca2bb227fc3e3160d123e0c8801c88ff0f741f48afa844300c4110848f02c908863b384930fb9059659a875482c323f42478a4e81533b1c3c64031871e13742b3846f0062065405f853b043605c2018c567071e00ac01884dd08de14ec299816102ca089c11080a906961962110c46f09ba06942aa86e282c311bc1c784dd027e08844b08161071e11bc26e853b0c461caa1fdcbe7034d0c261f083ed15ed0a961b383bd075508861c7822103160e3c2b3802b044206941fd86c88443159c1c7802b006211bc18482a50d320e3c237842f08fe0ab41c7846f17ce09d47218505027e0884624872108450a962aa86790bfe0a9427f46e38182287a27fc21f1bb61b72152c5ff043e19e42aa8be70a0a0a6415286dc8613159c1c7802b061213fc34cc41d092611f434c885689ff0e3c2b3802b06120fee2aa846f01821c3a184c555027e11bc5f3803f0612006c14c827904ea37a46d88ee91c8604440da8505063a268c11582571e050c2621784dd08de11fc33c85ff07f613fc28286e906111b2620e8cd908fa3ce2334c5550aee10c432845d799da32c468c86691a5516be121872c88ff175c720446b9de607ea0b0cdcb01d63622018c38f02c200c40b2818f06bb2b3c23e82bf8f2e08fc3e1416588de274a0b0c03102c211fc24987d882c31d5423e8762825736242198046819715544a840bb88660d72018c567071e04fc5f3842f007e00c41e689b9017606d42e186c8817700c42b3838f09ba2f9c05d89b9079a032c01f813f08de06945f58db900b2170c0888170817700c42b3838f01962f9c01f842f0056155409f829d05320f141d481a5036a00742e18409120a392c06e818112c634c46898d2b02ca04ac24987348063159c1c780cb17ce00fc21784dd08de00c405d83670ede09842998161074a0694533403181962f9c14e83cf0e320afc2bc85c313f200c215fc42f0aaa04fc39142a589ba15e43718261055a0c940f985ae81972f9c01f842f08aa137409f846f054a0afc2358961036a1b2400e80cb08122ec44b485b701a2171c16085b5147a13e2235c2bf09ba11bc5f583c5075206d42e18e4a857f2f9c14e83c5075206d42e1892c854b10bc26e813f08de0afc12b82290a7502ee1528beb079e11ac05d47238ca21c9a38ecdc3120918ce319880a8e371ff41d6880c8e1f19e426f8ee507f51c0e1f183e515d51bf66e186508df700540cf46ed96420f8445046e599b23ce2243c74107d63bf2239c01301110e3e1c78473106211f43eb447388e6121c3ec448187d22cb215fc505057e11b21c7c1a509020e3c23780bf15ad1b661f183e912411b3662a87948d93155c363cd7b0aa11b1629c82b9037a15f429d42c9802a) (ReplayFast.packedGroup 6 0x35c2012c021004a01b40398097043e13845e58e9702f6311a04bc19300da1d5400d82771af60e141e18195030e238c16a8205022101ce012802100da1d5413b8073043e1ba404b40738042064c036875504ee35ec1c2807304d615ec0ac8124812f064c0368d7b071207d40c9806d086e177c0ca81870ab203ac4568eb10652025c6ca846c812f0bcc1e6867d0bc216cc2dc8f8505960a4c2e34025832600842ac8025012e31a42708bcb1af602fc1478e1902f607642358dcb050e0c1a147c15909c236b45468d8b08ba14da04bc025032606540108097051e15ec27383b5162e35ec088435186a20d5c3f7428f804215642bf826b1b16372c033828f050f0a5c3214155852e31ec3214097804a064c0ca8021030e156404b857b09ce09ac0ac81251b9603ac0aa8d97070a1aac25a81ab86d2245c6d2846d04b214520aac0211b9615ec1e184b501d60dfc08885c10267083c34d4125832615640bf809f086e1b1a04bc0250ab215fc1358e191b1617140ec832108d501ce010826b1b5a056454681fb1b16025c0ec4025832a061c10f81f5004a15bc16a820517c901364dc83ae804b087c0ca8021030e12d46cb890903ea15646d786e90042087c0fa8195030e12d40f58d97043e372c77180eb06fe394c6ef8463024a19f414382131b16151c17b85cf0c8604b427d4021824e0094010818f031a0134039850b08390136154801b009901ce012802100e606340c38155026601420aac5df058a0b1c13e801b09a603dc508413382aa0082039c0250aee10d42e6404d81ee372a010cded004a15640608021004a15646e5803b01ee036412885971861000e00184cc8043009401084d70d690086026856f056a00841e582d51966013c0d582691a890086010826b009a009416e84d70862310c342850b0d950086250804d0ade0ad416a8cb31a6609ac68d814d04c61ba467780210e2607840c98073025a04cc69685d91a291286026853087b31334267806d039d013e39683eb0eb101360128577009e01342e6404f804a0d0402742ef9aae354c1778ca0804b00941ec863b1bd90f661ec85310ae60ad42e185590942063c0c68dcb0e2a06946e181648deb005c38a44a18942009438483d90a6215cc47545318ade0f2a250c3d9017e00921ecc3d9004a365c29886f5065e12840c688eb09be372c15180f700360b14028841c8deb009437a86ff0e13137438946ff87b21bfa37ac3d9004a13844758d9707b300941ec83ca893f127c0d34531804a089410f85310dea1bfe6cb88ea8deb0f2c2528712886700ec2a8828d0866067a36fc7090dfe1bd436f86b70d7a1c0230ac2c7050d05560c7818711be0f2a012c0250e8a0fac3ff404f957616740cf402f840a3892012c1b5005e159c1e5803104c608d4478815503520694012897f0c9a1852012c567056a0f2c6598d57004a248c631804e89a309d4326415584b205540178567056a0f2c2e1892509a124ee25c8d7289a305540cc88f1005e159c1e582b50b8600c46e580f70036036c72584d082ab23c4017856707960ad40188155040e1564491803f0546172c0cf49239966248c6ab40158036005407b492385c635aa0aacabb0e2a006c1548715003623c40178567056a0f2c018815509a314441628d73059e1e120aac4550ace0ad41e580311a36170c2ac8dcb0e2a036c04d8d61059e05544f584d091e300bc491818f11e124de2e1844d17c924962288be4921b243422b82d111b9248e2b38921895a069425a491d92ee073450a4127824e3182017c02f1231246e65980af19dd2466472880291e300bc25a844d11e1245e13f8da502cd17062ac85c104fe3692478c3cb11d70ad44f745cd8ab223c2195c3cb056a170a017c02f1bda0cac2b744678646221a149c5cd0526119c563432b91d6118c475832b0ab2117c00388f0865700bc47584630936087613486e90ab2117c6e5871515ae095c00b80d101b224140f5821d0156017c17b85cf0b2a151c62d84f9065608040588958922737ac63b48eb805e069a3c2ca3911d500be017856e841f1e14107402f9226185c6e5802f1226372c30b818f1ce62aec0c38559010a03dc06d8dc30382245618e855092270f1c6cb4911815e244417182ef19d1244667582e919cd24366558c97097232d2485ce451a4512de25b8cb485af0b5c6b748dd9aca356c25c8d3a8c032374300808492130e0c6e543af905a0ebc409452189c6374a206c40d1ae635142908d6a920f028c6d68d80812f156404b48d589de13b45b4409799fa372c21b88d480cb025c03248fd831e237a21bc4370ea923c66e589050e2917ae1f583dd0e79047e22285eb023d23ae56a8ae291cb0fac1ee88b480cb2d845d483fd00c9025e5ac809700c9044e158811291c7061c0ca84b491bf15bc55d88d9836e067a46ac37f0aa1228e5698ade9123100c20d4889964e0f84451447f88fe262243acbd31c2921ce35083b30d35207640e8af707b62c0a431c30911210cce1f283df0665217e3c583df0f211e9e43183ed0f4d217642e83ed07be217a42ec85d07c225e2433c55f016e0f841ef888890cb21d452b83e110e51bb6376886707ba2192376c3eb07c2276225dc63f0cae38447bf84ba8c4b28941ee8a1a82c30584532460d8c4a1bb21f7c77508410be61f7860d05f1215642a83e11285))) (q (q (ReplayFast.packedGroup 6 0x2ec0b242d98ab20f3c19642d58ab20d9c70a80eb0866067c05384dd0892230c2188a1e82b30f843ae408984d6056401085591b5a05fc04f82d5079e372c55d82591c2a03ac21b8bd3039e10ec28e8089036e1bea16ac26b02b205fc04f80210ab2372c55d82d1865a045c719827f013623ba0a6c14d09f10b3e16a820485972e2c38c85c2858f134415441b9837237e2162c83505222002153cd67127634fa14cc383145908a6051822e837310142008228814302840dc82f105ca0bac64f4287859e391416c890a84f323041f08b8484ef15dc21a815c848b10bc0ae41038a86320c1688b670002040c0968cf48363135429d415d8ca2186400e413b991a34341688d0e8223322c647410399fe0b4468040d58aee10d470a4025804a1da2050c1b901420b9c16f8cae8143328c1768d54811303044ef4021824e372c010810301aa02247b483c718e6039c050818f0b3a2332050c02101aa040c0448f69078e03b407385ab0ade070408a8ad68113008408180890ab204440bc85ab02ba03b409d818f032a1d4c11780a111ae11342b7415d8b5605e442d89008277008408181110b5631cc06a80890ab2039c076856f0ea6070409d8ec5095d04ee2d583c3038216ac0bc814302ba313c46b855103ea1bec1b84111804203547b483c68207040c06acd9700420a1c0d880d505322d5c4b240d5854e00846e2804d1b960224143803f1ed20aa400d801904f2170c088800504c608d413b8d1b035209142fd85fd1be6169406a891b027634b213bc287007e00840d88f69055209dc005819e8363008414382c503620ad42e18924858b0a8c1da80f10c260e1a153c287089e0a9a143c0210a560a1c15a82c5031e37140dc82c716fa1e1a163c42f034d0b16010852b056a24dc143c0211b8a0b14010852b056a170c5f284d901120a9c0dc8287034a0b1a143c005050d0b1e01082c50a560ad42e18e2515ad0b160108dc5004214ac15a82a703721e1a153c089124106e617781b905c20b8c65941b9995a0ba46b5408980420224153810380423da41e540899b2e022401087a9037203c40818386837300843d48089056a0a8c2e18568811306e40108089054f371c7b483c712de069a044c559018200841e583cd0f5202240a580f102f217dc246819e837300840dc85730f5202fc1538ad7044a06941638538854f06e40108dc50ae63da415a85c317ca137c16787868373372c0108f691b8a07542e1851d125a03b446c41038a9a0da401f8217054d017e3ee87cd06aa1f52012c7650ece3a343b54021824e156401280c10206017c012818f0042142c1da40218042040c0128755003615dc2ac8726820706e402f80250042063416582dd04b20d0400c82c5041e040a1a0cdcb01d615dc2ac83f70b210b2e0d2805e858310240f189631ad107fe3ee87d90fae297c3f041e386a220ac1a987e8837306dc02fc0250ab2030402f40978faa01ce1ed87d280bf0094010805f068230cc5bb841c80bf0084012805f00e60b7456b8341004901ce2bb84b5096606e4725405f9b9615dc2ac8d9706fe154417d843111bd009602f802100e600942ac8dcb157603ac0d5809707020e0c0f181ff18660a9c112827b122907fe496844f0536081409f8d8883c7137c1f7409780be025c0c783fa812f017c0128dcb03563eb401080eb157615640f183851b2e15341298ad7036e0fdc48b80970dbd078e02f8073004a372c0d58fad00420e9c1e181ff044a06941608539058e083c0f180310be5078e0f187df0aba1f62160c1b703fd078e3ed87d7166e1f7a02fc05f0042372c07581e3089e114414d8d8917ca04fc10241e38042017c6e580eb004a0964039803f1212365c49081e3034a00141028be50c0e13a20f1c0251866017e010807300be0e141b48dcb01d603cc12c82571b4a104c21041038e0a1c2c3868a5f0e0d025e16788730d61017e081802100e6372c1bf80250356017c0c781a700ef10bc725857b08a5017e1e18dcb082a156456b805f0bbe0c8c2748e1917ca077410285b30b720bdc2ca85b7072600a417080b5141a01da02fc259041e06a413181b303b606941358253000a144404b841f145235bc6788d411a9235d45fd8d1d00be07f40f184968207008403983c3004a372c0d5810284eb204c41083fd1099040e490843d031e11342598be508aa16cc2dc82f7020611942da41ab8dd224f2039c02100e606ac1e682c1031e2f641128dad02b205fc04f83f70eaa0b2c13a846d0a72193410386c50a3111b60db82c085970084160807317b205640bf809f07ee06ac7b042c183560f3402685c300e624b40ffc02508d906ae03984ab0ade01cc0128021094a1172039c1ab05820b2c02681ff031e0014256807319660a1c4bf89568597365c160c1ff079a009447e41ff834e06ae0d28021059600940d5803f033e113c14d829d0eaa029c67e82c10c9a1b7a026c04d03fd06ae1658025004215646e580f301d611b421784a108a636f42bd81aa89430b2c012846d0042372c0798d97085e1564232805103fe170c2a88d7b19fa1bbc36f446d804211766e580f3033d107614d8754875f027c11742cb804a0f34739856f09362b5a149c75f051f0f6c3ae4025804a061c0d34287840e07fc28881259ae6025e3c288a280e701cc026892280e7081c0ff82930812) (ReplayFast.packedGroup 6 0x13646718125059e19ba050c6731afe19ec2b88a6501422ce21d7c56b0cea18fc05841e5806200841c78341006202e43128161072e079470b883083cb19d42f2810504160794419439793060f744cc40b98726157413780b907ba1ff21c9c56b166e19d431f8c0b17120f7459f438f815a17c41fa40ad9e720f7405643818aba157c40643559f0e3b5a1a8c42908b502860508f41130a39244c64349892622221a0c55917990cf626c85090b510cc63bc83e10e5d0c6618c8d78837313640dc43238ef60f9c397431d87b6208218dc9e70a6d0bc61b3858f0c862fa2086cdb7021a076c36b42ef9b7e3d02176c845109213bc42642eb86521b9c01c417d82b605f421242e981e62a72092c1cf024a01ac1ec42e784fe36947c642e58db619ba171cb4d07ba2e5a16fc42908b2301c22041ab81420f8c24a8ba103562282050c0a116823a9a16cca971c910b4621c82cf83ae0462165c0a30a2d049628884c509820492050cb4f168a2d2a048c0910141099669a82651a910b1e1058aa0854f172455542778bc614ca122c03112e9072e2bb81ca845f1d2410ec3e1104107d644086a483830f841f38af2837f20dc7698824837315dc6e941ab89e22e7a0bbc1d7000505ae44b83e115f90596243838f0dca297c42841558bd61ce20a7c3b70d3d053668184f2827b07b4706412b8aee14440038127838206fc102412588720f646d2851682330c0c46d410596720f745c140b1966e302c41d409181222e3c1f98b68814302445d14089919e0f845cb40458b0e041419883f316e100a6294877a8043049c0108559005201140bc8c730b56095c050857b11ae031c04440a184ae16ac63985590afe07d40508617011302ac03ac4011bf1011601080291ed20114044856f1b9601d40e08abb0b3a07040cf81f3134605da03ac31d027a09aa022c0291ed201142b48ae4808b00a47b48abb0ab201d40ca86d3008a01b45198ae4808b2aec01080291ed2156403a81950da6061c6e580e704b219bc2798f4d04fe10e4257856f008901d60148dcb01ce00847b4855904b201d40c7812b014e2ddc28a80b10caa15ba058cb7700da0ebc38c83cf054e113c259869b08ca014203ac0291ed22aec2ac80b1033e2784033806d0da60c8c1e78787036e01d2058cabb0162067a05ac4d9000502c655d802100523da42ac86d304b2372c073866f034a3e0413f843913c201162888719079e01140028287024902862ac8c730b5606e46e2822f018e37e44808629072e10ca044c3cf059501d616380a0808b156425686190cdd00a60108075078202240148187032a02ec10f8bcb017e0c7c0b984b1151a141461e40298112372c2bb857900ea00841e080290356077417b831d0b2a02d40c78229075e01144d182570d06108a022ce81183e2c742a684150b6a167c02285750aee098c2a3814d016204b428a816b0b9e175419e85d0816b06cc05d408980ea00846e58abb011209ac08c80b5125a156436e814f0e2a1c4c00d836f0b3e06dc0d288ee829f0ef42fc865f0cb904667128187032a046438a836f0b3e0b540d34119917e17e205ac0211576372c2ac80b5031e069c2178e1502c902d601080750112372c0d5826b02f6095c55d83c104c6156411a8ad7035206dc0d28005016a1c540a7801706de1bf4055859f0a160d242d08795096e318c48840b58ab217e407581190cbe38d2044c26900ea008412b80891576372c2ac871502ca005c0d9872b085e19fc3898401149902261de842480eb008404480751baa15bc0db81a708c6126c10e800680eb022405a8029043e2f2c18f80c504ae05fa014cdcb03560c742bc857703ba16546e581ab05ee2c744d18547025a0554014844f040a00c44658861039a21c2014c2f7163a04b42a585750af615dc2d98453005214bc2dc83290b9e0c6c35c8899112613dc100807482ab055456b40b58112372c12280bb032a15d42bb85790356077448382f70b2a16e412b8515081e173c2e383d3040202d418e89a30a8d02d605a8e81183e2c740a6812d08321afc33842458112372c01d81870c0206cc18e41559b9600ec0c38601044a0c7205dc4b5059d022604480211baa2272044c0bb0112139c0c380211576372c0aa8c7b034e0b5416c41ff8dc209da0aac0bb030e022427380211b9638540aa89e5086e069a05dc0211576372c0448559048a02ec0c781ff044a085c1e786d305a2006416f81b711de0a1a05dc559017615641b380eb08661bbc0cf41ff848a00840448559031e07fc2c082e18dfa1c520ffc245031e12b4002825900422aec6e580891c2a03ac1708eeb08760a5c14081db1172144448681fe85c3136463d81ce848b2aec044802105c2138c63d8244854f04fc035840d054e1ca2170cabb034a067a16bc0c5064509162ac824482af359416b8cb4811300842ac8dcb157602246ea856f02ca06dc22f81a68113008455d8dcb0ab2022413f815705c227041e78d9902c90b860108dcb157602240ab82d485bf1adc1f0870085ab1564234816482af156413f836701d6026c71a408985be069c16f80211576372c04482e11c2a230c21b84b505aa055a16fc18f0112069425682de85c303dc00b82d885bf372c0c7808905aa09640ff42d5841e0a6432640898a7e00842ac8089044a087c6e58abb04b20b5405dc3cf0e26)) (q (ReplayFast.packedGroup 6 0x1a4c356868f0d461af434b4223981e1bbc111420b96ee36220d9c009033d06be2ba8dcb06fe0024079818d1c96067a0c7c01700320dc20c6c009034d061e12780de82d715d477f410f862a2a4c18a810e82c3182463b41418a1a02aa09cc0370ea504d601b8140823b24a41f18942821f08244b5410d848621da083c3a9078a2b7450a81cd1a6d031e21a81d7066902863af83b10eb502161ed8852807b03cc3024009834a2784004818f030e05ac01e8559010a3da40d7811d02c102160048dcb030e043401e816b03722462004c009018e05aa004c021007a02840428187001102160428107030e02840b585d30769041e0c3810702d616c4050803d004200260c7810f0c6a0b8c1ee8b8d145626745c9820b0011043e50e8b43021e29aa083c34102d502867b48085810a04e4083818702d604d40c7818d09be0282042c139020e05ac0c3802106b6021209cc18f020e00f409a81ed0a22008400284ad06ea06cc47a8264826b041c01e8dcb123205ac0c3802101d603cc09c4107820e16c40b54107820e15642e5816a821f262c59d8b4d1692082c238833e820f041c01e8918820f00f413b803d031e15d401085591cfe081c00284ad020e043c1138135051206d41074227919e28fc5cb84bd048904d622386470bd2182c1ba814f044e07a413381350e91043e51888c1175e2e145b2810f056234a213bce1f1179089e105814e83cb2c341f28b9c83c70ac416f416b93c205aa0e7c8f511fe108a0b5c03d02d62c220bec3db0f7905ae4f0803d140600f473c839482cb05ac1f683df116905867908b3a829f21841f0899c807b061c01e405f83c6017a01ec18f0079049614d8642816f197c728403d834a00f204cc56b0cea18fc2238b3718162c3a042cdcb01d603cc05b8f6900423ed414b8fad13f2021201ec099007a031e26f802117ca376c13b40b98022049205bc4df1db9028605082eb015b089c18d40a1810a031c18d403d807a3da439b403d814200f405b814f00620d8c0568c0b0c7a35fc31389cd0bb6160c77b83d10fed02de01880b907e900f60c680a1013215642ba80b70dfa05840b28dcb007a2b9444882070032027c02a8e35041d05962ba855901420b8405b410382061a3a0b0c0b701322b942ba8be50a5a196a05bc575031a159c2ac81b7016e372c073803d05ce06d410383cb050d02de103888d014200c444381610abe157405b83dd162905861c9860c829b0a1c103413986b60332092c01905522792066c1cf059e0072050c5d3013306940188099019a04e4050814d024a006421d812b1c2904966e580eb00621564092812b0e4d04961b38124829b02841d380990272372c07580f300423da42bb8e15039e027c0be890e82730284439818d014202641d38d7b1b96190c2c787e6824b0e9c1c240cd813202841d385590aea049470f818d02720bc406686fd0e4e21ea09cce1f121d04962ba8099014200c42ac8125031a04e42a888731af504e621d827b05020582092c0991ed2063444a80cc8133069405080310ace00842ac81250272144417780990af233f46e586fd1f6a063428781db0cbe389c13f84ad139a115c46e82cd0fae04740a640998142053c0508099114e1f7204cc02100620284092813902aa05941778dcb01ce03b428883a70ace297c35480990f86045c1d584ad0ee627346f1820b09de244c697833f07aa289a0b2c8410f96302c31f88470f06212c3318540829f0d743eb414d86c611fc52f80ac827309740c68125014200840a6813902ca029c0a7861d0d4905962b380a10aea0e9c2ac866f09e609fc75c84030e3105362ba81250ab2143c6e541398ace0aac4de8633027227242d18488824b02841d380210ab215dc0928cfd1b96063412e8165029a045c21c89d682cb159c32986330272272424482c70e3504962bb80a1006200842ac81e505de06340a68439024a0ed417241258ab2008401880a103ca0bbc2bb818d029a10e42a783a7113a0eac702816509b204941ce80db13ad0bbe2b3865302722724244871b1c9213c417741e58aee15640f285dd06320d0417243198dea02840c683a70ab213cc2a783a1080622720f2c0a10cee0f741ef83410fc505861d381b5036e242c10340a1834a02847b48031004205840f2857919fa372c0c680eb021a3b8c0e781b9038e385415b856b0cea17943ca88651aee21720f2c0a1004205840c681e500623da408483af0aba156c42041e59ed200c42bb8dcb01d6079470a835b039d07960f281b910c9079615b856b0ce635fc33d85710cea18fc0f2838f0df1079622381051816109c0f28643059e1e5442e831910c50e3e4188e4910690e061448c8682c309742ba80a11ed200c4010855902c206341c08d7b0aa2109c08481051c3e22e443788770646168c40f43818062006421d8e150d8207942148104848b043c694416181423da401881610d8217c40f2c6c307c21c7a0b0c18d014203362ac80cd01d6372a084c81907c21d02082c4410c6e19ec1c0856a819b15d40e786c6814306940aa8dcb01da039c0108559019a33f4337825d0062041408480a0820b15e401881cf09e60adc2b586750cf615c40f2810507ea05841cb85231ca9079631f8c0b039602b2066c02103ca0554018838f076a02e4050c89b1c16028412283dd01990ed66e580ed01ce) (ReplayFast.packedGroup 6 0xe9c1078be9024103163b182410f2d021e0258015017e0964031804b04d6062404381fb0126374a043c0c5010d02e64dc80988097159c0b881a5017204142b3817100620afc56783630986012c05483b905220b92025c55d0ace387c2fc89c5051213c475a8c87009618f4169861f042902e62b38171034a099c1938567159e0afc13383bb1b9e19d431f83d7062e139c2ae8429057605c4018831b166e02e422141058ace05c40d28104817309cc1448119062501fe0868084802701fc00940158172008400a41158ab61abc4f686ac814316ac0bc814717ca07cc6278142802b02e42b3801b06b610f42b381b7014202e40ff84b1072615640c9820b0136156c6e5801b006208c400a80e70cde057c15e8115087a0a8c173856d07423e145ef4015822e156400a846508be149c45b8260846315641528f2904c107fe05c85670ab20e4c270829b03fe3da4111c32b0afd07fe1cb80b90ace372c0ff83cb056a0dc20ffc3970172159c00d835b072613840db87551ba6118c0b98297187a07cc7d6417385c20fb4173412f8ab21c5406d846308be15442bc800713f208c205cc1b70ace05c4050843d07320e4c1118bcb02e605ec0558505113d02861ce802101420e746e5803b0ace15641c984e1036e00c421e809b0ab604bc1cb81ff0e320f3c14d83a106e2170c17380b900450e8659b83e90ffd04be2b3801b087a3da407582e109620a6c097835b007904be0c08b1d025e151a050c56707260e7400d83a101420f241d48dcb072e0dc414d85c300462b921d7c0e702290e860528cfd18d20982050c39d00420e746e587551ed215640db856701420e5c16483cd0536170a050c0a1048629121cec393036e00c42b3843d02e20964061839d074204841d5ca8712e90e8612b82590062159c1b384b1113e13ac2308e0317ea25d21cec0c3041e0c321ccc5670961088e6348222872f10f42b381b709610e4e0db8567087a12d21c7c24305250dd60b7824e86e3156438a80db08be06d42e1855086d300440d0436389c2002415f855d0852159c7bd803106c602a41dc82911c3a15aa1b1c2a50066374a1a0c9e7010605fa19fc8ff1d390cd60ba814a864f0f8c05442479af6091a192c867166e21f2082c2bf0852159c7bd82350062041218dc877047e21a20f7c2971caa0c0c30a411982320a5c18181ef064d018e18d806307ca30d218dc3630cf23ad432c431987c629a2133c2670f7d03660418c0d01b2050a18ac4d9064a132c46d807b08f10c4e0c4862106b105d604181750e9d0c364b189ea86133e4c4ed40d981b21a320bac17502de02ac180800a851b3b2414640638ace018a178ccdd1c2d0bbe3768241009d037626c82250a6e037427583a712e9021642a83e701090bae17583db07c222ea175cb7907ce22ca024c04918ed07f60fe8a8485cf1edc121875685cb152470b42e3846a3dea0a0c25f0282163420380aa85c316bc39942df87da38c2167c4350aa10b362148e7c858f1e9c120875707da1cb2155c3bd0f390a861848742848f0e1c1c8824707090a6e0048dec823310e408c428186d2163a04ace81012905b6074816c83ef155c45641b38366068a0a3c1f7028e050a0e4c7a31d99051e0a380d9039109fe2ab825484ef13c46c941b18a0e022c29c81b113cd09ce3e2879884cf08fc3c9426587d20c5a127c36f1f150916189842d1dae116413983d105f108d61d988b1047e1e3a111c223048614d2111c6eb04821b3a0e0c1c10e8d083e7b18241014107e62a7871d0711076e74a8798837b0a8443a4013802603bc0a2419984a605ae0b58257039211cc766418f94e637e20b5c1791c0d059e4f580c2826704cc36c415b884610941de8750829b31f41b383bd013a275a0a5c25303b104d67058e17108104ce12088568243283c1db8c931191041e61c83b919a50186030876681e7086400340f18a0229e206ec537084a056c0bd8502818f156c55140b78696108204dc567003600244f487ca80bb15dc2c8401b84ba0174079813301e6026c0c685750036372c011c0e70ab2162c39382831465006e079818d0ab20484079809b031a15d400485590036039c07880ed02be05ac05b8d9b0506067c271832080370964079805d0012006c2f6825f0489006e079805d0136096400485b1045a063409485750ab208d47b48e4b09c60f241d48ded026a006c06e8d831c5e031c18681670642076c227864d004600c4087810712ed04d62718f690ab236241118283064104ce12c8f5c8243229433740d38ec2090c3e0409b81e63da4572805d84ba048407985590aea07e471280d3031a058c12f800900f2388400b801902963d6402e86f3026604d410389a90136083a09ac00901a61564090857519be12d2099c57506e215440de845f08d2163420f814c8243034c07980090bda072409081b281a7063407985591b5e15d400481991ed210bc272869909fa1144226813501a6186c04f805313521bc409940d38aea392c1e5818f133d008e68a8cb31a5a346c01180d2848b378c7aa422781da067a09ac145039204d2087c10f0991026e1cc809a8447112c05b420b89b607fa0d7c1cd02c103ce12e81550ab203cc2e585590aea372c0c682c90eaa1a741f6868e81e706bc6e580f3036506be0d78dcb01d615d42ac8223031a0b241058d890d3a)))) (q (q (ReplayFast.packedGroup 6 0x54051859b1091028e0a080a30012005441083e107be0d94718831701de13641d38dd1179e3dec14483f1087e18bc6e44133802a002440989c5034a20fc0a3884509ea04cc41083fd07be3c9418b868709be3dec23a84ba82670054004883f138a204c0998848828f00542ab8147018221220a3c009138a0054099c82107fa079c1588f7a82630e6c50540ef8502239c14f80ef0715048600a811d863a20b208cca8b0c79045e11988d2816702cc32240dd8cc23d02063c4ff14be1f22061c2d9059902d611b8610816718ac1bd406386ae0fe45c8403989be02ac159803880530ccc0e04015802a00a4031843d0022067a031c063005200242b382bb00df31cc44a406383ea00a60318021016601bc0148063074e37140aa40b380de00a403180b301620552059c06f02aa01bc03180290ace02666e2824d04ae02ac6fc8401079501be00a843d033a018c014806f074e371404c873507c2201c1d987d2816300c412c818f018501be00a843d033a018c12980c700c600a400a803100de0cc46e283bd0eee27ac1fe877880df00c470586750c7e156c12c806f115202cc605854f03ae069405882a101ba02d2063c06304a6018c12c802900c600543c1874b00df00c42d5820304ae031c0378ecc8053018c010806304b200a438b8029061200a401889971c1619d431f81ad088e0de4047c7f707b61fe2014c06304b200a439f807387b60f9c39e402980520e9c039881707be1fa414089b906ce2fa41c88d6280e70eec03940298052023c3c883db0f25023e120829280530054014806304a6023a083c9f315ce27da047c107022a023c0188e0b0cea195c031855702320d9c08b83db136a048408e8a00824300c47468eb50f32021c4ff411786ce00c470586750cae018c2ab89b3022e27dc08ec2250182085c3cc8c6f000d045e0188e8d1d6a045a08cc11500620c3208bc799010e27ca047c0311c1619d42b3808f0619045641183db105d041e5e18f4a820b02141208868819f04741ed83dd1255031e0f480cf0bce14f472f4063820a018c063800906be0b82082c063018e0024121815905c1031e03180091ed2264c121875907ba1d7203dc4df00f61dd2062c5671c6205c41f580a9013306940a640638132159c031835f1c61026611f856700c6222c718406380c602a404c8a5880c7031404c80630ace0ef416d8c7d01d21ef406383df062d031e140801c818b159c1718099006203143dd86751ced031631f856702e200c460580b9834a0afa059c63f035a0a142234099813202a411f8f0e813308fc031809918fa03a416d83bd003a0a0442f40998ace0b8c11f878f0abe00543b680630062159c2b586750c7e180c32b80990f2202cc4e2825d073602e4139842b039a12fc1ea824a8173097400a8031067a13640a082bf07023742059c23f0062266c4f54099847e217a047c63f035a111c07082891c9e2fa2031c26702fa099c11f804b87b61e42017cf791ddd007e0478038802b012c01085670096006c1ad804b002a00c400f81b5005d007e025802100c6012c6e5803b0012156400a803101360b9c2ad829b040a007c2798427088218dc33d8e0b075a090c1f48758803f159c15a83e9003e1f3a031c04b0ab20054018829b040a361402580211ed2018a043c577059d018e004817280970054018804b017e018c0438061013216ac6e28c73074e096412b80c3149a3a3475a81db018a136c13840af83b6041c746409982aa005402580bf010e0184018827f03b6096463b80c30c7e031a043c04b00c6005405f8263006206a410c82590c2e16ac04384e709b63bcc0a5809901f202bc07186d50ab627b46fb40af9a12341c00080b30bde26bc0da80af19210266025808709b6005405f82590062026408a86b2813300c40258063010e136c27382190b5610f41558325074e06241234087834a018c02582190b5600c400a808701f2096405f80990a22001c2bf8c03017a1b5204cc063009608642d58031002a021c07c8259017e02e404c80bd81c6297c09840b981f200c436a809998060952043c21904d6155c2bf8205005a362a031c04b010e086404c806309ce04ca031c04b010e086421e83690096021c10c8099024202e400a80bf00c2080c031803104b2030c0998a710106076c1388a4d02de03641944087887a02e405e8d05010e04cc7368ec9003a00fc6424087817a341421e808706ce39b414681a1007e0e2205ec1a500c502e644e809980c6012c00a80bf0062069403082590186156c04c84db13da076a04cc0150096018c0d282590186021c1b3855b006210f4764864f17d20e9c59b81db034209c405e8305109e28ea043c0150096018c0d282590062083c2b3896308120f346b840638096005405f80870432018a043c061018a096452f80c280c7021c025801500c6139c6f0814702320cd2031c015009602fc12c82570062018c08284db01720d9c7c583a7026a026433a853d180102e615b80b8820b012c12c8015017e018c2ab8116810f005402580bf020a0864043889c82bf0dbc06f414780d6019c0fd4087810e005402580bf020a04662ab84e7022f096405f8031021b04ac2bf4087802a012c05f81050312096421e808700c615ec2be84db04d6095c0bf809f1af61544509816904f60392082c031087a018432780c505e2) (q (ReplayFast.packedGroup 6 0x60c62f843d00da019c00c8e3500d60aa423340299b2e163469089c100aa00a4103406b800a029c0528147081e2c12019c005014a01240198553152a01aa014c2a918da00a2024c005014e027c00c80170022002421e8e731b2e0b0c02a804918e60f0c07a82a918da00a434d4049800a39cc25580a70092144c035802f0da101ae0028011001210f40d1404984b200142558e7300d601b40538517099e1364368402f81e6169a014c13b0221003e12b817f183a0d641b781868017052c0fd40058016002400a802f000a003c12c80291ce612ac2b7846f04a600b41a4887f10d61bb405e8a5f042210ac59f83eb118900b62b781bb0b5500a600a800f01322462007c00d0aa639cc255856f08de2b9444e8f2701fa09640d5808f0b4e1a040b04005805e002c0148e7904c606a400a843d0102059401c800503c2086430b824904ae02ac003831f1d02052c1a58345005a307c109800f0b72171c2ca85990e4a054c0fe4039801206940314005887a02040b28259034a001411284df015a095c01c4005834a10f4040825304b200240f680050112012409b85850d0e1a2432b864906a22edc4d38123146d01264d88bbf11a2281c0248a40810309644b785ab04ae094c10c81dd1d9a183c0168df906220d1c0d281ed000a12b40ab8d41123a2b72014c00b04b200bc00580d51ce612ac2b7846f0052020445c888f05d613bc04785a704a60c8c0d7886e8103002c01780d5005215bc2378d97095639cc2ab80fd0102044c273810c81030dac1be837f0101044e00580d5005e00a4004843d17aa068a014cdd5081215bc23784ab1ce6144456d8aff00522074215824d04ae158427a80ab1bea312c1798689069a192415740d5805e002c00a811301a9020607280810289044e45e81130432052c6f04113917a044c1b38bd5087a06ca089c3cd01dd035600a8b08805f002c12c802e818f09340cc40b589b216ac12b8dbb0c1e0c0418a8df8803f095c211815b003d02ce13f8253037201ea017c015005e002a051c2fb034501ee126816a805f00bc255859b001a200c4b788e4805f0024017807b023615bc23780a301660f0455480c6816703540518553016602d206ac7cf07d22aa43e640b381660fa41488c870c7a187c55487e5059a1fca059c80501661fd2051c7fd07d2028a05ac801031220f203dce73023500be00481a5005e018c6ea811c80c70ef46e2814c805f00bc6cb83c3012e01ec031882f104e2024059c56109e2047a031c07b07ca028c55487e500c61fca051caa90fd501ee41583e515521fba017c84916e620fa005c00b005e0f046ea8f4f13b900be03d800b014600bc73c843d0ade081c251846f1b2e0e9c12e84ab00120354089842901661e343fa87ff0f4a02d43fb411382de1ff206ac43d0f3620444008843107a1ebc162856506c2045a05ac365046613b42b281128147002c03d856f1b2e0f1c255802f094610f4103846f04ba15d440f8f3d018602d405140c390120f6c40340a381461f0a05ac4ed0aca047a051c81d0f5a0924610877c80f700bc00581591b2e0f0c2558e730ade11bc2a9800900f5023e2558e0c80f7023c03d80a3016a20340d687f4816b13bc2b18a5f08561f643fe87971d0e120c1f583610c7a1fac3a18a6d04761eb2051c80f1076030c3ed407b8fba2044400884300f620f2047c8470fc2212c40288411d0e18f408c861f108e111440a402f8016023c0518dd5078210f42b78207094611bc2bb84ab0aa619e40178ae51b0a1c840b48f910c7e198c6bc835713b9028e005843d011e15bc10384a308de365c1d384ab0aa6002405180d502de02ce148843f07ba18f421488070f220d842b280b501650356148883d0f36204421483610aca05ca051c00b011e15bc25180090146035473c87fd0f1a39e43fa87f706ca15942b7846f04ba06dc3d240d58016023c2b78d97078e128c2378009028203543c9881710120d942b2825d0f5606de11987ec81ab10f410383570aee0f6c5e182490ef23e4432087bd0cca35e2051c00b0956200400584ab1cf2207a047c00b0956028c1e08e731baa05a404786791e26035414885ba82d309bc41340a3801612ac00481690ade39cc23780a2816702cc21f40a38aa605bc0c48a5f014506b63e88119052210fa051c42906e61f843cf881505220d842b2843f07d221fc31e80a3047629b43d9418988520dcc21e87dd058a212c3cd88110ac20d840b9c3e90fde13643bf82331c321eba0b7c3dd103505a600584ab02b2365c2b78e73078611bc3e787fd0fea2004061880482b3002c0a3ce730956050404b881f12c604540f38b9105620d5c4044141904e04ce1ed881a814711d43f787e501861fca03dc56508ea384c6038f068017005408d81210012005421e855700f631f42fc80a3108a20840d2800b026215e43b7865f02d208ec335400b8012387c4e28015107e13d42fc82891ef6053423a82f51a3e2fdc18b81cd05e6002c3c040a38aae0304090807b0bf20a240048e1f138a005442480a3107e035608c843e8147035403dc07b002a028a08fc47503c5028e004855710420f841ef8e3104760c5a03dc0150012204c090813304be069441f80a3023e1bdc055882107c20f7c718831700f6106a08fc845107e15d40988557109220841ef83171b0a3dec08f87808147) (ReplayFast.packedGroup 6 0x44c0d2882f104e13c439f81290ab60d9c1b9803101fe0a745f68bd5074e07e4074813515ce25cc3b780cd0cea19ec1a78f3d0cae18e42b8824481870444006826704b2003408881a5009e04541d4810d1d6e19cc31689630ff2030c6858826822b146c08a804f079a013407f82c0822b0034089c00510490446006804f105904362af855d16bd041e00286cc801b0a3c00683db01c2040e3de823f0f210386027831c808b0b44247400d84b203f41ab804f034a0f6c0068eaf077627ec28d8106801b0694027800d1f460eec1ab8ae7026500361ed8b9b07b606940228b8d06ae11ec27885250cc617d41f283db001a3b6457e8bed053a07e4070876f03a228aa022c3db06ae04dc02280d7171903fe140847d181d03f61ed8005103103de0028f3a81db073469e40db84fa25fc22940d789e203fa05dc04907c601b6036875881430014761882480670f9c019406b80d61d32039c72308a5013e0278e6f1ce60672027c9e1034d00fe2a980298afe03e417e8e0d0daa038c277809480330014441401590f2001600a80290d6200fc00c802900361564002843d00e6013c05d8dcb011219bc1b682bd1dd2149c05082608177013c039803f003200a400d8005087a035c05d802101b603ae2bc81ce81b7064c6e580210bb21c542ac82d5067e09440f88e188177372c00d88af18a2008411880ba81af013c01f8019000a10f438982db033d013e00c8029000a005421e804f1ed2372c0768089075e280a027c0190052006c00a804f01b606d407580d70af223fc13a85c681af005401488030032389406b40eb803201cc6e581b5009e00a400a8559000a10f43aa82c90176059414b83071f5a0bfc70082b91879036e00c8005087a1c4c00c8005087a117206bc3e90fe102f61f4880280e700140d3403d81d600f2027c021003300a400a86b1007e013c002802902e210f400c8bcb017e095c0bd80ab113e1414258404f809e00140148171002a00fc6e2822e809f013c00a80290235013e00a8029009e00fc1de8849000a05c421e8813033a096413f884d01fa2112027c00500520054027893307ba2522027c029000a00544ae88f302e200fc2ab83bd127e006412c825304aa257c47d895b0ac608cc2158aa30cda0d944a4403f824200a601480a500ce005c0088069000a00fc67e8021009e372c2b780f700e6365c0d3814308c6107c72c4073809e005c0088dcb01ee00847ae404f9cf2375401080a7014a0d6c205856f164a163201fc029000a10f41b440298ade001424f803f005215bc2378d9707860e9c1e08553000a10f4257804f02aa372c04481c304aa0384231807901ae0f7406d86450c5601cc1bd82910fa501ce1b08806809f00a46cb83c3000a013c1ee80d504a6055412b85ab00e600d2027c0291b2e001401f83c300da02f401a8738807f15bc002849f000a00a46cb83c3009e15bc23783c10aa610f4257803f020602240e1825508c601e408683dd07d2251c4a58945123e13bc2e78e24821b24c44948927125e24d42b183fd09de23e2081c0d507ba1d6201fc03f0069036e63b844705221f6a06bc0210f9e035c3ff407984be097403c40d78856200440284ef090626842e78e2514a901e60b18078817b00a46cb83c300da094c39c808584ae16ac039cecd010604e2036c78d047a1ee202ecd9700420f0c2b785530e2a04bc06d8575163d00fe6cb83c30ade154c12982570b563b340e481c50106052415185b2806b094c12b85ab13763b32014c03f006a00a46e5803b113a0ebc572403f800a00d46e5803b00da154c0758d7b00ba00840428f6905d621dc45c89a109de069c0fb8114806b01cc0148005087a01246cb825904a60e9c06b821f1796371c436831f007e00d47448ae51e8e02f206bc56f08de0bec06b889d10562b944cb8f2709ce020c53d40d7800a012417d82531b2e0efc06b882b020615bc23782fb011e2b6c02f898f15fd040e39d88b9111e03f62b18aa30c7e31c206bc93911da253c4a9894d11ee158c2158aa3046619b41b2894281ab1d743c8823d0f79028e3ab878b047a1eda039c07307b60354051879081ab00141474073805201cc0478bc2806700cc39640cf8326154c2ba8d970ade0f1c27980cf10da12ba067c45f0add00fe12b821f09c2227c01f8341001500fe44f8503183a06840e9803f05ad02f641387ab0faa20244b18545102d02b63b588e90f3d028e11e817c813310242e3408f84ae154c04184e70b4e362c46b4089844e372a014c029000a021624f856e805300a4002843d010a022404787bf0faa20ac3fc877b09160834148897d088e2ffc323805f0bd235dc0e38099105e15bc60484ae813313ac06b84ef104e16fc414408f811e19e47cc8485041a0d5c5ff82911f65023e18c808f07c6290a047c357090a1dc43dc820905222ffa044c085000a033a042c0191ed21cfc7b4807280db3da4042406b8ee208f43b640498ebe1efc11e879280671ccc11e87308053008400cc005087a0672002c015000a1ac42558005014e029404f80670032005c0088069001210f402480291b2e39cc71a8055078603ec15480330a2633f41308e59040e107c7108102806710f400880a2805339cc002801700120044052809f0092060c62f80f5006612ac0538019087a144c0148049000a005c00880a5013e))) (q (q (ReplayFast.packedGroup 6 0x1441a8005001a00142b3833904b220e42ad8031003220cc2778567104a1f5c0df83570471006600080050ace0ce400a81b902e9003e000818b000a003c19c80291baa0062007c005001e079401480051b2e0efc240400f800200a40078005173a3d0c002821907ce23046f081b90295003e2738219001e020c017400f843209ac12b8d97077e39cc273825901f205fc03e82cb0016395400740298002062c01f8005066e0004014803f0062001412c88390fae202c1d983aa807f00040c5803f005212ac00080050672086c25580050b5609e201fc03f0316000201fc029095603da017caa9001500a6000818b003e001401483391cf21fec791800500520ce42b7846f1ce6154c00084e71b0a36bc0954029803e000400282190b561c440028001003e096401488350c2e095c05581a509ce0864256802f016e03cc2068249056900be10c83cb19ee09fc4ca857e805308642d580051cf239cc17d8511005e121a00fc00103160282006cef510490006000801f0ace003418b83df02050036000801f000a0cdc34c800c803f0964006c0010ace001400f8337005200ac000801f0986007c000856702e200fc0d282bf008a0c5c4e284f10ab600c40068f7b06a616246e083b907e2020405440458002007c0068005066e00fc020804a807f00a4000801f0ace001419b802b0002007c2b38045062e2714018803f1c1619ec2b884c3159e159c0b8803104ee02e2022c0290002001400f83370ace00ac000801f09860114025c0a907ba040a022c001000a007c19b84e3007e00a42b3817101fe0a740fc86c90322127407282bf00e203a41aa816d091e0c0c139403f846a2b3a014c01f0002159c71883e10205007e000800d0052007c6e283a70161007e0148001058e0034002800100521b3400f804105dd00a60068029018e1cdc014c00d000200c4014855509c600fc2d581270afd00fe006801f005b00e40aa401f801a00a400f8154805300040068031000a20e40148dc5074e063a014c005021100060068029000205c473c806d005a0fa4051402d805a1a64022402d80520004006802d078205c2016c029008a00040068171015a01ac6cb856f1cf22f241d3846f093601b419d8377005a00fc02583fd01a9012e3ad878f047a1eea01fc4f11d561a2434586310ae2342c7c18f41120500b63b187c3047a1e5a014c00d005a05e42d5825704a6108c0148037880221647664029800200340168259005201140bc84230b56095c0158229082500b612c800d00020114016803701f200a41a1803f082e138c3d884e30aaa38dc58d403f84d60034000802d006e00a40bd8073008a1554016800d000200dc07c8029068605ec02d82fd03bd00de63e82db0b5a03d2016c00d00522464022801f005900d61768184805b00a40b2401f89c60a7400f8037065100a6006804500022f2412c80350052003473c8e68805300340228bc91cde155400084e3005a09ac73c856f038a00a2016c4e3179239bc73c88e1007d00060d2804b001a0114254802d0002387c401869904c90006022807b094e012c030800d095200b4015814d0e1e000203dc00d008a12a4016804b109220fc7bd89c50ac201ec18b835301ae0fc405e8081877a17e41b38ddd073d01ee08d8041877a0102000c3170f0238c407c83430001012e02284a90096046a038caef12fe0c82025c045005a003473c807b01c2129c26e825b01b6204c7bd8781107e0c5c158804b005638c40d8807117de24b2025c781094e097c37b804b04ba077442286e30262073469d407b834a01ec00680451cf21a641ca407b801a39e401688131ef627144248781107e39ac278847b01ba00b40068e79107e01147bd8849138a204c735807b1eae04a423d8e7906e61054187829d03f206440728d7b01d2123c13681ef15223c1c066864b07fe0ff432b82f91bc901ee10e8e30808b011400280758ff60f7440c4045800a003473c8836805b0034016807b13aa01d41e081a5029a280c03a81a5029a03e41e0834304b21554271804503da1444602857e808b15542718e190cd2011203dc00d005a01ec03ac5ab04ae01d4307407b87820014460803901e100b603d8225065e00b203dc00d005a12a40d2808104b201ec50182590952155405a813d03bd01ee12984a9016601ea040c02d09522464254816504a609640d284a909c60a7404b89e303da14440ee8081110a232c46388711156030c430408187c22d6c1f081ed0a22278c5c9814f171a2af40618a2a805b00340468dc5010200b41e5408d801a023407640f187d62cea076c0050c1902360028e7904f10006038808d000101ce039878080f701ec0f68e0d0a41030e15880ec812f138c1298259086205da040ce7901660202045ce8d03b501ce3f880f90686022c14a8748809f095c127400d812e030c006804f19261e4a027c00d0186013c133406189ba129c2aa8577086201ca027c0f113aa044c006c0c3001a0f6c081400d84b2030c00680fd020e013c015810501850036061800d00c203f607e80f1009e00ac086831b0185043607e89d501e3003440f40e1834a188a066c5631e4a2a5c7834037806e3c32025c0f104ba075a006c00d018609043c9800d0186090402540c3809e0384416400d801a1d7c006811104ce096400689dd001a3d2c00681110186) (ReplayFast.packedGroup 6 0x372c00181951cde0084005801500262f9c24c87a9145a08ac2ff401380020024003800f0a9a372c01d800d0af215d40098003001600540108e6f032a08b42cc810f006208140978965057a149c1304015824a0ef4174400b800200340078dcb0076000c73780090026002c38c8a0480170004006800f1b9600ec00180211cde065400480131ed204945f3822d0b3201fc0874003800e001400080090006002c6ea8014801f00340038001001e10bc023400f800a00040048003001a001c007803d001600561e08882802703240294007800200240068003000e371c00d8013032a126400a857904560ab200ac00d002600040038be71c96131c6e54013800e003400080050012000c6e3800a800f00340008013000e39bc00d4007801a000400780030012004c0ca822d18a239bc0038015040a1664018810e802b0034009842f00021564007800700760054737800918a2000c7258905122e12442638e4305ba0a1c5e287b508420e3c1534007800200340098009000606541168463000e0004006800f08c611bc0098e6f0006392c248801912ca11341418a3b056a00240ca8025003a026c12189eb0f760ff43de401d9092043c145827500690066004812e802b000c000800d0026003c7378009032a08b42ac83cb1ed2190c092837f059201dc23180068027000c00680010012001400580131ed2022400a8079019d0056001801501d6003400280010012004c0448dcb1ed21fec0118f22802b0004009800d1b9606d407380091ed20014001800b0ab207541e385730b86119439383c700a211da009c00500020024001800b001a156400a85750ade003c00982c908be3a8a00ac00500020024001800b001a003c009805d025e3eaa009c00d000200140048003001615643218e7905921f1c0c0829b0a8d003e6e58000801b0634000400b81a620da001c0210003000c0068001000a00541e0800f02e215542728013000a003400180150782003c000802f0032065c0b880bf1bda155412c842f04a6002c07c802d057a0cb407c80050782003c27285550afe007c17e8031068500660008015001a000c1e08171000a003c2aa84e5005e00642d5857f04ae38642a6803708ca0e9200cc02f000a003400180150782003c24c846f02e2000412c8555085e006407c801d089e065c6f6802d06da0af42b6801f073e3e142bb8550803f03e41e08005001e13942aa83a70afe15dc17e80e30686022c36a401d81f213942aa8197039615fc02c82fd01c60d0c36a80af141d006622785f8802b000c0068001002a15bc0b88253010a00140068003002a15bc007802f000213940b882531bda1554111800b89ca065c21784530aaa09fc2bf89610f12002c0ec8e81003a006406f8299084900560178003001a000400a817104a60214006802f002a05c40008259000a003c272801f056a0f2c002800f1bda032a00fc171000a003c2aa84e508de115413f857f032e153474080590426007c0498595089e0e141c483a7013a03d418580d108ca118c2db84f90b6a009c0038019147a12e4553854702ce232c09682f6803f139414e832908c607cc00340158006126c0028e7900e9004e70c808480070004050801f001a00540b880bf04b2004c2728555000637b4017842f08a600a402f85b90ca206f401c402989ca10bc22987890e0603641e783750051007e00080030142004c006801502e20964015801f032e32146f684b3085e15540ae805f0b71007e22780a0802b004c6ea800d0176004c0018dd50002023c57240138026028400681711cde00ba009c0a100260054006800115ca0ea41e2819700b2170c5eb40158142000c0098259005601341e68963081203bc02f8d688027000412c80a109ca000c0068d9704a60f1c009805912c602646e94003801a000c0198048800700040018015179613942aa801f003203040a5401f817e094c12b8bcb113e05fc60e81d3089e0b5a001c01f01f20054017842f1cde000c0008555079e065c016836d057a0e8a01cc3cf0e3200042aa800d1c6e170c0cb897a805f00340d3402d803a13cc740815e803309a400c4029832e007200fc001002a0034001819706ce0964014801f070e013c07a4029813a25b200fc1a7032e0164217876f06ce0e342728555010e15447408c1f163a007c1c180f508a603440ec84f908c6001c719859504ae010c0a881010b9e09a40f985b50b7a2a3c100810b0b25007e0af801c8017065c6bd4003801a000c00540198f4211aa005c1051179000e0008259002a39bc2b78019001609ac0e280030a22007c2e78ba1012900660008259002a39bc005826b000614442b781c509ca102400c801f0b8e173c03288d50129007e000851f0029006633e85110812171c2e7806507e602442768c2c800739bc272843103d6000a005c001002a13946d6825718922a3417d800a801f1b3441b400d800a0034255801f001e25bc3d48338801f000400684ab000a062c19c800f0062003400f8001031600a40028259007220e43eb835d0755003e00680010956062c0028278801b00040c58001001a003c110802907820062007c00d0052003c062802d001e00a400683c1062e0f0416f402d805a003c014800d0782010471883eb100500b6014800d0782003c00cc0050671003e006802d00510036000818b001e)) (q (ReplayFast.packedGroup 3 0x2a240954009800a199c73781a6800b000400280090016006c1ad400b831a39bc0014009800a000400182bb1cde00140d38001000612a415d40058002000c0028e6f034a0084003400580420012003c6910d62090434a400580020044002800300ae066a002c00104b20014003806318e60552003c0010006005c0088009000e03ea004c259000612a400080a716ee14645448b77014e14640038719079e3d64052809f00ce01a40bf8c6d0d7613ec68b40078dde1b42002c001000612a40d4806f0022027c02a80a7014a019c03483cd082201342eb8d910d41000e00080050d4d00060008009000e003400785790aea) (ReplayFast.packedGroup 1 0x2029400285790aea09840108001014a00142ba857904c215dc09f80a70006002400381a50a32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26508 : (runProg 6 (evenMask 217) (s26508,get4 s26508 0) p26508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h82 h83 h91 h94 h95 h100 h104 h109 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u81 := (R u83 (R u82 (R u65 Z840 65) 82) 83)
  have u18 := (R u82 Z864 82)
  have u19 := (R u83 Z917 83)
  have u87 := (R u95 (R u83 (R u71 Z1172 71) 83) 95)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u95 (R u91 (R u83 Z1372 83) 91) 95)
  have u89 := (R u95 (R u91 (R u83 Z1378 83) 91) 95)
  have u75 := (R u95 (R u91 (R u83 Z1384 83) 91) 95)
  have u123 := (R u95 (R u91 (R u83 Z1385 83) 91) 95)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have good : Claims4 f s26508 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4865 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1145 7),Z5400,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2432,Z6160,Z2432,Z2432⟩,Z3589⟩,⟨⟨Z291,(R Z4997 u100 100),Z291,Z291⟩,⟨(R u65 Z1701 65),(R Z5629 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2677,Z6713,Z2677,Z2677⟩,Z3875⟩,⟨⟨(R Z515 u12 12),Z5117,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1900,Z5732,Z1900,Z1900⟩,⟨Z2853,Z7075,Z2853,Z2853⟩,(R (R Z4484 u100 100) u109 109)⟩,⟨⟨(R Z807 u76 76),Z5270,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z2171,(R Z5824 u109 109),Z2171,Z2171⟩,Z3211,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1224,Z5552,Z1224,Z1224⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6252,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3689⟩,⟨⟨(R u71 Z320 71),Z5015,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1758,(R Z5663 u100 100),Z1758,Z1758⟩,⟨Z2699,Z6859,Z2699,Z2699⟩,(R (R Z4016 u12 12) u76 76)⟩,⟨⟨(R Z647 u109 109),Z5141,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5762 u109 109),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2888,Z7299,Z2888,Z2888⟩,(R Z4636 u109 109)⟩,⟨⟨(R u82 (R Z914 u81 81) 82),Z5295,(R u82 (R Z914 u81 81) 82),(R u82 (R Z914 u81 81) 82)⟩,⟨(R (R Z2238 u75 75) u123 123),Z5844,(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,Z3351,(R (R (R Z4814 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4897 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1409 28),Z5586,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z6452,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u7 Z344 7),Z5045,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5688 u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2746,Z6893,Z2746,Z2746⟩,Z4100⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5164,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u71 Z2016 71),Z5780,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z7687,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u82 Z1009 82),(R (R Z5355 u100 100) u109 109),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z2274,Z5872,Z2274,Z2274⟩,Z3413,(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4935,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 (R Z1603 u87 87) 95),(R Z5609 u109 109),(R u95 (R Z1603 u87 87) 95),(R u95 (R Z1603 u87 87) 95)⟩,⟨Z2645,Z6628,Z2645,Z2645⟩,Z3826⟩,⟨⟨Z440,Z5070,Z440,Z440⟩,⟨Z1830,(R Z5705 u100 100),Z1830,Z1830⟩,⟨(R u126 Z2813 126),Z6940,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4224 u109 109)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5196 u100 100),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u57 Z2086 57),Z5799,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z7828,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4762 u12 12) u76 76)⟩,⟨⟨Z1076,Z5378,Z1076,Z1076⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6030,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3519,(R (R (R Z4848 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4869 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1195,Z5512,Z1195,Z1195⟩,⟨(R Z2448 u109 109),(R Z6176 u75 75),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3616⟩,⟨⟨Z296,Z5003,Z296,Z296⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨Z2681,Z6733,Z2681,Z2681⟩,Z3883⟩,⟨⟨Z599,Z5123,Z599,Z599⟩,⟨(R Z1921 u109 109),Z5736,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2862,Z7126,Z2862,Z2862⟩,(R Z4500 u100 100)⟩,⟨⟨(R u82 Z902 82),Z5274,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z2187 u110 110),(R Z5828 u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z4787 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4885 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1228,(R Z5562 u109 109),Z1228,Z1228⟩,⟨(R u57 Z2509 57),(R Z6276 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨(R u71 Z331 71),Z5022,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1762 u100 100),(R Z5669 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2707,Z6867,Z2707,Z2707⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z652,(R Z5149 u109 109),Z652,Z652⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5766 u109 109),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7381,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4712⟩,⟨⟨Z970,Z5307,Z970,Z970⟩,⟨Z2243,Z5851,Z2243,Z2243⟩,Z3359,(R (R (R Z4818 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4901 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1447,(R Z5591 u100 100),Z1447,Z1447⟩,⟨(R u82 Z2590 82),(R Z6476 u104 104),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3784⟩,⟨⟨(R u71 Z365 71),Z5051,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1817 u67 67),(R Z5693 u100 100),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2764,Z6897,Z2764,Z2764⟩,Z4120⟩,⟨⟨Z705,(R Z5170 u109 109),Z705,Z705⟩,⟨(R u71 Z2022 71),Z5784,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z7732,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z1025,(R Z5362 u100 100),Z1025,Z1025⟩,⟨(R Z2291 u76 76),Z5968,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3427,(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4945,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u95 Z1640 95),Z5614,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u83 Z2655 83),Z6648,(R u83 Z2655 83),(R u83 Z2655 83)⟩,Z3830⟩,⟨⟨Z473,Z5078,Z473,Z473⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨Z2821,Z7014,Z2821,Z2821⟩,Z4252⟩,⟨⟨(R Z780 u12 12),(R Z5239 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u121 Z2117 121),Z5810,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u28 Z3091 28),(R Z7843 u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R (R Z4766 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R Z5382 u109 109),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6044,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3534,(R (R Z4852 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4873 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1205,(R (R Z5524 u100 100) u109 109),Z1205,Z1205⟩,⟨Z2452,(R Z6208 u75 75),Z2452,Z2452⟩,Z3642⟩,⟨⟨(R u7 Z305 7),Z5007,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1726,Z5648,Z1726,Z1726⟩,⟨Z2685,Z6746,Z2685,Z2685⟩,(R (R Z3980 u12 12) u76 76)⟩,⟨⟨Z615,(R Z5127 u100 100),Z615,Z615⟩,⟨Z1925,(R Z5753 u109 109),Z1925,Z1925⟩,⟨(R Z2873 u87 87),(R Z7158 u104 104),(R Z2873 u87 87),(R Z2873 u87 87)⟩,(R Z4524 u109 109)⟩,⟨⟨(R u82 Z906 82),Z5278,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2198,(R Z5832 u109 109),Z2198,Z2198⟩,Z3320,(R (R (R Z4791 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4889 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1233 u87 87),Z5575,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u121 Z2538 121),Z6304,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3719⟩,⟨⟨(R u7 Z336 7),(R Z5032 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1773,(R Z5673 u100 100),Z1773,Z1773⟩,⟨(R Z2716 u100 100),Z6878,(R Z2716 u100 100),(R Z2716 u100 100)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z657,Z5154,Z657,Z657⟩,⟨(R u7 Z1986 7),Z5770,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2917,Z7483,Z2917,Z2917⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u28 Z990 28),Z5312,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2248,Z5857,Z2248,Z2248⟩,Z3380,(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4909 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1498 u89 89) u94 94),(R Z5596 u100 100),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R u82 Z2605 82),Z6504,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3795⟩,⟨⟨Z387,Z5056,Z387,Z387⟩,⟨Z1822,(R Z5697 u100 100),Z1822,Z1822⟩,⟨Z2770,Z6920,Z2770,Z2770⟩,(R Z4144 u100 100)⟩,⟨⟨(R u7 Z716 7),Z5176,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2041,Z5788,Z2041,Z2041⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u123 123),Z7806,(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R u121 (R Z2964 u89 89) 121) u123 123)⟩,(R (R Z4754 u12 12) u76 76)⟩,⟨⟨Z1046,Z5366,Z1046,Z1046⟩,⟨(R u46 Z2297 46),Z6000,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3443,(R (R (R Z4840 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z267,Z4977,Z267,Z267⟩,⟨(R u1 Z1666 1),Z5618,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,Z6672,Z2667,Z2667⟩,Z3854⟩,⟨⟨Z485,Z5084,Z485,Z485⟩,⟨Z1838,Z5716,Z1838,Z1838⟩,⟨Z2830,Z7036,Z2830,Z2830⟩,(R Z4284 u109 109)⟩,⟨⟨Z788,(R Z5251 u100 100),Z788,Z788⟩,⟨(R Z2131 u109 109),Z5816,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z7849,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u82 Z1109 82),(R Z5391 u109 109),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,Z3550,(R (R Z4857 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1219,Z5544,Z1219,Z1219⟩,⟨Z2463,(R Z6228 u75 75),Z2463,Z2463⟩,Z3649⟩,⟨⟨(R u7 Z315 7),Z5011,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1744,(R Z5653 u100 100),Z1744,Z1744⟩,⟨Z2693,(R Z6834 u104 104),Z2693,Z2693⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨Z625,(R Z5135 u100 100),Z625,Z625⟩,⟨(R u46 Z1935 46),Z5758,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2877 u87 87),(R Z7287 u75 75),(R Z2877 u87 87),(R Z2877 u87 87)⟩,Z4580⟩,⟨⟨(R u82 Z910 82),(R Z5286 u109 109),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z2217,(R Z5836 u109 109),Z2217,Z2217⟩,Z3328,(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4893 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z5580,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨(R u121 Z2550 121),(R Z6332 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3756⟩,⟨⟨(R u7 Z340 7),Z5038,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1791,(R (R Z5680 u100 100) u109 109),Z1791,Z1791⟩,⟨Z2735,Z6885,Z2735,Z2735⟩,Z4077⟩,⟨⟨Z680,Z5158,Z680,Z680⟩,⟨(R u7 Z1993 7),Z5776,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2929 u104 104) u128 128),Z7665,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u83 Z1002 83),Z5342,(R u83 Z1002 83),(R u83 Z1002 83)⟩,⟨Z2256,Z5866,Z2256,Z2256⟩,Z3386,(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z4924,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u95 (R u91 Z1586 91) 95),Z5601,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨Z2634,Z6524,Z2634,Z2634⟩,Z3805⟩,⟨⟨(R u65 Z418 65),Z5064,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1826,(R Z5701 u100 100),Z1826,Z1826⟩,⟨(R u126 Z2806 126),Z6928,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4179⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5187,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z2051,(R Z5793 u109 109),Z2051,Z2051⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7817,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4758 u12 12) u76 76)⟩,⟨⟨(R (R Z1071 u81 81) u87 87),(R Z5374 u109 109),(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,⟨(R Z2321 u61 61),Z6016,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3471,(R (R (R Z4844 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z287,Z4989,Z287,Z287⟩,⟨(R u65 Z1694 65),Z5624,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,Z6700,Z2671,Z2671⟩,Z3861⟩,⟨⟨(R Z489 u76 76),Z5112,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1893,(R Z5728 u109 109),Z1893,Z1893⟩,⟨Z2840,Z7062,Z2840,Z2840⟩,Z4412⟩,⟨⟨Z800,(R Z5260 u109 109),Z800,Z800⟩,⟨(R u46 Z2154 46),(R Z5820 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z4776 u12 12) u76 76) u109 109)⟩,⟨⟨(R u82 Z1121 82),(R Z5395 u109 109),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2407,(R Z6104 u75 75),Z2407,Z2407⟩,Z3570,(R (R Z4861 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4866 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1182,Z5401,Z1182,Z1182⟩,⟨Z2433,Z6162,Z2433,Z2433⟩,Z3591⟩,⟨⟨Z293,(R Z4998 u100 100),Z293,Z293⟩,⟨(R u65 Z1703 65),(R Z5630 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2678,Z6715,Z2678,Z2678⟩,Z3880⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5118,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1903,Z5733,Z1903,Z1903⟩,⟨Z2854,Z7076,Z2854,Z2854⟩,(R Z4488 u100 100)⟩,⟨⟨(R Z809 u76 76),Z5271,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2177,(R Z5825 u109 109),Z2177,Z2177⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4783 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4882 u12 12) u76 76) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1225,(R Z5559 u109 109),Z1225,Z1225⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6264,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3690⟩,⟨⟨(R u71 Z322 71),Z5018,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1759 u100 100),(R (R Z5664 u100 100) u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2701,Z6861,Z2701,Z2701⟩,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩,⟨⟨(R Z649 u109 109),Z5142,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5763 u109 109),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2897,Z7300,Z2897,Z2897⟩,(R Z4640 u109 109)⟩,⟨⟨(R u82 (R Z915 u81 81) 82),Z5296,(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R (R Z2239 u75 75) u123 123),Z5846,(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,Z3353,(R (R Z4815 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4898 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z1412 28),(R Z5588 u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2584 u18 18) u58 58),Z6464,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,Z3780⟩,⟨⟨(R u71 Z361 71),Z5046,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5689 u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2757,Z6894,Z2757,Z2757⟩,Z4104⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5165 u109 109),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u71 Z2018 71),Z5781,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R Z7723 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u82 Z1012 82),(R Z5356 u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2280,Z5956,Z2280,Z2280⟩,Z3422,(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4941,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1606,Z5610,Z1606,Z1606⟩,⟨(R u83 Z2646 83),Z6632,(R u83 Z2646 83),(R u83 Z2646 83)⟩,Z3827⟩,⟨⟨Z459,Z5071,Z459,Z459⟩,⟨Z1831,(R Z5706 u100 100),Z1831,Z1831⟩,⟨(R u126 Z2815 126),Z6942,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4236⟩,⟨⟨Z758,Z5199,Z758,Z758⟩,⟨(R u57 Z2089 57),Z5800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),Z7831,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4763 u12 12) u76 76)⟩,⟨⟨Z1079,Z5379,Z1079,Z1079⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6032,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3527,(R (R Z4849 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4870 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1197,Z5519,Z1197,Z1197⟩,⟨(R Z2449 u109 109),(R Z6188 u75 75),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3619⟩,⟨⟨Z297,(R Z5004 u109 109),Z297,Z297⟩,⟨Z1715,Z5637,Z1715,Z1715⟩,⟨Z2682,Z6740,Z2682,Z2682⟩,Z3884⟩,⟨⟨Z605,Z5124,Z605,Z605⟩,⟨(R Z1922 u109 109),Z5737,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2863,Z7145,Z2863,Z2863⟩,(R Z4504 u100 100)⟩,⟨⟨(R u82 Z903 82),Z5275,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z2188 u110 110),(R Z5829 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u95 Z3257 95),(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4886 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1229 u87 87),(R Z5564 u109 109),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u57 Z2512 57),Z6284,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z5027,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1763,(R Z5670 u100 100),Z1763,Z1763⟩,⟨Z2710,Z6872,Z2710,Z2710⟩,(R (R Z4035 u12 12) u76 76)⟩,⟨⟨Z653,Z5150,Z653,Z653⟩,⟨Z1977,(R Z5767 u109 109),Z1977,Z1977⟩,⟨(R (R Z2904 u54 54) u64 64),Z7392,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4720⟩,⟨⟨(R u28 Z987 28),Z5308,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2244,Z5852,Z2244,Z2244⟩,Z3372,(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4902 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5592 u100 100),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u82 Z2596 82),Z6484,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3786⟩,⟨⟨(R u71 Z366 71),Z5052,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1819,(R Z5694 u100 100),Z1819,Z1819⟩,⟨Z2766,Z6898,Z2766,Z2766⟩,Z4124⟩,⟨⟨(R u7 Z707 7),(R Z5171 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2023 71),Z5785,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R Z7798 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z1027,Z5363,Z1027,Z1027⟩,⟨(R (R Z2292 u76 76) u100 100),Z5972,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3428,(R (R Z4837 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4969,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5615,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u83 Z2658 83),Z6652,(R u83 Z2658 83),(R u83 Z2658 83)⟩,Z3833⟩,⟨⟨Z476,(R Z5080 u109 109),Z476,Z476⟩,⟨Z1835,Z5712,Z1835,Z1835⟩,⟨Z2825,(R Z7029 u104 104),Z2825,Z2825⟩,Z4264⟩,⟨⟨Z782,Z5245,Z782,Z782⟩,⟨(R u121 Z2119 121),Z5812,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7844 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4767 u12 12) u76 76)⟩,⟨⟨(R u82 Z1103 82),Z5387,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6056,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3545,(R (R Z4854 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4874 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1206,(R Z5528 u100 100),Z1206,Z1206⟩,⟨(R Z2453 u109 109),(R Z6212 u75 75),(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3644⟩,⟨⟨(R u7 Z308 7),Z5008,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1729,Z5650,Z1729,Z1729⟩,⟨Z2686,(R Z6757 u75 75),Z2686,Z2686⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z618,(R Z5128 u100 100),Z618,Z618⟩,⟨(R u46 Z1926 46),Z5754,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2874 u87 87),Z7167,(R Z2874 u87 87),(R Z2874 u87 87)⟩,Z4528⟩,⟨⟨(R u82 Z907 82),Z5283,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z2207,(R Z5833 u109 109),Z2207,Z2207⟩,Z3322,(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4890 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1242 57),Z5577,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2541 121),Z6308,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩,⟨⟨(R u7 Z337 7),(R Z5033 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1787,(R Z5676 u100 100),Z1787,Z1787⟩,⟨(R Z2717 u100 100),Z6879,(R Z2717 u100 100),(R Z2717 u100 100)⟩,(R (R Z4048 u12 12) u76 76)⟩,⟨⟨Z663,Z5155,Z663,Z663⟩,⟨(R u7 Z1987 7),Z5771,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2925 u104 104) u128 128),Z7484,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u83 (R u82 Z997 82) 83),(R Z5332 u109 109),(R u83 (R u82 Z997 82) 83),(R u83 (R u82 Z997 82) 83)⟩,⟨Z2250,Z5858,Z2250,Z2250⟩,Z3382,(R (R Z4825 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R Z4913 u109 109),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R u95 (R u91 Z1580 91) 95),(R Z5597 u100 100),(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨Z2607,Z6508,Z2607,Z2607⟩,Z3799⟩,⟨⟨(R u1 Z389 1),Z5059,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1823,(R Z5698 u100 100),Z1823,Z1823⟩,⟨Z2771,Z6924,Z2771,Z2771⟩,(R Z4160 u109 109)⟩,⟨⟨(R u7 Z720 7),Z5177,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2042,(R Z5789 u109 109),Z2042,Z2042⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7808 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4755 u12 12) u76 76)⟩,⟨⟨Z1047,Z5369,Z1047,Z1047⟩,⟨(R u46 Z2299 46),Z6004,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3445,(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109)⟩⟩,⟨⟨⟨Z268,Z4980,Z268,Z268⟩,⟨(R u1 Z1672 1),Z5621,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z6680 u104 104),Z2668,Z2668⟩,Z3858⟩,⟨⟨Z486,Z5086,Z486,Z486⟩,⟨Z1871,(R Z5725 u109 109),Z1871,Z1871⟩,⟨Z2834,Z7056,Z2834,Z2834⟩,Z4304⟩,⟨⟨Z794,(R Z5253 u100 100),Z794,Z794⟩,⟨Z2136,(R Z5817 u109 109),Z2136,Z2136⟩,⟨(R (R Z3123 u92 92) u128 128),Z7851,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R (R (R Z4772 u12 12) u76 76) u100 100)⟩,⟨⟨(R u82 Z1114 82),(R Z5392 u109 109),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2402,(R Z6084 u104 104),Z2402,Z2402⟩,Z3551,(R (R Z4858 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1221,Z5545,Z1221,Z1221⟩,⟨(R u46 Z2469 46),(R Z6232 u75 75),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3651⟩,⟨⟨(R u7 Z316 7),Z5012,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1746,(R (R Z5655 u100 100) u109 109),Z1746,Z1746⟩,⟨Z2694,Z6837,Z2694,Z2694⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨Z628,(R Z5136 u100 100),Z628,Z628⟩,⟨Z1937,Z5759,Z1937,Z1937⟩,⟨Z2878,(R Z7288 u75 75),Z2878,Z2878⟩,(R Z4624 u109 109)⟩,⟨⟨(R u82 (R Z911 u81 81) 82),(R Z5288 u109 109),(R u82 (R Z911 u81 81) 82),(R u82 (R Z911 u81 81) 82)⟩,⟨Z2220,(R Z5837 u109 109),Z2220,Z2220⟩,Z3333,(R (R Z4796 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4894 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5581,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R Z2556 u81 81),Z6340,(R Z2556 u81 81),(R Z2556 u81 81)⟩,Z3763⟩,⟨⟨(R u7 Z341 7),Z5039,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1803,(R (R Z5683 u100 100) u109 109),Z1803,Z1803⟩,⟨(R (R Z2740 u54 54) u61 61),Z6886,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4080⟩,⟨⟨Z683,Z5161,Z683,Z683⟩,⟨(R u7 Z1995 7),Z5777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2930 u104 104) u128 128),Z7671,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R u83 Z1003 83),Z5351,(R u83 Z1003 83),(R u83 Z1003 83)⟩,⟨Z2259,Z5868,Z2259,Z2259⟩,Z3388,(R (R Z4829 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),(R Z4925 u100 100),(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨(R u95 (R u91 Z1591 91) 95),Z5604,(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨(R Z2635 u19 19),Z6528,(R Z2635 u19 19),(R Z2635 u19 19)⟩,Z3818⟩,⟨⟨(R u65 Z422 65),(R Z5065 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1827,(R Z5702 u100 100),Z1827,Z1827⟩,⟨(R u126 Z2807 126),Z6934,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4180⟩,⟨⟨(R u71 Z740 71),Z5188,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2052,(R Z5794 u109 109),Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z7821,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4759 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u81 81) u87 87),Z5375,(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6020,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3472,(R (R (R Z4845 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z288,(R Z4991 u100 100),Z288,Z288⟩,⟨(R u65 Z1695 65),(R Z5625 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2672,Z6704,Z2672,Z2672⟩,Z3862⟩,⟨⟨(R Z490 u76 76),Z5113,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1894,(R Z5729 u109 109),Z1894,Z1894⟩,⟨Z2848,Z7064,Z2848,Z2848⟩,(R Z4440 u109 109)⟩,⟨⟨Z804,Z5266,Z804,Z804⟩,⟨(R Z2160 u58 58),(R Z5821 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3197 126),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R Z1126 u94 94),(R Z5396 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2408,Z6108,Z2408,Z2408⟩,Z3581,(R (R Z4862 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4867 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1183,Z5402,Z1183,Z1183⟩,⟨Z2434,Z6168,Z2434,Z2434⟩,Z3613⟩,⟨⟨Z294,(R Z5000 u100 100),Z294,Z294⟩,⟨(R u65 Z1704 65),(R Z5631 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2679,Z6716,Z2679,Z2679⟩,Z3881⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5120,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1919 u109 109),Z5734,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2857,Z7078,Z2857,Z2857⟩,(R Z4492 u100 100)⟩,⟨⟨(R Z810 u76 76),Z5272,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2183 u110 110),(R Z5826 u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z4785 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4883 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1226,(R Z5560 u109 109),Z1226,Z1226⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6268,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3691⟩,⟨⟨(R u71 Z324 71),Z5019,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1760 u100 100),(R Z5665 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2703,(R Z6864 u104 104),Z2703,Z2703⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R Z650 u109 109),Z5146,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5764 u109 109),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7301,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4641 u109 109)⟩,⟨⟨(R u91 (R u83 Z952 83) 91),Z5304,(R u91 (R u83 Z952 83) 91),(R u91 (R u83 Z952 83) 91)⟩,⟨(R (R Z2241 u75 75) u123 123),Z5847,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,Z3355,(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4899 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5589 u100 100),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z6468,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,Z3782⟩,⟨⟨(R u71 Z362 71),Z5047,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5691 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2758,Z6895,Z2758,Z2758⟩,Z4108⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5168 u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u71 Z2019 71),Z5782,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7728,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z1015,(R Z5360 u100 100),Z1015,Z1015⟩,⟨(R Z2289 u100 100),Z5960,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3424,(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4942,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1623 28),Z5611,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u83 Z2649 83),(R Z6636 u104 104),(R u83 Z2649 83),(R u83 Z2649 83)⟩,Z3828⟩,⟨⟨(R Z461 u12 12),Z5072,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1832,(R Z5709 u109 109),Z1832,Z1832⟩,⟨(R u126 Z2816 126),Z6976,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4240⟩,⟨⟨Z774,(R Z5235 u100 100),Z774,Z774⟩,⟨(R u57 Z2095 57),Z5805,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z7832,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4764 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5380,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6036 u75 75),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3528,(R (R Z4850 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4871 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1200,(R Z5521 u100 100),Z1200,Z1200⟩,⟨(R Z2450 u109 109),(R Z6192 u75 75),(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3620⟩,⟨⟨Z298,Z5005,Z298,Z298⟩,⟨Z1723,Z5644,Z1723,Z1723⟩,⟨Z2683,Z6741,Z2683,Z2683⟩,Z3886⟩,⟨⟨Z606,Z5125,Z606,Z606⟩,⟨(R Z1923 u109 109),Z5741,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2865,(R Z7147 u104 104),Z2865,Z2865⟩,(R Z4512 u100 100)⟩,⟨⟨(R u82 Z904 82),Z5276,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z2189,(R Z5830 u109 109),Z2189,Z2189⟩,(R (R Z3258 u123 123) u128 128),(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4887 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1230 u87 87),(R Z5565 u109 109),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u57 Z2518 57),Z6288,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨Z334,(R Z5029 u109 109),Z334,Z334⟩,⟨(R Z1764 u100 100),(R Z5671 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2713 u100 100),(R Z6874 u104 104),(R Z2713 u100 100),(R Z2713 u100 100)⟩,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z654,Z5151,Z654,Z654⟩,⟨(R u7 Z1981 7),Z5768,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2905,Z7393,Z2905,Z2905⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R u28 Z988 28),Z5310,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2245,Z5854,Z2245,Z2245⟩,Z3373,(R (R Z4821 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z4903 u12 12) u76 76),Z164,Z164⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5594 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u82 Z2599 82),Z6488,(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3787⟩,⟨⟨(R u71 Z368 71),Z5053,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1820,(R Z5695 u100 100),Z1820,Z1820⟩,⟨Z2767,Z6899,Z2767,Z2767⟩,Z4128⟩,⟨⟨(R u7 Z710 7),Z5174,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z2024 u104 104),Z5786,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2959 121),Z7799,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4751 u12 12) u76 76)⟩,⟨⟨Z1032,Z5364,Z1032,Z1032⟩,⟨(R (R Z2293 u76 76) u100 100),Z5984,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3430,(R (R (R Z4838 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4971 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1659,Z5616,Z1659,Z1659⟩,⟨(R Z2660 u123 123),(R Z6656 u104 104),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3835⟩,⟨⟨Z483,Z5081,Z483,Z483⟩,⟨Z1836,Z5714,Z1836,Z1836⟩,⟨Z2826,Z7031,Z2826,Z2826⟩,(R Z4268 u100 100)⟩,⟨⟨(R Z783 u12 12),Z5246,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u121 Z2123 121),Z5814,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3118 u123 123) u128 128),(R Z7845 u104 104),(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z1106,Z5389,Z1106,Z1106⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6060,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3546,(R (R Z4855 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4875 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1207,(R Z5530 u100 100),Z1207,Z1207⟩,⟨Z2454,(R (R Z6216 u75 75) u104 104),Z2454,Z2454⟩,Z3645⟩,⟨⟨(R u7 Z309 7),Z5009,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1735,Z5651,Z1735,Z1735⟩,⟨Z2689,Z6764,Z2689,Z2689⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z620,(R Z5131 u100 100),Z620,Z620⟩,⟨Z1928,Z5756,Z1928,Z1928⟩,⟨(R Z2875 u87 87),Z7168,(R Z2875 u87 87),(R Z2875 u87 87)⟩,(R Z4560 u109 109)⟩,⟨⟨(R u82 Z908 82),Z5284,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z2210,(R Z5834 u109 109),Z2210,Z2210⟩,Z3324,(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4891 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1288,Z5578,Z1288,Z1288⟩,⟨(R u121 Z2544 121),Z6324,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3733⟩,⟨⟨(R u7 Z338 7),(R Z5034 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1788,(R Z5678 u100 100),Z1788,Z1788⟩,⟨(R Z2718 u100 100),Z6883,(R Z2718 u100 100),(R Z2718 u100 100)⟩,Z4052⟩,⟨⟨(R u46 Z667 46),Z5156,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u7 Z1990 7),Z5772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2926 u128 128),Z7488,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨(R u83 (R u82 Z999 82) 83),Z5333,(R u83 (R u82 Z999 82) 83),(R u83 (R u82 Z999 82) 83)⟩,⟨Z2253,Z5860,Z2253,Z2253⟩,Z3384,(R (R (R Z4826 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z4914,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u95 Z1582 95),Z5598,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2613,Z6512,Z2613,Z2613⟩,Z3801⟩,⟨⟨(R u1 Z392 1),Z5060,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1824,(R Z5699 u100 100),Z1824,Z1824⟩,⟨(R u126 Z2800 126),Z6925,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4168⟩,⟨⟨(R u7 Z723 7),Z5180,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2044,(R Z5791 u109 109),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7810 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4756 u12 12) u76 76) u100 100)⟩,⟨⟨Z1058,Z5371,Z1058,Z1058⟩,⟨(R u46 Z2304 46),Z6008,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3469,(R (R (R Z4842 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z269,(R Z4983 u109 109),Z269,Z269⟩,⟨(R u65 Z1689 65),Z5622,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,(R Z6684 u104 104),Z2669,Z2669⟩,Z3859⟩,⟨⟨(R Z487 u76 76),Z5087,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1879,(R Z5726 u109 109),Z1879,Z1879⟩,⟨Z2836,Z7060,Z2836,Z2836⟩,(R Z4376 u100 100)⟩,⟨⟨Z798,(R Z5255 u100 100),Z798,Z798⟩,⟨(R u46 Z2147 46),(R Z5818 u109 109),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7852,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u82 Z1115 82),(R Z5393 u109 109),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2404,Z6092,Z2404,Z2404⟩,Z3564,(R (R Z4859 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R Z4879 u12 12) u76 76) u109 109),(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1222,Z5549,Z1222,Z1222⟩,⟨Z2472,Z6236,Z2472,Z2472⟩,Z3661⟩,⟨⟨(R u7 Z317 7),(R Z5013 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1755,(R Z5656 u100 100),Z1755,Z1755⟩,⟨Z2696,Z6856,Z2696,Z2696⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨Z631,Z5138,Z631,Z631⟩,⟨Z1956,Z5760,Z1956,Z1956⟩,⟨Z2884,(R Z7292 u75 75),Z2884,Z2884⟩,(R Z4628 u109 109)⟩,⟨⟨(R u82 (R Z912 u81 81) 82),(R Z5290 u109 109),(R u82 (R Z912 u81 81) 82),(R u82 (R Z912 u81 81) 82)⟩,⟨Z2226,Z5841,Z2226,Z2226⟩,Z3335,(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4895 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1405 28),Z5583,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2560,Z6344,Z2560,Z2560⟩,Z3775⟩,⟨⟨(R u7 Z342 7),Z5040,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1805,(R (R Z5685 u100 100) u109 109),Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),Z6889,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4092 u109 109)⟩,⟨⟨Z689,Z5162,Z689,Z689⟩,⟨(R u7 Z1996 7),Z5778,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z7672,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4743 u12 12) u76 76) u109 109)⟩,⟨⟨(R u83 Z1006 83),(R Z5352 u100 100),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2269,Z5869,Z2269,Z2269⟩,Z3390,(R (R (R Z4830 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4926,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u95 (R u91 Z1592 91) 95),Z5606,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨Z2640,Z6532,Z2640,Z2640⟩,Z3821⟩,⟨⟨(R u65 Z431 65),Z5066,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1828,(R Z5703 u100 100),Z1828,Z1828⟩,⟨(R u126 Z2809 126),Z6938,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4200⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5190,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z2053,(R Z5795 u109 109),Z2053,Z2053⟩,⟨(R u57 Z3020 57),(R Z7823 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4760 u12 12) u76 76) u109 109)⟩,⟨⟨(R Z1073 u87 87),Z5376,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6024,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3473,(R (R (R Z4846 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z289,(R Z4992 u100 100),Z289,Z289⟩,⟨(R u65 Z1698 65),(R Z5626 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,Z6708,Z2674,Z2674⟩,Z3866⟩,⟨⟨(R Z492 u76 76),(R Z5115 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1897,(R Z5730 u109 109),Z1897,Z1897⟩,⟨Z2850,Z7070,Z2850,Z2850⟩,(R Z4469 u100 100)⟩,⟨⟨(R Z805 u76 76),Z5268,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z2164,(R Z5822 u109 109),Z2164,Z2164⟩,(R u126 Z3204 126),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R u7 Z1132 7),Z5397,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2413,Z6124,Z2413,Z2413⟩,Z3585,(R (R Z4863 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1193,Z5417,Z1193,Z1193⟩,⟨Z2435,(R Z6172 u75 75),Z2435,Z2435⟩,Z3615⟩,⟨⟨Z295,Z5002,Z295,Z295⟩,⟨Z1706,Z5635,Z1706,Z1706⟩,⟨Z2680,Z6732,Z2680,Z2680⟩,Z3882⟩,⟨⟨(R Z519 u27 27),Z5121,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1920,Z5735,Z1920,Z1920⟩,⟨Z2859,Z7116,Z2859,Z2859⟩,(R Z4496 u100 100)⟩,⟨⟨(R u82 Z901 82),Z5273,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z2185 u110 110),(R Z5827 u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z4786 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4884 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1227,(R Z5561 u109 109),Z1227,Z1227⟩,⟨Z2507,Z6272,Z2507,Z2507⟩,Z3696⟩,⟨⟨(R u71 Z326 71),Z5020,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1761 u100 100),(R Z5668 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2705,Z6865,Z2705,Z2705⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R Z651 u109 109),Z5148,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1975 u110 110),(R Z5765 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7303,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4684⟩,⟨⟨(R (R u83 (R (R Z966 u67 67) u81 81) 83) u87 87),Z5305,(R (R u83 (R (R Z966 u67 67) u81 81) 83) u87 87),(R (R u83 (R (R Z966 u67 67) u81 81) 83) u87 87)⟩,⟨Z2242,Z5849,Z2242,Z2242⟩,Z3357,(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4900 u12 12) u76 76),Z141,Z141⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R (R Z5590 u100 100) u109 109),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z6472,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R u71 Z363 71),Z5049,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5692 u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2761,(R Z6896 u104 104),Z2761,Z2761⟩,Z4112⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5169 u109 109),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u71 Z2021 71),Z5783,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),Z7729,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z1023,(R Z5361 u100 100),Z1023,Z1023⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5964 u75 75),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3425,(R (R Z4835 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4944 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5613,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u83 Z2652 83),Z6644,(R u83 Z2652 83),(R u83 Z2652 83)⟩,Z3829⟩,⟨⟨Z472,(R Z5076 u100 100),Z472,Z472⟩,⟨Z1833,Z5710,Z1833,Z1833⟩,⟨(R u126 Z2818 126),(R Z7011 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4244⟩,⟨⟨(R Z779 u12 12),Z5238,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u121 Z2112 121),Z5809,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z7838,Z3071,Z3071⟩,(R (R Z4765 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5381,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6040,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3530,(R (R (R Z4851 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4872 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1203,(R Z5522 u100 100),Z1203,Z1203⟩,⟨(R Z2451 u109 109),(R Z6204 u75 75),(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3632⟩,⟨⟨(R u7 Z304 7),Z5006,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1724,Z5647,Z1724,Z1724⟩,⟨Z2684,(R Z6743 u104 104),Z2684,Z2684⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z609,Z5126,Z609,Z609⟩,⟨Z1924,Z5743,Z1924,Z1924⟩,⟨Z2868,(R Z7153 u104 104),Z2868,Z2868⟩,Z4516⟩,⟨⟨(R u82 Z905 82),(R Z5277 u109 109),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z2196,(R Z5831 u109 109),Z2196,Z2196⟩,Z3318,(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4888 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1231 u87 87),Z5571,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2535 121),Z6292,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3718⟩,⟨⟨(R u7 Z335 7),(R Z5030 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1765,(R (R Z5672 u100 100) u109 109),Z1765,Z1765⟩,⟨(R Z2715 u100 100),(R Z6876 u104 104),(R Z2715 u100 100),(R Z2715 u100 100)⟩,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨(R u46 Z656 46),Z5153,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u7 Z1984 7),Z5769,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2911,Z7397,Z2911,Z2911⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z989,Z5311,Z989,Z989⟩,⟨Z2247,Z5855,Z2247,Z2247⟩,Z3375,(R (R Z4823 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4904,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u95 Z1487 95),(R Z5595 u100 100),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u82 Z2602 82),Z6492,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3789⟩,⟨⟨(R Z386 u104 104),Z5054,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1821,(R Z5696 u100 100),Z1821,Z1821⟩,⟨Z2769,Z6900,Z2769,Z2769⟩,Z4140⟩,⟨⟨(R u7 Z714 7),Z5175,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2036,Z5787,Z2036,Z2036⟩,⟨(R u121 Z2961 121),Z7801,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨Z1038,(R Z5365 u109 109),Z1038,Z1038⟩,⟨(R (R Z2294 u76 76) u100 100),Z5988,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3441,(R (R (R Z4839 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z247,Z4972,Z247,Z247⟩,⟨(R u1 Z1663 1),(R Z5617 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6664,Z2666,Z2666⟩,Z3840⟩,⟨⟨Z484,Z5083,Z484,Z484⟩,⟨Z1837,Z5715,Z1837,Z1837⟩,⟨Z2827,Z7032,Z2827,Z2827⟩,Z4272⟩,⟨⟨Z787,(R Z5248 u100 100),Z787,Z787⟩,⟨(R u121 Z2125 121),Z5815,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z7848 u104 104),(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R u82 Z1108 82),(R Z5390 u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u46 Z2370 46),Z6076,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3547,(R (R Z4856 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1208,(R Z5543 u109 109),Z1208,Z1208⟩,⟨Z2459,(R Z6224 u75 75),Z2459,Z2459⟩,Z3647⟩,⟨⟨(R u7 Z314 7),Z5010,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1743,Z5652,Z1743,Z1743⟩,⟨Z2691,Z6827,Z2691,Z2691⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z621,(R Z5132 u100 100),Z621,Z621⟩,⟨Z1931,Z5757,Z1931,Z1931⟩,⟨(R Z2876 u87 87),Z7169,(R Z2876 u87 87),(R Z2876 u87 87)⟩,Z4568⟩,⟨⟨(R u82 Z909 82),(R Z5285 u109 109),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z2216,(R Z5835 u109 109),Z2216,Z2216⟩,Z3326,(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4892 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u28 Z1291 28),Z5579,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u121 Z2547 121),Z6328,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3742⟩,⟨⟨(R u7 Z339 7),(R Z5035 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1790,(R Z5679 u100 100),Z1790,Z1790⟩,⟨Z2719,(R Z6884 u75 75),Z2719,Z2719⟩,(R Z4076 u100 100)⟩,⟨⟨Z679,(R Z5157 u109 109),Z679,Z679⟩,⟨(R u7 Z1992 7),Z5773,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7639,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u83 (R u82 Z1000 82) 83),Z5341,(R u83 (R u82 Z1000 82) 83),(R u83 (R u82 Z1000 82) 83)⟩,⟨Z2254,Z5864,Z2254,Z2254⟩,Z3385,(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4916,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u95 (R u91 Z1585 91) 95),(R Z5600 u109 109),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨Z2619,(R Z6516 u104 104),Z2619,Z2619⟩,Z3803⟩,⟨⟨(R u1 Z398 1),(R Z5061 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1825,(R Z5700 u100 100),Z1825,Z1825⟩,⟨(R u126 Z2803 126),Z6926,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4176⟩,⟨⟨(R u71 Z733 71),Z5181,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2047,(R Z5792 u109 109),Z2047,Z2047⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7813,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4757 u12 12) u76 76)⟩,⟨⟨(R (R Z1070 u81 81) u87 87),Z5372,(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨Z2310,(R Z6012 u104 104),Z2310,Z2310⟩,Z3470,(R (R (R Z4843 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z270,Z4984,Z270,Z270⟩,⟨(R u65 Z1692 65),Z5623,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,(R Z6688 u104 104),Z2670,Z2670⟩,Z3860⟩,⟨⟨(R Z488 u76 76),Z5108,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1888,(R Z5727 u109 109),Z1888,Z1888⟩,⟨Z2839,Z7061,Z2839,Z2839⟩,Z4408⟩,⟨⟨Z799,(R Z5256 u100 100),Z799,Z799⟩,⟨Z2151,(R Z5819 u109 109),Z2151,Z2151⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z1118,(R Z5394 u109 109),Z1118,Z1118⟩,⟨Z2406,Z6100,Z2406,Z2406⟩,Z3568,(R (R (R Z4860 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4880 u12 12) u76 76) u109 109),Z35,Z35⟩,⟨Z1223,(R Z5551 u109 109),Z1223,Z1223⟩,⟨Z2487,Z6248,Z2487,Z2487⟩,Z3663⟩,⟨⟨(R u71 Z318 71),Z5014,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1756,(R Z5661 u100 100),Z1756,Z1756⟩,⟨Z2697,(R Z6858 u104 104),Z2697,Z2697⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z646,(R Z5140 u109 109),Z646,Z646⟩,⟨Z1957,(R Z5761 u109 109),Z1957,Z1957⟩,⟨Z2885,Z7295,Z2885,Z2885⟩,(R Z4632 u109 109)⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z5291 u109 109),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R Z2236 u123 123),Z5843,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3341,(R (R Z4798 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4896 u12 12) u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u28 Z1407 28),Z5584,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6348,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u7 Z343 7),Z5041,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1808,(R (R Z5686 u100 100) u109 109),Z1808,Z1808⟩,⟨(R (R Z2744 u54 54) u61 61),Z6890,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4093⟩,⟨⟨(R Z699 u94 94),Z5163,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u7 Z1997 7),Z5779,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z7683,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u82 Z1008 82),(R Z5353 u100 100),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2271,Z5871,Z2271,Z2271⟩,Z3412,(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4929 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 (R u91 Z1598 91) 95),Z5608,(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨(R u83 Z2643 83),Z6620,(R u83 Z2643 83),(R u83 Z2643 83)⟩,Z3823⟩,⟨⟨(R (R Z436 u75 75) u89 89),Z5069,(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨Z1829,(R Z5704 u100 100),Z1829,Z1829⟩,⟨(R u126 Z2812 126),Z6939,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4208 u100 100)⟩,⟨⟨(R u71 Z746 71),Z5192,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2055,Z5797,Z2055,Z2055⟩,⟨(R u57 Z3021 57),(R Z7825 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4761 u12 12) u76 76)⟩,⟨⟨(R (R Z1075 u81 81) u87 87),Z5377,(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6028,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3517,(R (R (R Z4847 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z290,(R (R Z4994 u100 100) u109 109),Z290,Z290⟩,⟨(R u65 Z1700 65),(R Z5628 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,Z6712,Z2675,Z2675⟩,Z3868⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5116,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1898,(R Z5731 u109 109),Z1898,Z1898⟩,⟨Z2852,Z7074,Z2852,Z2852⟩,(R Z4472 u100 100)⟩,⟨⟨(R Z806 u76 76),(R Z5269 u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2166,(R Z5823 u109 109),Z2166,Z2166⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R u7 Z1139 7),Z5398,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2418,Z6128,Z2418,Z2418⟩,Z3586,(R (R Z4864 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26508 ok26508)
