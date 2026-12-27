import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s13201 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1080961229026328720) (lf 9076870068535266394278) (lf 8855491092258906521644)) (node (lf 2214731785) (lf 55530505183301) (lf 679987) (lf 126457528238156)) (node (lf 2214797321) (lf 53331750395977) (lf 3391859) (lf 792708305771692040)) (node (lf 88859811084653856798556166) (lf 119311374647448) (lf 8264952076524132401176) (lf 891800691847757856))) (node (node (lf 2483134469) (lf 1387137825643986964) (lf 61030076801099) (lf 8486529193584326639668)) (node (lf 14161191059) (lf 40136939708425) (lf 16577781943) (lf 17047388244)) (node (lf 1269787) (lf 6107619411) (lf 810733703893778460) (lf 8560226073697495678984)) (node (lf 127555161366694) (lf 140202699612367) (lf 117657945423896) (lf 8560145027595900534826))) (node (node (lf 92919001391241) (lf 450585) (lf 925741) (lf 131953610063926)) (node (lf 117108525703317) (lf 57730333745161) (lf 3440925) (lf 17047486560)) (node (lf 88521223348365) (lf 118761551708308) (lf 1105992) (lf 8191291198819703324692)) (node (lf 8633859947400709554314) (lf 15101272273) (lf 100066027552796) (lf 7969885257028256448574))) (node (node (lf 112711552966797) (lf 140200551833775) (lf 9372026984762366017710) (lf 14362001480)) (node (lf 100615582834835) (lf 44535388872717) (lf 3375445) (lf 7969660047360073564168)) (node (lf 88521223381137) (lf 48934106603593) (lf 15301927012) (lf 7010483408616565243930)) (node (lf 11879702695) (lf 1876069) (lf 17046929436) (lf 999917870841004100)))) (node (node (node (lf 1597573) (lf 12282405043) (lf 62129454243941) (lf 100067638165556)) (node (lf 14026940557) (lf 56630687899719) (lf 2023603) (lf 17047322700)) (node (lf 84122774184073) (lf 123709085573325) (lf 3449251) (lf 7305766411889671651336)) (node (lf 127005338443943) (lf 1558297154224275482) (lf 1144016570134511640) (lf 7674737335355692335136))) (node (node (lf 10000375941) (lf 1482900) (lf 129207851638955) (lf 128654940913716)) (node (lf 1220629) (lf 57730333745223) (lf 1148553160883421374) (lf 128657222615126)) (node (lf 120409073885339) (lf 14295916691) (lf 810740300963545128) (lf 7453340366678639755276)) (node (lf 127555161366664) (lf 1144037465621446862) (lf 8855446045267516456984) (lf 7969849220534656024624))) (node (node (lf 1155211) (lf 1414164371814629418) (lf 1957999) (lf 8634031091878768312378)) (node (lf 99516339626117) (lf 120410416455883) (lf 3244321) (lf 131956697071716)) (node (lf 87971467526284) (lf 103367511432038939215151174) (lf 1080980467862077524) (lf 7010483406417541988374)) (node (lf 26941055131685) (lf 1859683) (lf 8412724189696705167388) (lf 8191327250706466537534))) (node (node (lf 1187979) (lf 139650796011694) (lf 9372022478413690945710) (lf 15704342600)) (node (lf 963853893275631750) (lf 13758972044) (lf 3539285) (lf 7305586267904576503816)) (node (lf 123156108116120) (lf 48934106505241) (lf 1080992562489983082) (lf 8560145018799807512602)) (node (lf 12819226795) (lf 15571132642) (lf 131952670539816) (lf 8560226107782356140102)))) (node (node (node (lf 1204363) (lf 12550856883) (lf 132506789404901) (lf 8634031088580233429044)) (node (lf 11879587985) (lf 963883583311200390) (lf 135255098540210) (lf 123159530176596)) (node (lf 88520954912905) (lf 1080987069898670284) (lf 3383707) (lf 936823494653018120)) (node (lf 8486322024707295297670) (lf 122060489244826) (lf 10201137176) (lf 936859778536783908))) (node (node (lf 319495) (lf 855784546461073558) (lf 129207784521898) (lf 17047126068)) (node (lf 46732801187861) (lf 57729796874309) (lf 17047617760) (lf 125358956118106)) (node (lf 981886983818403978) (lf 14698569923) (lf 954862086109429812) (lf 720657306655916052)) (node (lf 102816082665643) (lf 53332689952801) (lf 125354526933016) (lf 7674737344151785357360))) (node (node (lf 1155085) (lf 102816351084699) (lf 132507192090799) (lf 8634085135074296856634)) (node (lf 6641530511650192507012) (lf 129207314784459) (lf 3260711) (lf 17047535718)) (node (lf 2080595991) (lf 9076798002144061571270) (lf 14630871130) (lf 855766397136388118)) (node (lf 26941055082509) (lf 15772459235) (lf 8634103132980131954716) (lf 8781695118660283990078))) (node (node (lf 1433739) (lf 175926021586976) (lf 16175194345) (lf 116561923440716)) (node (lf 1253401) (lf 16040730831) (lf 3391835) (lf 720650711733633032)) (node (lf 2886000675) (lf 53332287234073) (lf 16107266160) (lf 8191147090228696973344)) (node (lf 1450033) (lf 61029808136231) (lf 1144016571476688940) (lf 8560262142076933308496)))) (node (node (node (lf 1597603) (lf 12550824083) (lf 131957033582820) (lf 8412724202890844700724)) (node (lf 1812127763) (lf 8486466157489704943750) (lf 17114783975) (lf 1144039663905570900)) (node (lf 720660063086346376) (lf 1080987069898653840) (lf 954846692946640920) (lf 7969885227341442498568)) (node (lf 128104984289447) (lf 53332690034775) (lf 8855355973274968883224) (lf 8781505954281794551846))) (node (node (lf 1630343) (lf 1107989974220062870) (lf 876621) (lf 112162400469046)) (node (lf 99516339626131) (lf 57729259970569) (lf 3195149) (lf 125359358771296)) (node (lf 1279039888305635348) (lf 1531272257522516036) (lf 139650191679542) (lf 7674566191972782178324)) (node (lf 129205167038635) (lf 123710025179345) (lf 17046896664) (lf 972881979022803006))) (node (node (lf 112710479126669) (lf 102816283967642) (lf 140203773485263) (lf 131953878499386)) (node (lf 7822230220957683957892) (lf 8634058123378647646346) (lf 3506491) (lf 630578717038575624)) (node (lf 53328528777241) (lf 9076798002144061472918) (lf 15033491552) (lf 8781505945485701529622)) (node (lf 11611226252) (lf 15504007363) (lf 8855491083462813499420) (lf 936859778536783940))) (node (node (lf 1695919) (lf 14161633475) (lf 16175145169) (lf 123158993305676)) (node (lf 1677910025) (lf 14966972615) (lf 3514795) (lf 765686706262540296)) (node (lf 15235113123) (lf 123709622493337) (lf 8412417942723020161048) (lf 7969849211738563002400)) (node (lf 97318390276241) (lf 135805324288199) (lf 112161729380396) (lf 97318390276241))))) (node (node (node (node (lf 1138821) (lf 1466419) (lf 9076843046387410583718) (lf 128654404042796)) (node (lf 9731940489) (lf 55531042054213) (lf 1666396739890462770) (lf 8855491109851092566092)) (node (lf 5972959257) (lf 62127843418185) (lf 3506547) (lf 7305703361494888349704)) (node (lf 100616656707747) (lf 123159866687640) (lf 98966247473176) (lf 936836688792551456))) (node (node (lf 4630814725) (lf 1482930) (lf 61030076604459) (lf 125356405981236)) (node (lf 10403111059) (lf 48933703852103) (lf 16577650871) (lf 123159664394326)) (node (lf 50031738724379) (lf 14430150867) (lf 954848891969896476) (lf 8560262102494514708488)) (node (lf 1044931881915957384) (lf 140202699579599) (lf 1144031963297529880) (lf 8781505956480817807402))) (node (node (lf 684626317392527492) (lf 434217) (lf 827469) (lf 17047142454)) (node (lf 99516071190661) (lf 1663051) (lf 3490077) (lf 126459138850916)) (node (lf 87971467575444) (lf 118761551708308) (lf 1138760) (lf 8191327227616722354196)) (node (lf 8633913990596238000266) (lf 15101272225) (lf 8412670146501176623132) (lf 8560199081786545356862))) (node (node (lf 6346382602072256233604) (lf 105015844192430) (lf 8855513644349823500462) (lf 15033172040)) (node (lf 118209782161559) (lf 114912724082829) (lf 3391829) (lf 5903633718300100444168)) (node (lf 123705863938201) (lf 48934106603545) (lf 15301959780) (lf 7010528444612839030810)) (node (lf 12819243183) (lf 6778560549) (lf 100066832859176) (lf 1044953867785797700)))) (node (node (node (lf 1204359) (lf 12550840499) (lf 57731273498697) (lf 12080185396)) (node (lf 10805715081) (lf 127007486173379) (lf 1859795) (lf 117661971955796)) (node (lf 119307280507029) (lf 132505178595533) (lf 3187075) (lf 7674701293364533772296)) (node (lf 127005875314855) (lf 1558295504352788506) (lf 918817891968155672) (lf 104458168549412))) (node (node (lf 81373256810629) (lf 4228309031) (lf 130857656139978) (lf 1144042960293019700)) (node (lf 29139004497941) (lf 48933166964745) (lf 2089201) (lf 131955757547606)) (node (lf 120409073868947) (lf 14698602707) (lf 11275395112) (lf 7969849200743446724620)) (node (lf 1400875) (lf 1843297) (lf 123155503644696) (lf 8191210149419573297200))) (node (node (lf 1269899) (lf 1414164371814629402) (lf 62129856929895) (lf 116560715481146)) (node (lf 117108525670533) (lf 129206509478091) (lf 3178789) (lf 17047519332)) (node (lf 2214846491) (lf 122610110881991) (lf 14228185172) (lf 7969714098252183502870)) (node (lf 26941055131661) (lf 6913040483) (lf 8634085118581622439964) (lf 8560262132181328658494))) (node (node (lf 1187975) (lf 516145) (lf 1974385) (lf 16107044936)) (node (lf 7896026202252887867526) (lf 13960323212) (lf 3408215) (lf 7674521149379438624776)) (node (lf 123156108116112) (lf 53332287332425) (lf 15704580202) (lf 8781505947684724785178)) (node (lf 16040452267) (lf 1876194) (lf 17047027752) (lf 8191327255104513048646)))) (node (node (node (lf 1597579) (lf 12282388643) (lf 128108608659625) (lf 116560312827956)) (node (lf 14027071633) (lf 1035941177349128326) (lf 7986798679) (lf 1144037464882282580)) (node (lf 119307817394325) (lf 1008921229322190992) (lf 702645113813434392) (lf 972852292208853000)) (node (lf 1384489) (lf 122060489179290) (lf 7822338305145354944536) (lf 855775193229410342))) (node (node (lf 1122439) (lf 1107989974220161190) (lf 1071985919098699946) (lf 8412553067204515938358)) (node (lf 86321931657363) (lf 44535120437257) (lf 3482023) (lf 128657491050586)) (node (lf 8043618171440365453450) (lf 14698569875) (lf 12080701492) (lf 6493974571253223391252)) (node (lf 129204361732267) (lf 53332287299617) (lf 126454038577176) (lf 891817184522174526))) (node (node (lf 80999653353768227677749252) (lf 104466155454634) (lf 140203773485287) (lf 1144037463137452090)) (node (lf 7822122132367603810436) (lf 129206509461699) (lf 3424565) (lf 131957099724906)) (node (lf 4228112411) (lf 8191327264458147414166) (lf 1026943869403299936) (lf 7305766419586253045782)) (node (lf 97318390292621) (lf 15369789635) (lf 8855464061865049227292) (lf 936857579513495620))) (node (node (lf 1695883) (lf 13624729795) (lf 16175194321) (lf 117661435084876)) (node (lf 1677910037) (lf 13893198023) (lf 3473755) (lf 7305631303900850290696)) (node (lf 11476983971) (lf 123709622509781) (lf 2080903) (lf 855771894694527008)) (node (lf 97318524526761) (lf 128108608643271) (lf 8412634126500250615852) (lf 8560289163674697580624)))) (node (node (node (lf 7158066364012550996100) (lf 1482805) (lf 131957033582760) (lf 8634085131775761973300)) (node (lf 10134659219) (lf 44535120453701) (lf 17114783959) (lf 128657088397396)) (node (lf 7969714099905612644488) (lf 1728595) (lf 10201653272) (lf 8560181037701221892104)) (node (lf 128104447402121) (lf 123710025195735) (lf 112160387203096) (lf 7674755353052736733222))) (node (node (lf 79790579942186610048679940) (lf 9076653868811560468630) (lf 876589) (lf 125356540198966)) (node (lf 117108525670547) (lf 57730333810761) (lf 3277079) (lf 1144039664710877280)) (node (lf 1279039888305635340) (lf 1531272257522515988) (lf 12483354682) (lf 7969714097152671875092)) (node (lf 129205167055019) (lf 15101321433) (lf 92369446043676) (lf 1044939574134472766))) (node (node (lf 112711552868493) (lf 1564735) (lf 140203773452495) (lf 17047175226)) (node (lf 7822230220957885309060) (lf 8634058124478159274122) (lf 3522875) (lf 6272523563778688778248)) (node (lf 6509830173) (lf 9076798001593970114710) (lf 139653010219104) (lf 891795194289618966)) (node (lf 11812577420) (lf 15504007331) (lf 128653330300956) (lf 972891874627551300))) (node (node (lf 927837190414745734) (lf 15235375299) (lf 16175145137) (lf 8634103159368411021388)) (node (lf 5972893719) (lf 16040714439) (lf 3539297) (lf 792708304429416456)) (node (lf 1017911383730471075) (lf 123159866687700) (lf 85772107743256) (lf 8191210140623480274976)) (node (lf 132503030833321) (lf 128108608413863) (lf 116559775957036) (lf 132503030833321))))) (node (node (node (node (lf 1204357) (lf 3959857203) (lf 9076870067985174806694) (lf 131952938975276)) (node (lf 10805715085) (lf 55531042086981) (lf 2023651) (lf 128656551526476)) (node (lf 5972893705) (lf 62128917192781) (lf 3539315) (lf 7674638242969750470664)) (node (lf 127004935774371) (lf 123159866671256) (lf 100065759117336) (lf 972865486348386336))) (node (node (lf 9463472261) (lf 12148162708) (lf 58830516477995) (lf 1144039661758087220)) (node (lf 12013756563) (lf 57729796874311) (lf 17114587327) (lf 125358687682646)) (node (lf 102814874558611) (lf 14698586323) (lf 1053928083772227612) (lf 7010456379322219577356)) (node (lf 127554691580040) (lf 1144037465621479638) (lf 1144034162320818200) (lf 8781650071668893925418))) (node (node (lf 756683911430455428) (lf 434201) (lf 827437) (lf 112162668904506)) (node (lf 117108257235077) (lf 58829979623499) (lf 3522845) (lf 8855491123045232099428)) (node (lf 87971467575436) (lf 14295908500) (lf 1026937272333533268) (lf 5903651740395191353366)) (node (lf 8633913991695749628042) (lf 15101206689) (lf 8634031075386093895708) (lf 7969930293024530235454))) (node (node (lf 7526974222789667537028) (lf 139650796044470) (lf 9372026984762365821102) (lf 15301640264)) (node (lf 118209782145171) (lf 13960323274) (lf 3424597) (lf 7010438362724686807048)) (node (lf 123705863938193) (lf 53332287348809) (lf 15436144742) (lf 855768596159643674)) (node (lf 16040468655) (lf 15571132642) (lf 123156577386536) (lf 1071984262045827140)))) (node (node (node (lf 1335431) (lf 12148170915) (lf 62129454243913) (lf 112162266251316)) (node (lf 11879456905) (lf 127008023044291) (lf 1859763) (lf 8412724220483030745172)) (node (lf 119307817394327) (lf 123709085556881) (lf 3219847) (lf 7969849198544423469064)) (node (lf 127005875298467) (lf 120410684874907) (lf 1008889885857742872) (lf 1044939574134423588))) (node (node (lf 73735) (lf 4228309015) (lf 130857656139946) (lf 131953475846196)) (node (lf 46731190542357) (lf 57729259986953) (lf 2089185) (lf 17047404630)) (node (lf 837755303000948874) (lf 14430134467) (lf 11543830572) (lf 8560145011103226118156)) (node (lf 58827831877675) (lf 53332690018385) (lf 1144037460855750680) (lf 891809487940780080))) (node (node (lf 1400971) (lf 1414162721943142426) (lf 132507192090855) (lf 1144030866067587130)) (node (lf 117110136348821) (lf 120410282221763) (lf 3195173) (lf 128658296356966)) (node (lf 2214846487) (lf 122610110881943) (lf 14362402902) (lf 7969741119849947774998)) (node (lf 24741897609229) (lf 7181492323) (lf 1144037461124186140) (lf 8781623061066245931070))) (node (node (lf 1433745) (lf 516129) (lf 62129856716849) (lf 2080840)) (node (lf 963870386017198214) (lf 14027448523) (lf 3490135) (lf 7969669054559328321544)) (node (lf 123156108083344) (lf 53332287332377) (lf 15704612970) (lf 7010555469509138186272)) (node (lf 16040452263) (lf 1900773) (lf 100067101294636) (lf 8560262136579375169606)))) (node (node (node (lf 1335443) (lf 12282388627) (lf 132506789404841) (lf 1144030865664933940)) (node (lf 14027202705) (lf 1035945575395639430) (lf 7986798647) (lf 8486529211176512684116)) (node (lf 119307280490633) (lf 1080978823360118928) (lf 756688309341978648) (lf 1044909887320522760)) (node (lf 22542605918217) (lf 120410617757850) (lf 8265060162915189489688) (lf 7305766428382346068006))) (node (node (lf 1237127) (lf 1107989974220161174) (lf 925803) (lf 12214403126)) (node (lf 99516071190675) (lf 57730333745221) (lf 3211529) (lf 131956025983066)) (node (lf 981886983751221386) (lf 1744981) (lf 12214919222) (lf 7010483405318030360596)) (node (lf 102815948431523) (lf 1585320401457315920) (lf 128653061865496) (lf 909831583300091966))) (node (node (lf 112709673787525) (lf 104466155454618) (lf 131407411994831) (lf 125356808634426)) (node (lf 7822230220957885309074) (lf 129207314768067) (lf 3359035) (lf 17047568490)) (node (lf 4228112407) (lf 9076798002144061571222) (lf 1053965467167572064) (lf 7674701301061115166742)) (node (lf 11812577450) (lf 15369789603) (lf 125354795368476) (lf 972886377069330500))) (node (node (lf 1433735) (lf 14161600707) (lf 16175194289) (lf 119860458373196)) (node (lf 18143619768329) (lf 14966972619) (lf 3490139) (lf 7674566185375712411656)) (node (lf 12013854883) (lf 119311441764505) (lf 2080907) (lf 7305766425083811184672)) (node (lf 132503030849709) (lf 131407277777095) (lf 8633995055385167888428) (lf 132503030849709)))) (node (node (node (lf 1089541) (lf 3557187621) (lf 131957033566376) (lf 123157382692916)) (node (lf 10403094675) (lf 48933166964805) (lf 17114783927) (lf 1144042962440503380)) (node (lf 972865490711134356) (lf 5839167571) (lf 10201686040) (lf 7674755336560062316552)) (node (lf 128104984289417) (lf 140202833862871) (lf 116558433779736) (lf 855777392252665898))) (node (node (lf 92918464454789) (lf 450613) (lf 925797) (lf 128655075131446)) (node (lf 117110136283283) (lf 48933703852041) (lf 3375389) (lf 128657893703776)) (node (lf 1279038238836817932) (lf 1531272257522401300) (lf 12483387450) (lf 8191075026037589147668)) (node (lf 129205167022243) (lf 123710025179297) (lf 8264952078723155656732) (lf 1071961172301348926))) (node (node (lf 95118293049477) (lf 4228341815) (lf 140203773452463) (lf 13690830920)) (node (lf 47832447000599) (lf 44535388921925) (lf 3408193) (lf 6493884492663606050824)) (node (lf 6509830169) (lf 1777753) (lf 1053967666190827620) (lf 936831191234412566)) (node (lf 3154468903) (lf 15772442819) (lf 1144042958682406940) (lf 999913472794427460))) (node (node (lf 1140957193) (lf 1017928978064261315) (lf 16174948529) (lf 8855464088253328293964)) (node (lf 1677893641) (lf 16040845519) (lf 3285391) (lf 7010510420318724866056)) (node (lf 88253503491431971867082756) (lf 1008925627905638552) (lf 92369177608216) (lf 8560145022098342395936)) (node (lf 132503030833297) (lf 131407143297191) (lf 8855464070661142249516) (lf 132503030833297))))) (node (node (node (node (lf 1335429) (lf 3959873587) (lf 1908841) (lf 17047060524)) (node (lf 11879456909) (lf 1630279) (lf 2023635) (lf 131955086458956)) (node (lf 88520954929301) (lf 62128917192777) (lf 3252619) (lf 855758700554993672)) (node (lf 100617059377319) (lf 1558297154224275530) (lf 1144014371111223320) (lf 999887084515262496))) (node (node (lf 10000343173) (lf 12148162708) (lf 131407411765419) (lf 126455917625396)) (node (lf 7748434236364146507923) (lf 44535120453641) (lf 140203773386943) (lf 1144039664039788630)) (node (lf 120407060603027) (lf 14295916739) (lf 10470121500) (lf 855760899578249228)) (node (lf 1044931881915957384) (lf 1144037465621479630) (lf 8412724187497681911832) (lf 855780690787549232))) (node (node (lf 106507) (lf 335897) (lf 630829) (lf 8412670162993851039802)) (node (lf 117110136316053) (lf 113813212455107) (lf 3211553) (lf 128658162139236)) (node (lf 86321998758028) (lf 14497259668) (lf 1053958870097805396) (lf 7010456384819777716246)) (node (lf 1417261) (lf 1013431976446263456) (lf 116558702215196) (lf 8560226103384309628990))) (node (node (lf 7527046280383705464964) (lf 139650796044462) (lf 9372026984762097385646) (lf 15435874376)) (node (lf 819738705199775878) (lf 114362968260748) (lf 3490133) (lf 675614715459846152)) (node (lf 88521156264080) (lf 53332287348761) (lf 15436177510) (lf 7969849208440028119066)) (node (lf 11745452199) (lf 15571132642) (lf 125355600674856) (lf 7969930297422576746566)))) (node (node (node (lf 1597575) (lf 12148170899) (lf 62129454227529) (lf 8412670159695316156468)) (node (lf 14026940553) (lf 127008023109831) (lf 1728691) (lf 8634085149367948017748)) (node (lf 119307280507017) (lf 132505178579089) (lf 3416479) (lf 891787497708224520)) (node (lf 6715398561535624495238) (lf 122060489244874) (lf 1080947480969412632) (lf 972886377069330468))) (node (node (lf 188423) (lf 3691307031) (lf 130857655943338) (lf 1144046258827952180)) (node (lf 46732801155093) (lf 48933703852101) (lf 1974497) (lf 123159932829786)) (node (lf 981870491076804746) (lf 14430134419) (lf 11543863340) (lf 5903633724897170210836)) (node (lf 96218878664867) (lf 53332690018337) (lf 8855464059666025971736) (lf 936845484885573680))) (node (node (lf 1663115) (lf 105015911211163) (lf 132507192090831) (lf 8412724206189379584058)) (node (lf 117110136283269) (lf 129206375243971) (lf 3162407) (lf 131956831289446)) (node (lf 4228128799) (lf 119311441649815) (lf 14630838362) (lf 7010555464011580047382)) (node (lf 3020251149) (lf 15504023779) (lf 8486529180390187106332) (lf 8560289153779092930622))) (node (node (lf 1695889) (lf 401441) (lf 13577312605488242360368) (lf 7896161338824648720460)) (node (lf 963870385950048390) (lf 14027448519) (lf 3359067) (lf 7010483398720960593928)) (node (lf 2885984291) (lf 48933972287513) (lf 16107233392) (lf 7969786161343779700768)) (node (lf 16040583343) (lf 1892455) (lf 1144014372453400620) (lf 8191291228506517274698)))) (node (node (node (lf 1597587) (lf 12550824099) (lf 132506789388457) (lf 117659824472116)) (node (lf 7674638256168252833928) (lf 1035945575865442438) (lf 7986667575) (lf 125358553464916)) (node (lf 119307817394313) (lf 1080987069898670224) (lf 810731504870522904) (lf 7674737322161552801800)) (node (lf 97318121824393) (lf 999919527894007962) (lf 8412634115505134338072) (lf 7969849215037097885734))) (node (node (lf 1368199) (lf 1107986125593821334) (lf 876645) (lf 7822338321638029361206)) (node (lf 117108257235091) (lf 48933166948361) (lf 3227913) (lf 17047437402)) (node (lf 18143888236557) (lf 48933972254741) (lf 12214951990) (lf 720657308803399700)) (node (lf 129204227498147) (lf 1585320401054597152) (lf 131951596797976) (lf 936853181466968126))) (node (node (lf 95118293082253) (lf 104466155389082) (lf 131407411994799) (lf 128655343566906)) (node (lf 7822230218758660702340) (lf 8043708269824413548682) (lf 3473723) (lf 17047617648)) (node (lf 2214830105) (lf 9076770979996205891734) (lf 1080987064931844192) (lf 7969849206241004863510)) (node (lf 96768634470540) (lf 15772475619) (lf 1144039660147474460) (lf 1044943972181000260))) (node (node (lf 1695879) (lf 15235342531) (lf 132507191877809) (lf 8412724216084984234060)) (node (lf 2214797335) (lf 16040714443) (lf 3408225) (lf 7969714090555602108424)) (node (lf 12013887651) (lf 123709622509721) (lf 6641530511643681980440) (lf 7674701306558673305632)) (node (lf 132503030849705) (lf 131407277777063) (lf 8855355984270085161004) (lf 132503030849705)))) (node (node (node (lf 872488965) (lf 3557072917) (lf 1925227) (lf 1144037462734798900)) (node (lf 12013707411) (lf 57729259987013) (lf 16577781975) (lf 131955623329876)) (node (lf 972865490711134344) (lf 6107603027) (lf 139648178413592) (lf 7969930263337716285448)) (node (lf 96768366002312) (lf 140202699612375) (lf 8265105198911463276568) (lf 7969849217236121141290))) (node (node (lf 92919001325701) (lf 450601) (lf 925773) (lf 1144042960427237430)) (node (lf 99516339658901) (lf 57729796874249) (lf 3391773) (lf 131956428636256)) (node (lf 1279039888305586188) (lf 14497259730) (lf 139650460115002) (lf 7969930269934786052116)) (node (lf 6862972516324592599178) (lf 15101321425) (lf 98966515908636) (lf 7674737351848366751806))) (node (node (lf 112711552835717) (lf 140200551866551) (lf 9372026984762366017742) (lf 14227767368)) (node (lf 84022336846697872777953286) (lf 44535388921869) (lf 3547567) (lf 5534689829625983565832)) (node (lf 87046200935750735069642768) (lf 53332287348821) (lf 1080989263955099748) (lf 7674737329858134196246)) (node (lf 11879702699) (lf 15772442787) (lf 131951865233436) (lf 1044949469739221060))) (node (node (lf 2214731789) (lf 46734412161093) (lf 1085498367650955440) (lf 125358016593996)) (node (lf 5972893717) (lf 1712209) (lf 3457393) (lf 6494019600652427411464)) (node (lf 88858040197222780681601030) (lf 1008925627905638552) (lf 94568200896536) (lf 8781505950983259668512)) (node (lf 132503030800529) (lf 9076870068535266394310) (lf 125355869110316) (lf 132503030800529))))))
set_option maxRecDepth 524288 in
private def p13201 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7ac21384628cf70e7c43540fd81fa1b1421f843d0cf51b1607e86c508861a0a07ec435087210dc33e40f381fa1bb407986e081ff03f407d80ff0dbd224e207840d0d85199e15386ea8813102420786668303020c0c04891804e026c08480d2911f0c941c8488d87b6006a214c765092210a40e2446187ba0b3c215445f88be01e4230488b8372075237ac36306ce1a4219cc31f06711bce27184f7076d1bae37582b305721fa2375c7d3057e1f5a1acc3590a990d4e37886f505361bca0eec29b0dd503d6152888a805b03d41a9802c82e307740b8423b893a08ea3c0c781054e1e0a445c29f0e2122261e783e6910f122c2428356910b107420d8883879e0faa40ec411093e2072397c2d108551b8e03082ea8a4303ec37140fd820203f407c872e8a271484289423b806e00d412f8211047514a643182228a2f00dc01a8209046d145628a8247048a14a228ac5170486145240ec039006e0f3c2014239892608e440e45318916123c0bd4523838a084412a451987ae10ca196c32d04f61242083c10701d1144e28985190162145a290c5310a4202bc2914531815a02ac298482b81c6128c3f0c32b071e219c1ad476385a20ba2392c4a306a1154616582e68a7b0bac1e0833e8a6f01840eb44bb809e013425d44c3809201340ec4393809e012c1c940998676130c04c4527818e08a20e7c31f0675007e00f802c81df14dc3f0853d002203bc03882630a4e0124026882b0aa2048c0e781d90a5d073e024804b0e4a01340e787628a6f14f412e85369103103c2a1453984ba14e21cbc04f00960cac1cf83968ecf0c5c173472b8ece1de409b872a9057013c025882a8fc30124025878709a2051a3c3c049009605123b9c0490096051a3b2c17702f21242394c773026e1d92170c0c304510b7616e82e10e511e163c283ad07661e1a3c2c7e107621e1243fc08703a6019a43ec24f025921ee048807a90f30bec14b4359806a0d62425c32b10950d6601c835887fb0ff40c84877809a07a403d487587b212842484873814603ba438c2f9052d219e179886690df01840a4474d845a1d32436c31d06be0cea435c32b0721036e04e812c81ab036c00280d490d312fc27b486784e60a4a432c06103b5218e24683ea89df13bc1c548618416096242fc325068921760308129028d216e071885989460d6a42bc32306812156168839490a7128c071823490a306e412c484f87a210aa426c2d1071d0ed627b83b4909704a41c8484983d2099a065c0cb0689211e1ea83d3003521161e883ea90870c941c7451183ea14420b2c16500f52106058813c907f093441ec4b9097920ee0dc842c907306e41294837840a0932419c0cd045104ee0ad813a87170c7c1c5450f87ae10aa0c0c02500c9057e051812c808f011c0c0815e814b0294105812c8a1b0cac1cd838e8a0b0f7c419450384ee09d424844f986460cfa27ac209044513b61e883e489bf00d403d44db84d2084412c44cd81a6036c04f8222898f119c23284bb87ae10c225bc08d0085113e227807a8303060426340df863e037a1a9c4b702bd0926102824886270bbc18940df89b6037a018c09b01cd00be1178031097600ba11cc4cd013108c6041804480a708c4244823880770d4c1aa402d805a00ea023c04700a512fe28784be89b7137c26d44c589be1312273c4f909e9133627c84ec898713e4273448389f2130a0bfc50d0999037e28284828133140c2414031806205fa017c099005e037a283c0370a0d1ffe01c87fe85af013c16b40678092019a0c7c037031d0b6602782d8832300dc0c841c5809a07120dfc04d037d070602681c08ffb01343fe41c3809a070a149c0390525039e01a80e681db00d407640ef806a03ba032c04900c9018e024806281d700d407540e9806a03a2097c04b025d04b6025812c8267012c099429580720a5214bc039052d0a4601c8290901b09cc40647f7806e1fda41ac0250106010a268c035020e1342419c3dd003520c60b184b0905f0f44218429980720a62416c3a7075220ae1958394808b00cc022482982120d5a413c0e1014d0ef61de835682ff07740bf4825809a077c03d451183fa01ea16dc04f05b5140628785010905142e19083990711141e0f0818e89e3143c27844e38a1e138a26ac187046513260c58232828302140a044b78992141c25b44b98a2213520c0c50d097105c601881710301022e013808a89ff013c27ec2ed00f50506024814109fd037e0a880de808700cc02144cf8a16133a098c04b0261134604d80e6897712ec27e84d0826b012c09a417f82e205fa09ac0a3026913fe0148062896712cc27f4823809604d2410c0e3046d207e0918138903702fc40d481d89260a241a4481b8412089240cc20b0449205e1918375102b03041a045098982139628484e489df13bc28884bc89c313d427c84d889a7138428884ee863314242694311862201bc18c480184e62002409c04f05e609cc16d481181360342045c03301160444021480f8416088a1a9c49f06a600e41798292901b00e417982909017121424583549013022c01981170085201e0898384900b01ac0b5480381220802400c04f05e60b5a1acc359090e0d4a3ffc2ef05211ff60b981be8ff7123c243818b046d1fe6193832900351fde0b981e703210e1e1cc8321070d1fd618183070cf1) (ReplayFast.packedGroup 6 0xbac0e983ed033e22120b5c4f1076903ce12185e88103090c2f5407789561552005c081001603cc0b5807686a309142dc40778a4a05ac1d6400f801e01da186c2450b6903ce005808101e612ac2aa809084f310dc358416b8dc60bb41a84107895618c203bc07705b503ce03086e3020e0bb413c4081801603cc040830d07ca109c0d582c302d610d432c8123106e1364273838b0d3d109e21a86b487cb03cc04083e50bb606ac1618657024620dc26c84e707161a6a1f2c00b0d650c3618684ab084e10dc34c830d0956109c21b86b10bae0b0c0d5843707ca1952213c4ab0d3a1acc0d585db0586195c1f2c1230716138441b4081801603cc1868080875f1264202430d861a01e41a8c2db065f09ec1f5430d838a05e41f5427985b609ec1f24119894208ca07fc37706a103ce079800b01fe0464118c6d7023f10d436a41198232156c08c811f02d710d42ef411f8232047c21a80b1095a0b0c35f86b5046205ac24d86ab070e134c436416b82d612a2118c25f03d308f4320416b9106109a08fc119086a18b208cc6290232047c09ec48507d5047e25482f7084e0b6c1e78279092208442a9411984be154a07fc0f3001610a425681b503620b0c04085250d36176c35e80b10d66154c12f8523024213bc09c40f3801603fc17b82c7061601bc03b80f303a60baa079c1b50362204c027847f095612bc0b582eb00be006c21483eb0822105c2458485046218c4079826901ca0dec35086c107661adc368866d02321ab2079c21904aa0364051835b06f603ca08cc28907321faa072c32f01ca216207fc0ff00160b6c00781b1009e076c02d807a81ff074c23e82ea81e703cc08c83ae81e7046408f80ff01e616aa08fc11903d212e42bd410788f20baa06bc47907c9024625586d480170b2400581070122003403081db104a0c34175409180c2076c1648061020e15241c68127001a04f40ef8825038a0244046800710de035c258811f0ec915260a281db001a0244412411f893a126c439837b023d00360068075038904a618b86e2820f0184164804f025221744258145072202840838487091e09542a48037046e15a62998561847a14d22a4c89903b504f603082c9009e04f41f1800d0a22076a09ec061036204a442e884b028a0e440508107090e123c2a48255095621dc01b813c8ab710d434f400b80160e44245855b0ac20fac2aa45618722122c25583eb0a4b10dc292455b80160e442ad86d48abf0a44202435f86be02c40ad86f310d915760e280750035156e24584ab07d60eb22abc23d0c75154e11e863c8a270fac214c5550da904f611b826880170b24027813d095e12b4289815f0852002c2ab8553086a1b5a2a9c4bd0aa5155e31584350c5d144e16484ad009e15cc126c24d00b6144a2aac4370d95154e11e80530c7d152602d85488a27144c175454983fa076a2a3c4370d7103fe07f858d06c2167a09ec13d0a920b24214854705d5152617582c9009e144c0358547862e11f40ed4525886a1b2228ac36b0cc90d661ae835f06b1144e126809503b50f8e0e281df03b50c6618c811b806a00cc08d851307c504e60ad813889cb05742bb44c182b60edc4348138897b05cc0f381c4897302c40ad873304d61cd2241c0b102b61cea240c005025910a603681c5002a04b21d7c3af01e6167206cc09d01b10ece1b5835f0cc10ebe07f859c863304641bf41e986da03ca09ec38d02420b2416681ab009e0144171805f00b6002c0f483af049a04f41f5848d090a10a40f584a90c3e17343498841097a12e441b8652827b0ecc18c813d090210dc2e44481908212f421b84b9106e193a1d9c619086e186a1d7c555086a155c255855a86331a3421b868e827b172c09e8650849b06c403d42218aa610dc2aa41e9809e002c028838d024206ac110831903d20fac2468485085207ac25486150c9a081412684d9090604ec2e341e9824206ac1d783b3086e170c0f48646876719242e281e9840a20fc09d400b83d221f4005807a875f183c21b86108633013c09581b501b2006c2a384370a8a0fb40b583af086a1522110c38d04420fb41f5848d090a0f3c18c83b302be10a40f481eb01b612a40b5807f0962105c02287e106f6046407983e3016215ea1f1c73b0e7e0ec43a143b387da0fac1e78179090a013c095824f01b2006c0b583af084e12a425843af806a00cc20b81190a290c661e78179090a12341c6804f0a66006c09580a3085221dc0f584a902d6027403f862b086a18bc20b80450fc204641bd80f30b0508860288121035602041d78015001604ac051809d038a21dc0f3816b00fe088418c8435086e174c25585d68633174421e85d909561772110c0b11082130425e831909ca12e419d833d0902088412683e300a608f431943af81b2013c1d7812c827b02c4102883f02790ebe0d8807b02d6158421b855d0a4a02c40ad873107c61cda1d6c6d3087a1b1a19bc337086a10dc2af43378aba10f42b4407f86ba01fc1d683b30f0a0cdc39e407f80fe1f741d787828103188c21b862880ff0cdc3a083af0e7100b6040802c808f01fc02344f986ea13e2333c2ff0ccd03d615680f49133078c43d43fd83da0ff2118c02504611ff60f387fc912f105414948958722123c12c46e18252223a36fc21104651b16246840288c7123c11b442785ee)) (q (ReplayFast.packedGroup 6 0x2fc0b64127824e11fa2a2c1df037d0ec63be87c707621f3a296c0a301cd1496074823685270be414945118a22181a092c65b04ba190a05dc7050f5e0a843d84085868202ec09280a702860434042452389420b6c248451380da099a288c6d5035a196a285c43108a206fa283c0b9003513ee106820f00350b6e10982da893300dc03a849885ff01b4037846885b7085400d42a985b60aa417f86908103020431843418ff2006c05d834089df208c0a342e780c20b9a273c0e300a5137605f82288467123c119426b84d609b43b744db84ba162226cc5a50732168a269c4d304d609bc3bd44d38f5609b43b844c9899208fc120857c8993161412385e2897f17ac11f86428143027c0508490897301bc0b644a982c201ea1b7c30106dd126601a826700a511fe199839086df09fc1b587da86c70a0c335436188fe0d841b783630cc1120624f840088ff1a2c2ce83690cbd0d862c883610b4111ee3ae86e7054e1d6a213c0e706ad1046243833e87cb060c0d0426980da09a21a8c3510c610ed620586ce850b0a141da43d5848a184a1dac2830cb90ece12285aa875b0f64446407780ee006a1c6c3370d950e2e318823d0c850d662518820866f111421b8602865f12ac31641e983d218b2196c35506ae0be41d342ff86e2197a176c41307cd0b6e154836d06de198a163c60b048a1642154c5ab0b220dac2ce42598092013c03480730ecd094e12c83b304a509ee12c83b30b3a1bd434542598d22198c1b086a284a71a2c1b2865e82d7142c1cc816a81af0cfc06b834483ef0b140fb422184420d12128c06902da1e1a10cc3990d55085e10b8219003502160a18147010a05b204bc09705d1032e0658439087610d42fb40d181a210ec21a860483ef0c043f741c189421322094c2f1062d046e2018401020f0bec14840e584420cfa068c6d30882180a065c0cb0d06111c30040cb887e11042fa40638052018a048c0e706b5000625580010da901ae0fb819e80170a04163400180d6000416c832f02790006255863109560004005806b01221b8a03bc4a107b61242000c43700010036014808700c50006035800100ee00340688345020e032c2ab407780d601dc365409181220392083c21104a6027412c40d781820e0a068c48f0652094203fc2bb056a0aa43e9407781ae0cbc17582db00f201bc0e08063000a01fa035c06b0956046a035c10700021b841648077009e03440358129035e090c29540d18dc20bb41928345095e02a419f835d059a0e4409080d1009e09ec09c815b098a13ec11e83b7087617b417f852d04220bac014801b07aa124424e86068633105c1f642ed8956178213dc4ab0d8109c625586ca849b127c248406b849a01aa0e0c2710381035e17682db04f6035a171c1fb03b500062558000858f0c043ee427187aa0faa000c6d50002002e21d86068003046c000800b04af01840ec41b1831606c2129c21104a304bc12c407f825e01fc12b4231800e141a110c48b07d507fe0ff81f700f5075e0ad81570b0106c625086de835f07ec0ea413d887210dc33f40898112019209dc8590e4a038c1c2412b835206040ed411b88721a2206cc3cf08220f9a068c33302560e42028c05103b50006000800b0197075423d83ec80ff04bc26d4001895e002c000825704b20844255826903ea0752000c00b00020484097821904a612ac12d807f0a8e1af203fc00b0c6207540f881fb03b2014403f82430b7501fe0ad813b019609c2000c00b009e0b2403f84af00d615642a580e5009e0b2444a806b00020364257880500ea12ac1ac813d0236094c1bd838504d22074415407f80160b2403f869b01a210dc2a240d1809e01aa065c4bf09b901fe0058895095612bc1c680cb000200d401c8075100a03640ec82e3044201fc09e825304d221641ac80d0827b225400080d9007200d41c6848906b60344072c2e308fa075a068c805006a00cc18c40cb809e002c164806b8a220752007c15b02ae169a006c00d00d6003c07281b500c2032c02787f9068a030429e8383001a01ac00780e5036a018437182ed05b6013c3fc853d01220c5c049814504a20cb424d84b08197013c0d74091809e003c0d886e305da0c3c03d406b80d612bc256823080d700340da806b001e039406581b5009e1fe419f8383036a013c3fc80910689032e027800f01ca1fe41a2833f10260dd4068809b027a0d6a048c0b7019501ae0488337012206d4027800d001e03943fc806b0a49024604883ac835f1fe419f40e58012017c04bc2db05da0baa035c00d036201ac25581af067e03940078097043209541348383016e209a04bc1b50362013c00d8383058e0d14089811500f6144402d830f012d03961ba80e501a106be004805f05b60c2c17540d181a20d12072c81304320394134825480d706d4006800f009e01ac3fc81ae866f12b42aa41af801a0d1404e812e81970cbc00d406b800a04ba006c04f064a0b34164839100d600340948061024e032c0d7855c82530c941c8838b064a0e44035804f090204a4166855d02f2144a094c06b0592013c19b84ad09560ed40e2806d02510ed6030800d035f06bc0ed807b012a1b8a19bc325072201ac166848109560cdc1c5c09d06890cde027855d02f20fac0e9c525075901ae164804f049a15cc0358037006612ac2568337062e) (q (ReplayFast.packedGroup 6 0xccc198801a869b18ec1a4c23f0bcd0cd6320825d0cb10bde3208155847e17a20a9c56b05ee20ea0a8c5b7048a18b20a7c7f7033d05361ef81b70859052e0a58151029a05543b0414b829e052c0a98748829f053c3a2431787ba0f7c2a740af815e202a04ac095062d0c8633183670b210c7e2d0866106e21a8a16cc489091a1002162c2910cfe111c2ff4291888a110c2fc4287836e0f7c2ae42398a06101210bc36506420e6411c41e7883613b20acc15906da1422057c293110d02b6091831f042e079a03ec07104cd007e03e801e81570a1c05780ad0156184a143c59d0af602c42c14279876618720fbc25d03cd06562df82450af505de2f382430c45057e195839f0cf6126c0af835482eb165c21e8598820f1f841a6815f10d503662d882450c4501162468489091e1d9425e824b0801002e1ba880d05220be4421848d020e180c0bb843309120a540ba811b0426001c03787ff06ba080c143804501b2065400586690cc20b1431a400b86ea20343ff8107052a0a4403782f90c0605dc109848d091205d408d8843000e10cc022828706ba03640ca8203066a03c413c800b03ee19cc31c82c5892e0d220fbc30103ee0b641cc82810d49002e2ec86850d8e0e64005427986ea20343ff82e4832b1234219884304f21aca06cc2e501b210e2022c3790d5e1af433183870d720b9406c84130cf21afc2f28045058a1fd43cd8791032a1c721c3c37908860b9433c434986420e641a484eb09e214041c38421084a1e92301c03906ea0a44039854f091e0d122a7c0b7018a006a27ec2a50a9d0b3616684fc88ef025423b43ff893e0ffa118c08d04610bce08482f2889b0dd422642c3893e0b0a2acc2750689118e2438462826f04dc2ac82ab05460a743884137826e180c15b82af0e2d180e3e982bd0e1d04de09b87d4890b121424685228c030bf423245f5901a0b9209bc1370fcd0cf6058833c88971b4436b844b0da911de17884768be3114c28742d185a2107c19980d300521d8a233c431085607ac23345ef86ae026c21341bd837a05ea0abc12302ae097440f883d03cd178e09181e68bbb0e7c41545db873e0cac42645d98b6a1aa41ba869a8ba70d3407645038a060a422e6c007002a034a2a9c06d02cd00b60a6802c80ef08242a980768b8f211c1f5408980520222032c02900c9148e2818294844f218c11341e3893e062c41084e701c6151c247848d06aa0d5c28982f9051a01ec29181e3007e067a204c409076b224c36483e111260ed2228c019037e070c0f58460837306e40ec444f88a2113a2d6c2090186089a1ffc3d9051a0ffa09bc55905661c62081c103026d15be1ba88568ad706e421845678ff20d12204c665081219aa23bc477062d15963b281c48463065c11880448ac312b41a843bd877a0d6a02bc057029115662ac8713054e1f6a2acc29b05421c7a290c5ef04ba17c226dc4db0b0d04de09b86f701f21d2a09bc1050a41011e09b80468a9f0a9c14d87148a870ac43f3451982b6207a126c3230499103605f8772872701cc1c94407809e013428c42ad891212341ff41cd8a9e15c4156840711120732156c8810ac5074620382ad0dd507362b38571081a150a0e4c1d1039a1b640e486dc839b072c0e686fa8a9f12ac2ba454d89121b122a4c04f009a10c2295c04d009621820e8c6db0df2074437f4515831607ec20a81a089fb005c1988395825a0e52279c04d009e20ba270c1b9111613660ec8087810e019226bc405101a10aa259c6970a2a1ae2057c5c7015e16fa240c4d90b59107620e8480894f0f5c216446f83f2076a0d8c25f0361107e06d839485b3107c16282d90fb1113619184a301c60d5a041c379068d0096012808288930f5c2a44297889a143a119c4870465092e0f581c4845b0bbc14b410381ee040408186ec840f1d940df414f829e1d1a0f3c2070495063e117822c82e705cc0f3818e8147028c07442f3804e204214cc2f304e60a62176c3cf05d90f4641a819e8723026c075438989f6006c05a822485870f64146840284b7123c244835484930f44176423b8fee068210bc4e1071107c622186848127012c04984fc835715cc299854d0ac208f412185350a5606ac2b584ab086a15ba0d5c037006a08dc2478559035612ac2b741ab8a8208ec29d85cd006e00d402980390356101c20682170ac906ae2a0830704b607c426b84f30ba6092409081ab085a10c425382c3070e0e442a741f188d600e401b8033096607c422483af034a0fac20c41f1806e00cc0f8846e8ac314cc2b9849d0ac1174e102824a83e307c40cf422d845a1e522e8c2a10fbd173601b80350b97123424282368b8b018417445c383f606a22ddc1570a11169e10782248b4b0b241c74509863e02b419d8509103d10e621c86d3087e1a1221cc43508721a1a2d1c06d00de11922cfc06105c51626024804f05d11606025804f07290e4e025804f105a0e4a2bec0e1046d0f9e20b83e68107020c033457790120522135c26b0f5209bc3bc447f82c211fa123c319048d15760c1817a8ab704540d342178942100a042c217010915561928329104502163fc80850035151e1088358897f07640ed81f50389091e04084bf0bd6206c12385b8817305240a280b90a8d154e10488748a970c9c1a24549889a10b22a3c04b003511fe411814482db) (ReplayFast.packedGroup 6 0xa9c0ee84da817b142c215409f84821702007c1690452088c407809f091e1224246820d04ca02f42668027108a003c0f5847f070a0aa406e8391101a040c26d87b90e1a0a843e040dd899a009c1e8824d057a1514224400f817a211411484cd004e203c132816903fe0e441be827b0206136c3dc87790eae003c18082d10622037427d87c486030e9424087c883ff02f411484cd004e203c1118489091e027c422826502d207fc16880e7074e136c188847f070a0aa418087c4874f0e1408141ff81ce0e1419640bd844608a4407820d017a11742468489091e12c40f582d3059e0e9c0ff8265070611b21d3c223091e1234244880f03d62004114809f01ce0e9c191446d82d200e4135426d88da03dc136446d8eda1dfc236877689fb16c4221859a88bb0b5422e432186421a5a278c48d09a20b221c9c2cd0726006a056c69f0c82177c35a80ad0cb113461678430888f19e422186b887c70f8c220843f087a17ca1f1c3e30bfa111c33e43e3888611142fb41598bbe1a7c35a86590b6e056435f43d98882111436443578d821adc1cc86ac8087010c01382288583005c24f83e283bb0dc40ee42bd83520fec0cf4185851a061215dc03106b509361c284cd00120a4c0188354830b0f640c2824c8573201c2688356856b13442d380e685631f1415987b8845f0ac411782c1056a0aec38842a7854e13c415082b30f7d0a9e3db8707054e1eca15bc2b3054e1eb2158c22f05620adc157872085631c5415e87de845f08bc15c82b105661c8a15cc71f05721fc2182c66b0cba0c1433144fb8b1e162c182858c89e31c2414d870a86030c042d483030b29106e4068879109d103e2db840f0b610da6081858683bb0d4c20d80f703ba1ba201cc36900710c0618083070b31065e0ce81970a9911ee02782cf05e10dbe3fa86870d3e0dbc35f442f885a10bc0278074857f03d423f408b811608a2117c7e30fb60afc389422b88f608bc115875688f71d343cb427d90f209f2177c4cd04510256177809481370824250809a87671c0414d870281eb03d41d9437181f20dc423d441b883611ea1b8c2b305421d7a1b4c36906e20d942d043698b560da43514491891a09f21ecc48d07b212420d6c1ad0bf50c862ea86550c7602b4358422786021a1a110c0c10105077e432825703be15920b0c22107d602dc062832081b7089c06180b509e1029605280da80af058402b41f7824607da100c06900e20802074c1fb01d1139644283ec87c70a341e8c385084d07661f181d8879f0c1c33b415d83f605720f0c1e10321075e0eb84e482bb07540ed87f707a1003e007815c830b123c0c240af879e02ba278c4c3084505762bc815d0b91139627285bc88df06240f9819e80b7016c23740dd85060a0431b859301ba19ba24dc49f091a126c16444eb8452088c10684eb099a017c25fc1db097e0762275c25710ca12fe0f981c4897307cc0d044b780121332254c2830502164a248c3db09210cce038833289370a342024499851a12620c2c20d017a0d120bdc18502f5024630080908067051c25c803286570e6c09342f18592088a0bdc1b502f50b8e1788464844b017417141a38302068a06dc0db0449049e195812701211266247820f084d08ee111822901920b220e8c1fb047606ba07ac1d101ea1c3c1588716892302f41124401875a1002020c1f9008206a222cc45905ad028605080d287a70bd40a441298b4604a2057c3d3015d0c2e187830b00f50c8e191835a88bb0c9420f425583fa1242086c10d046d03a60da81d4813708dc10480e90136089205ec0cf017904ce19f8327084a0d1a098c3db09160f6409840a38422028c12a409d813a04ca05ec0bd003501de250818b08b616b403b445b842a15f20b1c45d08b601ea09ac1fd067d04760b18143026a047224bc45508ae01ea23fc1ab0cd9041e1cf8106889f07e403d443980de059a1d1c3a300f510ce06083448473069425b81a08097122c2478238806700cc025433180660cc2098c03302610c5e0198316884b00cc2a741ff806607fa211c0330b8d0eb601983ac83c700cc0f14077806601da210c033089d0e2601984fe868300cc2b343218066211a18fc03307110bd601984a8810b00cc04240b9806602e216dc03306810b2601984fa850b00cc16d4263806621ea0b2c03302c901ee019807a803700cc00d41fd80661fe2051c0a3046907d6108825f10a5041e24d810702bd024e019806110de1b8c2e28093028d06ae25581aa80b3016423f41ab8cca10f4335418f8cbe0a14332413b892201d6019850480730c8418f4037806603242834001806601840ec886503ea07f40a3804b06160b9c16582f5059200dc25f8819000100de00a81b5104500d61508788806704ec01c80750a6a150440782630a7609740c78033054200dc01a84210ea104ee01c8517093a203c24c40398ad215cc29984ad048a146c01b803500a6118c01c81ab089a129409d418f807200dc01a818e884308bc3c9418f831e1d4a019c037006a00cc37e822f0dc9106e07b86f087670ecc39085d10fd10f7e22587d083d710ac21881eb040d0ece33384fd0e350e1e3e887c308461e821bac4ab01010d9e08b81428097012c03d435d853e150a1a1c7e30fda0a6c3f843338a56099a098c54f0685029e09880a684db09b4137874e8663)))) (q (q (ReplayFast.packedGroup 6 0xab2023c4b100da003400c8067008200c40e18125082e11fc20a826510661b2c04786a1050611e417282730f660a9c02383f103361e4a047c7bd0f460226141808880db006400684b100ce010401881c3024a105c23f826510661b2c04785110f39011e21b86cc8063002400b801908c200c421782d5008d019e20a80a4808f06fc0368067008d022634d81ad0c95021e2478490808f208c277816d0289007600e80210d9101060068047013a0104043808902520b92020c00d008203b611d809f881a0942020c00d008e027400c82771066027c0768019049606bc0928019049609d400482fb04ca091c23f803d0f6a1e74020828d05fe11a4189806703ca1edc39387a705be072c2fc40ed852e02f4052c4dd02b9027e0068047106609d404e8265014a117c092828d0083010404f40a5908a003426e80a5008e00641fe80090471029602383f50831027602782730475022623982e4810f16242e2807f84760f74032c45109a1011e00684dd001a20cc09284b104ca0e14154824708fe1ee43e0829b053e11c423987c680830e3c17e83a880630f7405e402f887600c403f802f0fbe0a8c3eb403180620d0a006c80f001900c61ae87db054a1f52017c2af053a1fa2006c529001a10a200fc4370da900460ce823105b1003600682e1005e0044111801f09860bc4257820d091a08a423d846100621064233803b05fa0c2408a8111078d00c6006802f003e0b8426182f108c2016c24b4023887a1b5a00fc011095e007a010c43d08861a1a00fc02f001a149c132847f024a008c01e801f08321024225845f0fc9007e111820d04520b84078821b07de02243c581c7032607cc04381c50e4e1e74010816f02fa132c0bf84cf096a05c400f879304621c1a011c00d005e08a423f812500220eac111820d04ca0b8426182f100620274011808908fe049413281f90082143c13982d3032e0c54153404183f2125a011c1c701e21064204804100761e343b487bb00ca044408480230e5a1df40a580468113076c0c08089057a0a9a046c4d903a900460178229001a149c111820d0912123c13282e1011a004425881fb035e049405284bd013e067c08a81090659029617084c305e2016c21084608143106420483de813f0dec12983a506ae1f2201ec08f007a1a5a046c02f096207ec0d7812b03b610540c0814e805f00bc257808c806300c4178403b835207840d24031802e0b54198839480230e4c1668011063d00be01d8223041a1234244848f001a08a4017808d07ce00c41c6403d84fe0a0c33f4031824a11fc06180b504ca02f4018803d10021b2c04787b30f720aac12988290e0d023e14082830ce10236111848d0912123c0068229018614a4068803107c500f61ca804f05aa0bc201dc223091a1224247800d0452030c01d83e7007a088c246803b07ce0b1201dc5290075022e3fa83048077003401782290186088c2478489091a0494132847f007600f6018842880770dec1148113022a088c10680c306220a9c1a5803b051a0af4100831e80770c4420c83b50762111a018c47b03d500be293800c805b0904320401d887e10f433f400f891615240fe400d801a010c01e82ef06020034021803d05de203c0068043106a02340ed8223001e12bc114800d008601b4247808f04d220d4244820700d200f4164820d014a003c1b980ed011a022c0c9801d108a0bb42d18191024a112c3d1877f0eb21dac3cc80f7005d0076036820708fe16e4037853d015209a4036801d04e6107c2638125074e09b416e85de803b09a4092809f074d0036407801d00d2059c077800d0206147200ec265001e03ec006801d044608a4294848f0912083c26684b7005211fc0738125005a00c41b0825b084e0be4149846f089e0af2018c24d0f721c3415085b10f8212a401d87fe805b040c21c855304c6076a00ec229001a03ec13284b7003a088c18c848f09120bb4422803104f6117c2f7812508960d843e6401d801e02841e2800f095e099400680fb0062040c26d80a1096e003c1d583e3099a001400e80290446123c08081930ef21d5c386802d025a1caa080c36100770efc01d82e8814311fc07d84b7001a08bc09b80a108720ad444b81410aa6200c0e440a1801a11fc09b822f01f6173400784af0062106408183f307ea0fe405080290392151421683d0801b03ec007800d078608a4294820b001e1334014826507820bac0828125020205d421f84430b5d041623f838104ca0d3c06ec125054d003600783c3045214a423f81050062003c1e080dd05d60b9400682bd10cd041600784af07c503ee111848f067e003c1e1822906e60e44132812506f903e607d875701f21c3207dc0fb020a1b920e4c47f04ca06a40cf84190ffa0fec15384db0a420dc40e4400f801e01a42958333008603bc0b4851f020214e429f429589121262007c295001e0f44120864286030c04111443b811e010a1e8c57f087616d216ec3d105ba11221e8c6450c72055c33a409f813e0f4414d84498e521c9a1e8c77501ee1d4a1d3c75501ee1dda1bec1010b710c06247833e85a3126c0cd83fe856301b40c8400f801e0a560ff820b096109ee14a829304b50936158870c8203093408080f70dc909363a480f90ddd082e0ae84150b8507fe0218835011a076a0eec20b0592114427840dd84ca) (ReplayFast.packedGroup 6 0x61c2734033893a097c051402f830606f2016c0e306ee02ba013c8310291003627a800c804b0f5c26b4013859601ea006c80f001a1374009400d895600b4001800d004a074c1eb8453004e1072016c8830049009e2298173094d009600182f70a52074c0018025087a0d32006c4ab001a009c29481d307ae114c397801c801b12b4016800d0a5210f4044402d8006149c26440278956009c29481d2804f12ac01280270c7610f4320402780060d2421e8154804b000c0f3401380061322008c4ab0061003635a803704321afa001c80f09ea000c006822900da12ac17681d3004a088c247800d05da004c00184ab018e030c24f84530976126c2f882f108f60a341ff82d10622066423f82b9002100960018013004e12b4016815f070a000c1cf8397001a127c0c28025064500b6001839f072e003424f823b051a049a013c00d0026088c247802700da00b412882c1047500b60368027001a000c25582ed02b210f40204027801a000c25582ed045202a40668071087a00ea009c00d0026009c00182090942062c08c833304ce01dc03c81ef0095009e00684ab00260bb4170801d03a611ec2f84013801a004c0178002802713d42558013004e10d40164013801a092400984ab087a00b2017c18b0135009e02685b4802300441378034802302ec15b83b2801b203c0178047001a0044019802709ba13aa013c4f5001a12ac11480bf004d00ce0068011095a012404f84dd00b60184432803304ad011e419800d805e12ac006403b80ea16c2006c011008e13d41118229040602a426184ad0076003406d82e105e20b34039843d0d9e1a7c32086b5011a0f2c24a80de80e719542ea86b10d7201cc41e8518801b00ec111820d045213d4294800c81131ac4352808907321ae2023c047006102362ef8659066a19042f186b48113023419040738caa18ec0fb86b0808f011c0088229018602d425682590845011e27a8026808316c40398040804f00b42208046802300bc01382290192088c25584dd002101fe18183ce804f203c013406988861a2201ec03d031d009e013802f89ea000a013c027020e12ac017852901f900ee11482230a4e033c008c529002100be0178223091a08a427a806909861fdc0d984ab0112211420c802f0446083411484f5004e01fc01d81f903fe224408a83a304b502264228527011100be25580cb108a0f8a013c4ab095a009c11480c70a5200ba046c65504ba18ea017c1ab04a60dec188802e804f13d40138529008a004a044c0cf0021009e1148223041e02240698027108a082407584ad02d20dfc08184fc811308a41118845019e12ac008c209041a1064008407f8346076a023c0470bd901d62ea863b0d62055c32a40738d2e0db435c402d805a16da038c5df0cb216dc32081570d6900de19a80ac806707cc0db8033006e0b3c2e2403380660522006c2ef004e0032036c4ad000500a62708029037101a60468431085a002422c4067884210b2032c07500ca006a027c49d04c21352024c4ad013e01fa023c2410afd011609e81f0806b0d4c3c082b30069010e1ed817a808316c434b86b10caa16ec2ea403187b2181421e85fe805f0dbc01e87da804b14b42e9888e802718ec12085b0801f003c1a2400d883200ea001c031095e203c001800d08be0994092852901410036111800d09ba0034001848d0a9208ec004820d0022211420c4011807608e415880428007203c111800d09ba00940068003047612ec039807108ca0102001c2290012004c107800301d60094106848d00620034066802f05160fa423f8361070208e402283fd031205940238011020500be1768025055a15340f6802f05c6168c02182be805f0094156854d03da00340668013041e000c018845502ca00ba023c26504d500be27680eb08fe0d841c08045005e040a022c26509b6103c3e54025801a1374024820f04ca000c00680eb004a0fec4198361070208ac32140258452083c00180eb091a1224132800d019a0e0401284050336049407c85b8804b000c00680cd07020d8410780eb04ca0fdc11580250b4604942c2804301f100961fb800d0026104c001803108aa115c0b28265041e03ac066838106c208ac0048013004a07740ff8368804b09941c0836108fe049401e87b88007203c111849f00620034247804f008e0034018849f091e013c022820d004a08ec0018069008606941fe8407008100960068031093e123c0278045041e0ffc1468295058607b4048806709da0092033c0090026077416783c105cd00960048295051a123c24f83c1057e0eec0ff82bb0049013e2c0850d073608ec13980ff024d0116018800d008e003402280498aea08ea022c0450062104c247849f00260024146829505a20124114404d848218f2024c47f00920ee415d404984ca0372022c48f093e00c400683f5008a0cac1cd80fe808b0114023c0bf06ee0472022c20f091e127c213804507760d6a022c20f01cd000e106848f0476000c02480ef077a02e2018c80f006101060e6804f009a09942b68125070d00c600680ed008e12c4020800d0062019c11181af008a0742033c00d09620104023803100cd0096012857680cf00640e1826510660fb423f81250d96019c1ff86a105061b4420587ba80cf094c1bd87b901121e7a018c3dd006210ac11181d104e6)) (q (ReplayFast.packedGroup 6 0x1b24000801f000e003c33286b90d4a0c1c1b2802500120dec00884a10316002a008c0010d4a1ae433283650812004414486c28013000435c801f00c20304004805b10de152c0a382850242013c0b582f500961ac2007c0010cca1ae435286c9060e003c1bd80150026006a00ac3650832102400a87f1051208b43f6400f80021b2c00780138082074a007c0010d96007c0038013093a016c02e800f002e01b200ac0150d29006e35d85d70d4e189434c830706bd00562e7835f0c41004e21a86c6800f1584016801305da00a4188838300720b1c00d8151000e10d4144801908361f9a009c01f005a004c03084b1093a00cc00a8845097d004e01683830072039406a816904f202ac00981d70e7500b600080d8805700b41f54021895a1b2a00fc01f00560cbc00f8021005612ac0c980f2805700ac010c0210956007c0688001108a1b22010c0210bd5004e1548385002500860108319003e1b5a009c01302d2065406a84828057064c0404023886a1a6a010c0010d95007e00f846b108a034200fc46b0061000627a800106ea007c21e862c803f000421e80f28037185c12285a0800f16cc12286268003001c255800100060d4200cc30d0c51004e1ea859c800f000c000843d02a1000600084c3088a14ba000c001095e00042568022800b0c441bd80048003001c255866d0d82001c000808f05060dac0fd800300d218c42cf85e102b60cf405884e9098a014409f401180c2009400887ec8003000400384ab0d41001e0038001087a0d8c34f400b88b6002a008c80d05d1002e0d081a5007e0eb4200840308ee17d2003c43d0042000400183e10c5a1afc34f866b06d6001c20c8409086e1b4c018800b0dae07d401a85db0cb2016435a85df0672048c05884e9098a04e2005c6bf0cd61a7c1b5837b0fc5001e01083e10062074c01b80410dad001601e825300521f6a000c001095e00042568001002200141bc83e10442106404180c5026a0064208802e800b0de4098804901060314009800b067d000601d84ab000e0004002802b0036007a01dc00700020014015801b07c2074a017c0c5000610941428183034a0bcc11b401b89f20c5c00d832700e100ae01084ab00d100a604586bf044e19aa00dc0c5084a0a1414340058002001c0c5804d000a07ec20a855b0051001600083e1000a074a009c4a10422010c12a4005809a01ea000c00109560012000c001000a001c1f080210a96074c02d800f801e127414282870036015c0fe80e1109a129411a400f8422097c41c4005800e12c4002854b001e217c1a280970652017c00d808901d2006a007c005001e001a002c03b000e12c428a856f0002217c0018005088619cc33c860d0cba19143408675040a011a007c345091e016c143800e800f001c255801187c200c2003c337000e0314148801109f20c5c009802b084a07f4038402b842200ba009c007016e031414884b10002019404480b7018a01940c1833f0216014c289806305d611e423e855a800f0cdc2588291000e08440098345091600bc0fe4013868a122c009830f00aa0baa009c067084206ec009842a800f12c41488007011a0d12003c03f068a001c24580bd059600ac02a806b0ffa10b423a8471035101ae231806b09bd004600884b0809b0114226828d08490046250818b08b610540d281a1007e11d4200400b864e01d2000c01100160f8440b8001018201cc0494009818201842a58817000212c40fd82250a6e0f9404282db009a01bc00481c506161542005c0110182205c1f08077093a12ac0d583110016106403c821104be148c11a8347021e03d203cc3e1002201dc255800b083201f418881ab01820d1c24e80c1102e10cc24783290a46208c1b380f48017205c0c580790016067a03bc0110182205c03e83a506ae12c40fd822503aa01dc03983e5035207f440a81170286021c0fd824f09a5021e13384d280ef07ec0ea8225018201dc04381b50681021e0608347097a067c424808680230f84008808f888a181a03ac48f0916121c0c581c100ea099a046c1fd0113060c29888490465021e087805280fb030442f40458426011203dc041096100a601484a10262046c0c6813280df061c0f981a680b3018403d806f00b202cc004407b8dc60e242e24073830e12e202bc01b03fa015a02ec213050d016e01f807280af085407080b7014d01260c584a306ee038c27385470ff60d541ce807d03c500de25880278316038c27387fb04c2016c01b828f00f50096012859f09610096255849d0b12018420c818b0362010412b886500b612fc0b18179080a0254175400180c203040128001004d00960608061028e015c24e84ab0832062c01281b10aaa077a005c18b00ae128401280c108b606c40b183470016001c02e81d88017030425083ad075e15640058049021a21fc0a44079831603041a3810f08c610ca02bc0c100ad01de238814d0681009625d8497004901d603c81ef0abd01ce02f80c5005501c623082cf04f901b60fe801b027611841678879010d005600a821303061492026c115022e21ba025c32507421692024c0d70a6207f2023c3cb042d01160c1835880831274229818b004900ee1f0804480530c9c19f40098ee60f4a002c4e100520014004885f007612340978850807715ac0a982d6806f216c1d1803584c2) (q (ReplayFast.packedGroup 4 0x1e00684ab000d002e0058622800b090c002400180020e2a005c0010aad002611e80010c79001611f8001000a1822003c00103d10016006864280030004255857500090006002800109e615b421a8570800300140008562800b13d400384ab000a0202003c007000a1392003c005000205da002c005063200041388005800a001c004802b0ac2001a004c00b000f007c00280070012011442280e307d60fb42e58199030e07540e281f5096100260038151108a10d400c4007803a001400f800101b2001c25881f5006a009c2ee8058800f000400280d909f21a5c31186c90baa02c435c85d502b619942598307076e130427b812109c60cec0e7831b0d6221540e94005800e0c640024007800209c4002c007000a12b436b4005800e0014256811e800b21140024007800e1aac0038005108a10d43544007801e001c1bd8253000a0bb434f862d0d9e19ac18e84930512211436983cd07d61214004878e801f001c00282ed108a003c21a86cc801f0dec12983eb0792121400784350cd1003e2498289004610d43c7831d0c52002610f821d0131001e0028161000d00160008021001e0024002400f8002002418886650d921ae403f86cb00261a94332841908121b0c14487e9053221c442187f307321ac2004c0090017000401040098002) (ReplayFast.packedGroup 1 0x2001c21e800b086a21140044001800a17ac001800080131b5400680090c51002e365800d0015)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13201 : (runProg 6 (evenMask 217) (s13201,get4 s13201 0) p13201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h54 h60 h63 h64 h79 h82 h94 h96 h98 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s13201 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z1232 u96 96),Z2661,Z5307⟩,⟨(R u7 Z339 7),Z1724,(R u57 Z2947 57),(R (R Z5745 u60 60) u124 124)⟩,⟨(R u28 Z563 28),Z2041,Z3835,(R Z6831 u98 98)⟩,⟨Z940,(R (R Z2292 u100 100) u124 124),Z4792,(R Z7461 u98 98)⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1313 u30 30) u58 58),Z2731,Z5403⟩,⟨(R u65 Z422 65),Z1822,(R u121 Z3059 121),(R (R (R Z5788 u60 60) u63 63) u124 124)⟩,⟨Z599,(R u57 Z2095 57),Z4058,Z6876⟩,⟨(R (R Z1018 u82 82) u92 92),Z2441,(R (R Z4874 u60 60) u124 124),Z7658⟩⟩,⟨⟨Z184,(R u32 (R u28 Z1400 28) 32),(R u62 (R u54 Z2787 54) 62),(R (R Z5506 u60 60) u124 124)⟩,⟨Z479,Z1838,Z3454,(R (R (R Z5852 u60 60) u63 63) u124 124)⟩,⟨Z689,(R (R Z2185 u110 110) u122 122),(R (R (R Z4506 u60 60) u100 100) u124 124),Z7164⟩,⟨Z1072,(R u128 Z2497 128),(R (R Z4964 u60 60) u124 124),Z7778⟩⟩,⟨⟨Z293,Z1597,Z2873,(R (R (R Z5678 u60 60) u100 100) u124 124)⟩,⟨Z522,Z1937,Z3707,Z6744⟩,⟨Z795,Z2244,(R (R Z4686 u60 60) u124 124),Z7298⟩,⟨(R u71 Z1161 71),Z2560,(R (R (R Z5056 u60 60) u63 63) u124 124),(R Z7812 u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1265 121),Z2667,(R (R Z5325 u60 60) u124 124)⟩,⟨(R u71 Z364 71),Z1773,(R u121 Z2957 121),(R (R (R Z5752 u60 60) u63 63) u124 124)⟩,⟨Z574,Z2058,Z3861,Z6849⟩,⟨Z950,(R (R Z2318 u46 46) u61 61),(R Z4825 u63 63),Z7469⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z2764,(R (R Z5413 u60 60) u124 124)⟩,⟨Z440,Z1826,(R Z3263 u125 125),(R (R Z5812 u60 60) u124 124)⟩,⟨Z635,(R u121 Z2119 121),Z4126,Z7003⟩,⟨(R (R Z1022 u82 82) u92 92),(R Z2452 u79 79),Z4886,Z7701⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z1469 u30 30) u61 61),Z2825,Z5547⟩,⟨Z483,Z1899,Z3471,(R (R Z5860 u60 60) u124 124)⟩,⟨(R (R Z704 u94 94) u110 110),Z2210,Z4578,Z7193⟩,⟨Z1077,Z2507,Z5036,Z7791⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z1604 u79 79) u96 96),Z2877,(R (R (R Z5703 u60 60) u100 100) u124 124)⟩,⟨(R Z541 u79 79),(R (R (R Z1975 u98 98) u110 110) u118 118),Z3715,Z6757⟩,⟨(R (R Z807 u79 79) u96 96),Z2251,Z4710,Z7368⟩,⟨(R u71 Z1169 71),(R (R (R Z2610 u82 82) u98 98) u122 122),(R (R Z5190 u60 60) u124 124),Z7825⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z1274 121),Z2693,Z5378⟩,⟨(R u71 Z368 71),(R Z1813 u100 100),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5772 u60 60) u124 124)⟩,⟨Z583,(R Z2077 u100 100),Z3881,(R Z6858 u98 98)⟩,⟨Z969,(R (R Z2344 u110 110) u125 125),(R (R (R Z4847 u60 60) u100 100) u124 124),(R Z7552 u82 82)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1388 u92 92),(R (R Z2770 u118 118) u125 125),(R (R (R Z5417 u60 60) u63 63) u124 124)⟩,⟨Z459,Z1830,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R (R Z5826 u60 60) u124 124)⟩,⟨(R Z649 u79 79),(R u121 Z2126 121),Z4274,(R Z7068 u82 82)⟩,⟨Z1051,Z2463,(R (R Z4892 u60 60) u124 124),Z7713⟩⟩,⟨⟨Z247,Z1490,Z2855,Z5568⟩,⟨Z487,Z1905,Z3503,(R (R (R Z5868 u60 60) u63 63) u124 124)⟩,⟨(R u7 Z716 7),Z2236,(R (R Z4644 u60 60) u124 124),(R Z7257 u98 98)⟩,⟨Z1088,(R u121 Z2538 121),Z5043,Z7796⟩⟩,⟨⟨(R u71 Z325 71),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u128 Z2909 128),(R (R Z5715 u60 60) u124 124)⟩,⟨Z546,(R u71 Z2013 71),Z3735,(R Z6785 u98 98)⟩,⟨(R u1 Z823 1),Z2260,(R (R Z4724 u60 60) u124 124),Z7441⟩,⟨Z1182,Z2632,(R Z5234 u63 63),Z7844⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1280 121),(R (R Z2713 u100 100) u124 124),Z5397⟩,⟨(R u1 Z398 1),Z1817,(R u121 Z3055 121),(R Z5778 u63 63)⟩,⟨(R Z593 u92 92),(R Z2082 u100 100),Z4010,Z6865⟩,⟨Z1003,Z2402,Z4856,Z7604⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1392 u92 92),(R u62 (R u54 Z2780 54) 62),(R (R Z5462 u60 60) u124 124)⟩,⟨Z472,Z1834,Z3373,(R (R Z5841 u60 60) u124 124)⟩,⟨(R (R Z675 u30 30) u46 46),(R (R Z2157 u46 46) u58 58),(R Z4368 u63 63),Z7077⟩,⟨Z1058,Z2485,(R (R (R Z4903 u60 60) u63 63) u124 124),(R Z7772 u98 98)⟩⟩,⟨⟨Z288,(R (R Z1498 u94 94) u125 125),Z2865,(R (R Z5584 u60 60) u124 124)⟩,⟨Z491,Z1922,Z3595,(R Z6717 u82 82)⟩,⟨Z771,Z2240,(R (R Z4666 u60 60) u124 124),Z7264⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R u121 Z2547 121),Z5051,(R Z7803 u98 98)⟩⟩,⟨⟨(R u71 Z332 71),(R u65 Z1703 65),(R u128 Z2921 128),(R (R Z5736 u60 60) u124 124)⟩,⟨(R u28 Z554 28),(R u71 Z2021 71),Z3763,(R Z6794 u82 82)⟩,⟨(R u65 Z856 65),Z2281,Z4745,Z7457⟩,⟨Z1220,Z2647,(R (R Z5266 u60 60) u124 124),Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1235,Z2663,(R (R Z5308 u60 60) u124 124)⟩,⟨(R u71 Z361 71),Z1726,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5747⟩,⟨(R u28 Z565 28),Z2042,Z3840,Z6832⟩,⟨Z945,(R (R Z2293 u100 100) u124 124),(R (R Z4797 u60 60) u124 124),(R Z7463 u98 98)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z2735,(R (R Z5406 u60 60) u124 124)⟩,⟨(R u65 Z424 65),Z1823,(R u121 Z3060 121),(R (R Z5800 u60 60) u124 124)⟩,⟨Z609,(R u121 Z2112 121),Z4082,Z6879⟩,⟨(R Z1019 u82 82),Z2444,(R Z4875 u63 63),Z7659⟩⟩,⟨⟨(R Z189 u100 100),(R u32 (R u28 Z1405 28) 32),(R u62 (R u54 Z2789 54) 62),(R (R (R Z5508 u60 60) u63 63) u124 124)⟩,⟨Z480,Z1871,Z3456,(R (R Z5855 u60 60) u124 124)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z2186 u98 98) u122 122),(R (R (R Z4508 u60 60) u100 100) u124 124),Z7167⟩,⟨Z1074,(R u128 Z2499 128),Z5015,Z7785⟩⟩,⟨⟨Z294,(R (R Z1600 u79 79) u96 96),Z2874,(R (R (R Z5691 u60 60) u100 100) u124 124)⟩,⟨Z529,Z1954,Z3708,Z6749⟩,⟨Z797,Z2246,(R (R Z4688 u60 60) u124 124),Z7334⟩,⟨(R u71 Z1163 71),(R u54 Z2579 54),(R (R Z5100 u60 60) u124 124),(R Z7813 u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),Z2669,(R (R (R Z5361 u60 60) u100 100) u124 124)⟩,⟨(R u71 Z365 71),Z1803,(R u121 Z2961 121),(R (R Z5759 u60 60) u124 124)⟩,⟨Z576,Z2059,Z3866,Z6851⟩,⟨Z952,(R (R Z2320 u46 46) u61 61),(R Z4838 u100 100),(R (R Z7531 u82 82) u98 98)⟩⟩,⟨⟨(R (R Z87 u82 82) u98 98),(R u28 Z1346 28),(R (R Z2766 u118 118) u125 125),(R Z5414 u63 63)⟩,⟨Z452,Z1827,(R u128 (R u126 Z3292 126) 128),(R (R Z5814 u60 60) u124 124)⟩,⟨Z644,(R u121 Z2121 121),(R (R Z4182 u60 60) u124 124),Z7005⟩,⟨Z1023,Z2454,(R (R Z4887 u60 60) u124 124),Z7702⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z1470 u30 30) u61 61),Z2826,(R (R Z5549 u60 60) u124 124)⟩,⟨Z484,Z1900,Z3488,(R (R (R Z5862 u60 60) u63 63) u124 124)⟩,⟨(R u7 Z707 7),Z2220,(R (R Z4582 u60 60) u124 124),Z7198⟩,⟨Z1079,(R u57 Z2509 57),Z5038,Z7792⟩⟩,⟨⟨(R u71 Z319 71),(R u32 (R u28 Z1611 28) 32),Z2878,(R (R (R Z5705 u60 60) u100 100) u124 124)⟩,⟨Z543,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3718,Z6759⟩,⟨(R (R Z808 u79 79) u96 96),Z2253,(R (R Z4714 u60 60) u124 124),Z7369⟩,⟨(R u71 Z1171 71),(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122),(R (R (R Z5192 u60 60) u63 63) u124 124),Z7827⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z1276 121),Z2696,(R (R Z5380 u60 60) u124 124)⟩,⟨(R u71 Z369 71),(R Z1814 u100 100),(R u57 Z3032 57),(R Z5773 u63 63)⟩,⟨Z585,(R Z2078 u100 100),Z3974,(R Z6859 u98 98)⟩,⟨Z970,(R (R Z2345 u110 110) u125 125),Z4849,(R Z7597 u98 98)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1389 u92 92),(R Z2771 u125 125),Z5425⟩,⟨Z467,Z1831,Z3335,(R (R Z5833 u60 60) u124 124)⟩,⟨Z650,(R u121 Z2128 121),(R (R Z4306 u60 60) u124 124),Z7071⟩,⟨Z1053,Z2472,(R (R Z4896 u60 60) u124 124),(R Z7769 u98 98)⟩⟩,⟨⟨Z268,(R (R Z1495 u94 94) u125 125),Z2862,(R Z5571 u63 63)⟩,⟨Z488,Z1909,Z3566,(R (R Z5869 u60 60) u124 124)⟩,⟨(R u7 Z719 7),Z2237,Z4650,Z7258⟩,⟨Z1105,(R u121 Z2541 121),Z5044,(R Z7798 u98 98)⟩⟩,⟨⟨(R u71 Z326 71),(R u65 Z1698 65),(R u128 Z2912 128),(R (R Z5723 u60 60) u124 124)⟩,⟨(R u28 Z549 28),(R u71 Z2016 71),Z3738,Z6786⟩,⟨(R u65 Z849 65),Z2269,(R (R (R Z4730 u60 60) u63 63) u124 124),(R Z7453 u98 98)⟩,⟨Z1209,Z2642,Z5262,Z7846⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1288,(R (R Z2717 u100 100) u124 124),Z5399⟩,⟨(R u65 Z415 65),Z1819,(R u121 Z3056 121),(R (R Z5784 u60 60) u124 124)⟩,⟨Z594,Z2083,(R (R Z4042 u60 60) u124 124),Z6867⟩,⟨Z1006,Z2428,(R (R Z4857 u60 60) u124 124),Z7618⟩⟩,⟨⟨Z162,Z1393,(R u62 (R u54 Z2781 54) 62),(R (R Z5497 u60 60) u124 124)⟩,⟨Z473,Z1835,Z3427,(R Z5842 u63 63)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R Z2159 u46 46) u58 58),(R (R Z4414 u60 60) u124 124),Z7078⟩,⟨Z1064,(R u128 Z2486 128),(R (R Z4919 u60 60) u124 124),(R Z7774 u98 98)⟩⟩,⟨⟨Z289,Z1553,Z2868,(R (R (R Z5586 u60 60) u63 63) u124 124)⟩,⟨Z492,Z1923,Z3596,Z6719⟩,⟨(R u32 Z774 32),Z2241,(R Z4670 u63 63),(R Z7265 u98 98)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R u121 Z2548 121),(R (R Z5052 u60 60) u124 124),(R Z7808 u98 98)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R u65 Z1704 65),(R u128 Z2922 128),Z5739⟩,⟨(R u28 Z556 28),(R u71 Z2022 71),Z3764,(R Z6795 u82 82)⟩,⟨(R Z859 u82 82),(R (R Z2289 u100 100) u124 124),(R (R Z4749 u60 60) u124 124),Z7458⟩,⟨Z1221,Z2649,(R (R Z5275 u60 60) u124 124),Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),Z2665,(R (R Z5310 u60 60) u124 124)⟩,⟨(R u71 Z362 71),Z1729,(R u121 Z2955 121),(R (R Z5748 u60 60) u124 124)⟩,⟨(R u28 Z566 28),Z2044,Z3841,Z6834⟩,⟨Z947,(R (R Z2294 u100 100) u124 124),(R (R Z4811 u60 60) u124 124),(R Z7464 u98 98)⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2738,(R Z5407 u63 63)⟩,⟨(R u65 Z430 65),Z1824,(R u128 Z3247 128),(R (R Z5805 u60 60) u124 124)⟩,⟨Z631,(R u121 Z2115 121),Z4106,Z6923⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z2450 u79 79),(R Z4882 u63 63),Z7686⟩⟩,⟨⟨(R Z190 u100 100),(R u32 (R u28 Z1406 28) 32),(R u62 (R u54 Z2790 54) 62),(R (R Z5540 u60 60) u124 124)⟩,⟨Z481,Z1879,Z3458,Z5857⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z2187 u98 98) u110 110) u122 122),Z4566,Z7173⟩,⟨Z1075,(R u128 Z2500 128),Z5017,Z7787⟩⟩,⟨⟨Z295,(R (R Z1602 u79 79) u96 96),Z2875,(R (R (R Z5696 u60 60) u100 100) u124 124)⟩,⟨Z535,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3710,Z6755⟩,⟨Z799,Z2247,(R (R Z4702 u60 60) u124 124),(R Z7362 u98 98)⟩,⟨(R u71 Z1165 71),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z5176 u60 60) u124 124),(R Z7817 u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1270 121),Z2672,(R (R Z5371 u60 60) u124 124)⟩,⟨(R u71 Z366 71),Z1805,(R u121 Z2962 121),Z5768⟩,⟨Z579,Z2071,Z3868,Z6852⟩,⟨Z958,Z2339,(R Z4842 u100 100),(R Z7537 u82 82)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u28 Z1347 28),(R (R Z2767 u118 118) u125 125),(R (R Z5415 u60 60) u124 124)⟩,⟨Z453,Z1828,(R u128 (R u126 Z3293 126) 128),(R (R (R Z5816 u60 60) u63 63) u124 124)⟩,⟨(R Z646 u79 79),(R u121 Z2123 121),(R (R Z4246 u60 60) u124 124),Z7007⟩,⟨Z1032,Z2459,(R Z4888 u63 63),(R Z7705 u98 98)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z1472 u30 30) u61 61),Z2852,(R Z5550 u63 63)⟩,⟨Z485,Z1902,Z3489,(R (R Z5864 u60 60) u124 124)⟩,⟨(R u7 Z710 7),Z2222,(R (R Z4614 u60 60) u124 124),Z7223⟩,⟨Z1082,(R u57 Z2518 57),(R Z5041 u63 63),Z7793⟩⟩,⟨⟨(R u71 Z321 71),(R u32 (R u28 Z1612 28) 32),Z2888,(R (R (R (R Z5707 u60 60) u63 63) u100 100) u124 124)⟩,⟨(R Z544 u79 79),(R u71 Z2007 71),Z3722,Z6760⟩,⟨(R (R Z809 u79 79) u96 96),Z2255,(R (R Z4716 u60 60) u124 124),Z7435⟩,⟨(R u71 Z1174 71),(R (R (R (R Z2612 u82 82) u98 98) u118 118) u122 122),(R (R Z5220 u60 60) u124 124),Z7828⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1277 121),Z2699,(R Z5381 u63 63)⟩,⟨(R u71 Z370 71),(R Z1815 u100 100),(R u57 Z3033 57),Z5774⟩,⟨Z587,(R Z2079 u100 100),Z3978,(R Z6861 u98 98)⟩,⟨Z973,(R (R Z2346 u110 110) u125 125),Z4852,Z7598⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1390 u92 92),(R u62 (R u54 Z2774 54) 62),(R (R (R Z5452 u60 60) u100 100) u124 124)⟩,⟨Z469,Z1832,Z3352,(R (R Z5835 u60 60) u124 124)⟩,⟨(R Z651 u79 79),Z2136,(R (R Z4362 u60 60) u124 124),Z7073⟩,⟨Z1054,(R (R Z2475 u46 46) u64 64),(R (R Z4899 u60 60) u124 124),(R Z7770 u98 98)⟩⟩,⟨⟨Z286,(R (R Z1496 u94 94) u125 125),Z2863,(R (R Z5575 u60 60) u124 124)⟩,⟨Z489,Z1914,Z3589,(R (R (R Z5871 u60 60) u63 63) u124 124)⟩,⟨(R u7 Z722 7),Z2238,Z4658,Z7260⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R u121 Z2542 121),(R (R Z5045 u60 60) u124 124),(R Z7799 u98 98)⟩⟩,⟨⟨(R u71 Z328 71),(R u65 Z1700 65),(R u128 Z2913 128),(R (R Z5730 u60 60) u124 124)⟩,⟨Z551,(R u71 Z2018 71),Z3739,Z6788⟩,⟨(R u65 Z851 65),Z2272,(R (R (R Z4732 u60 60) u63 63) u124 124),Z7454⟩,⟨Z1212,Z2645,Z5264,Z1212⟩⟩⟩,⟨⟨⟨Z35,(R u28 Z1290 28),(R (R Z2718 u100 100) u124 124),(R (R Z5401 u60 60) u124 124)⟩,⟨(R u65 Z418 65),Z1820,(R u121 Z3057 121),(R Z5785 u63 63)⟩,⟨(R Z595 u92 92),(R u57 Z2086 57),(R (R Z4044 u60 60) u124 124),Z6869⟩,⟨Z1015,Z2433,(R (R Z4866 u60 60) u124 124),(R Z7652 u98 98)⟩⟩,⟨⟨Z179,(R u32 (R u28 Z1395 28) 32),(R u62 (R u54 Z2783 54) 62),(R (R Z5504 u60 60) u124 124)⟩,⟨Z476,Z1836,Z3451,(R (R Z5848 u60 60) u124 124)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z2162 u46 46) u58 58),(R (R Z4416 u60 60) u124 124),Z7079⟩,⟨Z1067,Z2487,Z4945,(R Z7775 u98 98)⟩⟩,⟨⟨Z290,(R u32 Z1554 32),Z2869,(R (R (R Z5661 u60 60) u100 100) u124 124)⟩,⟨Z503,Z1925,Z3615,Z6720⟩,⟨(R u32 Z777 32),Z2242,Z4678,(R Z7267 u98 98)⟩,⟨(R u7 Z1141 7),(R u121 Z2550 121),(R Z5053 u63 63),(R Z7809 u98 98)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1706 u98 98),(R u128 Z2924 128),Z5740⟩,⟨(R u28 Z560 28),(R u71 Z2023 71),Z3823,Z6809⟩,⟨Z885,(R Z2290 u100 100),(R (R Z4766 u60 60) u124 124),Z7459⟩,⟨Z1224,Z2658,Z5300,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1248 57),Z2666,(R (R (R Z5312 u60 60) u63 63) u124 124)⟩,⟨(R u71 Z363 71),Z1765,(R u121 Z2956 121),(R (R Z5750 u60 60) u124 124)⟩,⟨Z573,Z2047,Z3854,(R Z6848 u98 98)⟩,⟨Z948,(R (R Z2316 u46 46) u61 61),(R Z4812 u63 63),(R Z7465 u98 98)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1339 u82 82) u94 94) u122 122),Z2761,(R (R Z5410 u60 60) u124 124)⟩,⟨Z436,Z1825,Z3257,(R Z5806 u63 63)⟩,⟨Z632,(R u121 Z2117 121),(R (R Z4116 u60 60) u124 124),(R Z7001 u98 98)⟩,⟨(R Z1021 u92 92),(R Z2451 u79 79),Z4883,(R Z7697 u98 98)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u32 (R u28 Z1411 28) 32),(R u62 (R u54 Z2792 54) 62),Z5545⟩,⟨Z482,Z1898,Z3470,(R (R Z5858 u60 60) u124 124)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R (R Z2188 u98 98) u110 110) u122 122),Z4574,Z7179⟩,⟨Z1076,(R Z2502 u110 110),(R (R Z5019 u60 60) u124 124),Z7789⟩⟩,⟨⟨Z296,(R (R Z1603 u79 79) u96 96),Z2876,(R (R (R Z5700 u60 60) u100 100) u124 124)⟩,⟨(R Z540 u79 79),(R (R Z1974 u110 110) u118 118),Z3713,(R Z6756 u98 98)⟩,⟨(R (R Z805 u79 79) u96 96),Z2249,(R (R Z4704 u60 60) u124 124),Z7366⟩,⟨(R u71 Z1167 71),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z5181 u60 60) u124 124),Z7823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1271 121),Z2678,Z5376⟩,⟨(R u71 Z367 71),Z1808,(R u121 Z2963 121),Z5770⟩,⟨Z581,Z2072,Z3875,(R Z6856 u98 98)⟩,⟨Z964,(R (R Z2342 u110 110) u125 125),(R Z4846 u100 100),(R Z7548 u82 82)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u28 Z1349 28),(R (R Z2769 u118 118) u125 125),(R Z5416 u63 63)⟩,⟨Z456,Z1829,(R u128 (R u126 Z3304 126) 128),(R (R Z5821 u60 60) u124 124)⟩,⟨(R Z647 u79 79),(R u121 Z2125 121),(R (R Z4248 u60 60) u124 124),Z7038⟩,⟨Z1050,Z2461,Z4891,(R Z7707 u98 98)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1487,Z2854,Z5566⟩,⟨Z486,Z1903,Z3498,(R (R Z5866 u60 60) u124 124)⟩,⟨(R u7 Z713 7),Z2224,(R (R Z4642 u60 60) u124 124),Z7239⟩,⟨(R u54 Z1086 54),(R u121 Z2535 121),Z5042,Z7794⟩⟩,⟨⟨(R u71 Z322 71),(R u32 (R u28 Z1623 28) 32),(R Z2903 u64 64),Z5708⟩,⟨(R Z545 u79 79),(R u71 Z2010 71),Z3733,Z6784⟩,⟨(R u1 Z817 1),Z2257,(R (R Z4722 u60 60) u124 124),Z7440⟩,⟨(R u71 Z1175 71),Z2613,(R Z5221 u63 63),Z7834⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1279 121),Z2705,(R (R Z5388 u60 60) u124 124)⟩,⟨Z386,(R Z1816 u100 100),(R u57 Z3034 57),(R (R Z5777 u60 60) u124 124)⟩,⟨Z590,(R Z2081 u100 100),Z3986,Z6864⟩,⟨Z1002,(R Z2347 u125 125),Z4853,Z7601⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1391 u92 92),(R u62 (R u54 Z2777 54) 62),Z5454⟩,⟨Z470,Z1833,Z3353,(R (R (R Z5837 u60 60) u63 63) u124 124)⟩,⟨Z654,Z2151,(R (R Z4364 u60 60) u124 124),(R Z7074 u98 98)⟩,⟨Z1056,(R (R Z2480 u46 46) u64 64),(R (R Z4901 u60 60) u124 124),(R Z7771 u98 98)⟩⟩,⟨⟨Z287,(R (R Z1497 u94 94) u125 125),Z2864,(R (R Z5582 u60 60) u124 124)⟩,⟨Z490,Z1919,Z3594,(R (R (R Z5872 u60 60) u63 63) u124 124)⟩,⟨(R u32 Z770 32),Z2239,Z4662,Z7261⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 Z2544 121),(R Z5046 u63 63),(R Z7801 u98 98)⟩⟩,⟨⟨(R u71 Z329 71),(R u65 Z1701 65),Z2914,Z5732⟩,⟨(R u28 Z552 28),(R u71 Z2019 71),Z3759,Z6789⟩,⟨(R u65 Z854 65),Z2275,Z4735,Z7456⟩,⟨Z1215,Z2646,Z5265,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u28 Z1302 28),Z2719,(R Z5402 u63 63)⟩,⟨(R u65 Z421 65),Z1821,(R u121 Z3058 121),(R (R Z5786 u60 60) u124 124)⟩,⟨(R Z597 u92 92),(R u57 Z2089 57),(R Z4048 u63 63),Z6874⟩,⟨(R (R Z1017 u82 82) u92 92),Z2439,Z4869,Z7656⟩⟩,⟨⟨Z181,(R u32 (R u28 Z1399 28) 32),(R u62 (R u54 Z2786 54) 62),(R Z5505 u63 63)⟩,⟨Z478,Z1837,Z3452,(R (R Z5850 u60 60) u124 124)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z4420 u63 63),Z7163⟩,⟨Z1070,(R u128 Z2488 128),(R (R Z4950 u60 60) u124 124),Z7777⟩⟩,⟨⟨Z292,Z1592,Z2872,(R (R (R Z5670 u60 60) u100 100) u124 124)⟩,⟨Z514,Z1928,Z3620,Z6731⟩,⟨Z780,Z2243,Z4682,Z7273⟩,⟨(R u71 Z1158 71),(R u121 Z2551 121),(R (R Z5054 u60 60) u124 124),(R Z7810 u98 98)⟩⟩,⟨⟨(R u7 Z336 7),Z1723,(R Z2927 u118 118),(R (R Z5741 u60 60) u124 124)⟩,⟨(R u28 Z562 28),Z2030,Z3829,Z6818⟩,⟨Z938,(R Z2291 u124 124),(R (R Z4782 u60 60) u124 124),Z7460⟩,⟨Z1227,Z2660,(R (R Z5301 u60 60) u124 124),Z1227⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13201 ok13201)
