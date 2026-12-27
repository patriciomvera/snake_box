import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s31626 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105931) (lf 90117) (lf 90117)) (node (lf 4228112411) (lf 126455917625396) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 7231844334202947633172) (lf 13624729795) (lf 13624729795)) (lf 13282160193960349040680)) (node (node (lf 756688309476966532) (lf 123158993657932) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412526040113556504708) (lf 1035951071812173878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 7231916398394055458848) (lf 112713566560397) (lf 112713566560397)) (lf 16175145137)) (node (node (lf 11879587985) (lf 8486313007608072929308) (lf 11879587985) (lf 11879587985)) (node (lf 8633913990596238000266) (lf 136355548954736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 52232775721031) (lf 8781560010671462629438) (lf 52232775721031) (lf 52232775721031)) (lf 3326231)) (node (node (lf 48930482233367) (lf 1008923975550156840) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642742935) (lf 5460866824533992112136) (lf 105015642742935) (lf 105015642742935)) (lf 123710025162911) (lf 3277145))) (node (node (node (lf 1138823) (lf 1026913083346157608) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 1008923976355463220) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 8781541973183208931348) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1925227)) (node (node (lf 81000834017446539126980612) (lf 6641530511643681980440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981061849222) (lf 136351925076026) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 8781541979780278698016) (lf 6375989319) (lf 6375989319)) (lf 7986667575)) (node (node (lf 29139004497941) (lf 15033663516) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 1117015866581385292) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 8781650089261079969866) (lf 66526426882133) (lf 66526426882133)) (lf 3326247)) (node (node (lf 119307280490633) (lf 7896026213243641315372) (lf 119307280490633) (lf 119307280490633)) (node (lf 991257) (lf 6124985642184786214924) (lf 991257) (lf 991257)) (lf 15101206689) (lf 3408231))) (node (node (node (lf 4630618117) (lf 123157383045172) (lf 4630618117) (lf 4630618117)) (node (lf 2617548835) (lf 9150639001836842729524) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575865442438) (lf 7305703369191469744150) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7584211051)) (node (node (lf 253963) (lf 9150395792063801491480) (lf 253963) (lf 253963)) (node (lf 7046766629) (lf 131955086458956) (lf 7046766629) (lf 7046766629)) (node (lf 12396716465226540220432) (lf 8781650069469870669862) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2040049)) (node (node (lf 117110136316053) (lf 8634112140179386712092) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833321) (lf 9150666041026793046100) (lf 132503030833321) (lf 132503030833321)) (lf 1117012018962530456) (lf 3522869)) (node (node (lf 87421711769747) (lf 8855392013067104190508) (lf 87421711769747) (lf 87421711769747)) (node (lf 499757) (lf 8781325796003048243212) (lf 499757) (lf 499757)) (lf 15369535652) (lf 3408241))) (node (node (node (lf 581639) (lf 14228217940) (lf 581639) (lf 581639)) (node (lf 99517145063587) (lf 7822338321638029361206) (lf 99517145063587) (lf 99517145063587)) (node (lf 129206509461699) (lf 8781587010278994346006) (lf 129206509461699) (lf 129206509461699)) (lf 1974385)) (node (node (lf 2214731789) (lf 9150611964845915668504) (lf 2214731789) (lf 2214731789)) (node (lf 792726454291169416) (lf 125358956118106) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 51132995625029) (lf 7969885249331675054128) (lf 51132995625029) (lf 51132995625029)) (lf 3178765)) (node (node (lf 100615582834835) (lf 7527091329569755938856) (lf 100615582834835) (lf 100615582834835)) (node (lf 1532051) (lf 1035953273654001764) (lf 1532051) (lf 1532051)) (lf 14698496154) (lf 3260743)) (node (node (lf 15944730714125) (lf 8043600170231632674868) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844192414) (lf 7674638245168773726220) (lf 105015844192414) (lf 105015844192414)) (lf 131407143297191) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 10201653272) (lf 155659) (lf 155659)) (node (lf 6375858207) (lf 7822338320538517733428) (lf 6375858207) (lf 6375858207)) (node (lf 11953940561512599404548) (lf 8781397857995132813332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 132506789404901)) (node (node (lf 221195) (lf 1117010364661170262) (lf 221195) (lf 221195)) (node (lf 88858040197222780681601030) (lf 8855473083357955145782) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 936861435992506508) (lf 7231979448788838760480) (lf 936861435992506508) (lf 936861435992506508)) (lf 974947)) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (node (lf 26941055131661) (lf 9150539935839179931724) (lf 26941055131661) (lf 26941055131661)) (node (lf 65427317907527) (lf 8191327250706466537534) (lf 65427317907527) (lf 65427317907527)) (lf 3277083)) (node (node (lf 2214797321) (lf 1035951070872649768) (lf 2214797321) (lf 2214797321)) (node (lf 8120623157) (lf 6493992579054663139336) (lf 8120623157) (lf 8120623157)) (lf 8265145767599913156766) (lf 3473755))) (node (node (node (lf 1204363) (lf 1080956277062172683) (lf 1204363) (lf 1204363)) (node (lf 123705863954589) (lf 8486484157588052852788) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027664488512300269574) (lf 7010456384819777716246) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1630363545429098570)) (node (node (lf 95118293049477) (lf 6715371531134182948888) (lf 95118293049477) (lf 95118293049477)) (node (lf 22542605918217) (lf 1008922877246472250) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 8781650066171335786528) (lf 14027448519) (lf 14027448519)) (lf 8121032793)) (node (node (lf 83417800140907063963435012) (lf 136349911810076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 8486484175180238897236) (lf 3154468903) (lf 3154468903)) (lf 1549304248486510616) (lf 3309867)) (node (node (lf 972865490711134356) (lf 7822257251347178405932) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1414164371881812010) (lf 7231790286609372577804) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 7181492323) (lf 3309929))) (node (node (node (lf 11074084997) (lf 837769595577647158) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 8412553067204515938358) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 7231979443291280621590) (lf 58829979623499) (lf 58829979623499)) (lf 7449960551)) (node (node (lf 81605370723245044590002182) (lf 102264782405656) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 57727649128457) (lf 15034122324) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178595533) (lf 7453340383171314171946) (lf 132505178595533) (lf 132505178595533)) (lf 3162371)) (node (node (lf 117110136283269) (lf 9150359772062875484200) (lf 117110136283269) (lf 117110136283269)) (node (lf 131953275011240) (lf 1035951073959657558) (lf 131953275011240) (lf 131953275011240)) (lf 52233044189259) (lf 3391803)) (node (node (lf 120407060603027) (lf 1026943871886327852) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 6493974566855176880140) (lf 1564735) (lf 1564735)) (lf 61029942616135) (lf 3359091))) (node (node (node (lf 1630343) (lf 1835019) (lf 1630343) (lf 1630343)) (node (lf 99517413531813) (lf 8043735279319965663286) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634004080183119200394) (lf 8191093043734633545754) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129454063665)) (node (node (lf 3288473609) (lf 9150341751067296202780) (lf 3288473609) (lf 3288473609)) (node (lf 1044931881915941000) (lf 15705309290) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12544200349672429731908) (lf 8191327243009885143088) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3162383)) (node (node (lf 118209782161559) (lf 9150404808059149271080) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387141674136010772) (lf 1053968771675144294) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6241869853) (lf 3195211)) (node (node (lf 88521223348365) (lf 9150404814656219037748) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228259873) (lf 8781505939988143390732) (lf 4228259873) (lf 4228259873)) (lf 1071984270166769830) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 123155772432412) (lf 548883) (lf 548883)) (node (lf 14966595743) (lf 8855355988668131672116) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 7674638249566820237332) (lf 125908377182403) (lf 125908377182403)) (lf 132506789404841)) (node (node (lf 1269899) (lf 128657893941354) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 112162668904506) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 8781505950983259668512) (lf 1695823) (lf 1695823)) (lf 991351)) (node (node (lf 10109185061857406386195) (lf 8486322014807327686684) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 97318390292645) (lf 1008926176989364300) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441649815) (lf 8781650082664010203198) (lf 119311441649815) (lf 119311441649815)) (lf 3277089)) (node (node (lf 88520954929301) (lf 9150638995239772962856) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120623145) (lf 7969849198544423469064) (lf 8120623145) (lf 8120623145)) (lf 1004422578034032798) (lf 3318163))) (node (node (node (lf 1597587) (lf 11543863340) (lf 1597587) (lf 1597587)) (node (lf 123705863938193) (lf 1035951071677956148) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 7231844335302459260950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407411765419)) (node (node (lf 6346382602072256233604) (lf 9150341748868272947224) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57727649128487) (lf 9150620990736868098106) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972619) (lf 8781505953182282924068) (lf 14966972619) (lf 14966972619)) (lf 761917)) (node (node (lf 99516339626131) (lf 1008922875233206300) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 1053965472334954580) (lf 7449468967) (lf 7449468967)) (lf 123709622509721) (lf 3178801)) (node (node (lf 1269787) (lf 15033794604) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 7969660049559096819724) (lf 12819325083) (lf 12819325083)) (lf 1603338648727339076) (lf 3441003))) (node (node (node (lf 13221601413) (lf 1026920779927552054) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 117659958689846) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 8191210135125922136086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132507192090831)) (node (node (lf 1695889) (lf 15033630744) (lf 1695889) (lf 1695889)) (node (lf 128104447402149) (lf 131955623329876) (lf 128104447402149) (lf 128104447402149)) (node (lf 1080987069898670284) (lf 7305766433879904206896) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3482023)) (node (node (lf 1237015) (lf 7822230227550390878248) (lf 1237015) (lf 1237015)) (node (lf 1499317) (lf 9150639020528540401750) (lf 1499317) (lf 1499317)) (lf 12765570287955625001034) (lf 3350935)) (node (node (lf 6862900449933387776138) (lf 1117015864433901612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516151) (lf 7674566187574735667212) (lf 516151) (lf 516151)) (lf 56631493189671) (lf 3539315))) (node (node (node (lf 9740061023700435124228) (lf 15435874315) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125906229469349) (lf 9150539923744552026166) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679437) (lf 7453340374375221149722) (lf 1679437) (lf 1679437)) (lf 1657386792259289136)) (node (node (lf 5436219409) (lf 8486276978811053899804) (lf 5436219409) (lf 5436219409)) (node (lf 90068884478223274941366282) (lf 128658162139236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544200349672429617172) (lf 8191237178713918963774) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3293455)) (node (node (lf 7895918115861830975622) (lf 119858042454056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309031) (lf 1117021365481701482) (lf 4228309031) (lf 4228309031)) (lf 1826911) (lf 3178833)) (node (node (lf 86321998758028) (lf 8855274923874838855732) (lf 86321998758028) (lf 86321998758028)) (node (lf 1441185969645944864) (lf 8781587004781436207116) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 66527500755045) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 810740301231980584) (lf 1138821) (lf 1138821)) (node (lf 12819095703) (lf 1008922876843819060) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 8781505944386189901844) (lf 125908377182341) (lf 125908377182341)) (lf 136904835899561)) (node (node (lf 42334217707533) (lf 136354475368568) (lf 42334217707533) (lf 42334217707533)) (node (lf 819747502366670982) (lf 15033909306) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7449747535) (lf 8191237162221244547104) (lf 7449747535) (lf 7449747535)) (lf 974951)) (node (node (lf 10403111059) (lf 112160655638556) (lf 10403111059) (lf 10403111059)) (node (lf 96768634470564) (lf 9150566957436944203852) (lf 96768634470564) (lf 96768634470564)) (node (lf 118761685827734) (lf 7969930297422576746566) (lf 118761685827734) (lf 118761685827734)) (lf 3211559)) (node (node (lf 119307817394327) (lf 7822230229749414133804) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120606761) (lf 5534689831825006821388) (lf 8120606761) (lf 8120606761)) (lf 123710025113761) (lf 3424613))) (node (node (node (lf 1409359877) (lf 12080701492) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837821505680) (lf 8855464075059188760628) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127008023109831) (lf 7453232285785140805654) (lf 127008023109831) (lf 127008023109831)) (lf 15772237994)) (node (node (lf 7527046286980775231620) (lf 7822230218754297856024) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288670245) (lf 15034056780) (lf 3288670245) (lf 3288670245)) (node (lf 16040845519) (lf 7969849215037097885734) (lf 16040845519) (lf 16040845519)) (lf 210014640652382)) (node (node (lf 99516339658901) (lf 9150566931048665137180) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583703085) (lf 8634112170965712289876) (lf 7583703085) (lf 7583703085)) (lf 136904298930329) (lf 3326257)) (node (node (lf 50031738740763) (lf 8043699245025388494892) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 6493929530858903093260) (lf 4094124085) (lf 4094124085)) (lf 128108474179749) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 123157785698362) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 126456051843126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410282221763) (lf 7674728322658879438870) (lf 120410282221763) (lf 120410282221763)) (lf 1080995317913796814)) (node (node (lf 1695879) (lf 1008918476918194200) (lf 1695879) (lf 1695879)) (node (lf 97318121808009) (lf 125358687682646) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080987069898653840) (lf 7305793455477668479024) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3227913)) (node (node (lf 84023517438318590189256710) (lf 8633886966795087544360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532087) (lf 1080987070501879898) (lf 1532087) (lf 1532087)) (lf 122610245001371) (lf 3195205)) (node (node (lf 8043618172539877081226) (lf 9150638997438796218412) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844192414) (lf 7453250294686092181516) (lf 105015844192414) (lf 105015844192414)) (lf 108203214782563847118798886) (lf 3424633))) (node (node (node (lf 92919001391241) (lf 16107266160) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436549) (lf 9150548930943806783542) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 8781559990880253329434) (lf 44535388872717) (lf 44535388872717)) (lf 16175194321)) (node (node (lf 14026940557) (lf 7527082315773431414812) (lf 14026940557) (lf 14026940557)) (node (lf 129205167038635) (lf 131956831289446) (lf 129205167038635) (lf 129205167038635)) (node (lf 118761551593620) (lf 7969885257028256448574) (lf 118761551593620) (lf 118761551593620)) (lf 3162391)) (node (node (lf 1253401) (lf 131952670539816) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503480342) (lf 9150666049822886068324) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 123710025195735) (lf 3375445)) (node (node (lf 2214846487) (lf 117659824472116) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 7010456383720266088468) (lf 5033746499) (lf 5033746499)) (lf 62129454227497) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 756688309341978648) (lf 155653) (lf 155653)) (node (lf 6375596059) (lf 128654940913716) (lf 6375596059) (lf 6375596059)) (node (lf 111063963566275) (lf 7305631310497920057364) (lf 111063963566275) (lf 111063963566275)) (lf 13282196222757368004648)) (node (node (lf 756688309946753158) (lf 1080976070084001868) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1368103) (lf 1053965470321688630) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 7305703374689027883040) (lf 114912724033677) (lf 114912724033677)) (lf 132506789224625)) (node (node (lf 14027071633) (lf 8855247889082935050268) (lf 14027071633) (lf 14027071633)) (node (lf 1053944578863022218) (lf 1008922878454431820) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 52232775720983) (lf 7969930293024530235454) (lf 52232775720983) (lf 52232775720983)) (lf 3162395)) (node (node (lf 1677910025) (lf 9150548923247225389096) (lf 1677910025) (lf 1677910025)) (node (lf 104465886920854) (lf 7010438362724686807048) (lf 104465886920854) (lf 104465886920854)) (lf 122610245099727) (lf 3342681))) (node (node (node (lf 1204359) (lf 1035920282600914984) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 8486466143189543338036) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276964839556) (lf 7674755343157132083220) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 61030076801099)) (node (node (lf 95118293082253) (lf 7822122132363240767512) (lf 95118293082253) (lf 95118293082253)) (node (lf 1384489) (lf 8043699252721969889338) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 7969930276531855818784) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 46731190542357) (lf 125354795368476) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 8855473095452583051340) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 8781623070961850581072) (lf 48934106603545) (lf 48934106603545)) (lf 3162411)) (node (node (lf 119307817394313) (lf 1008906383632285740) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 6272559594774731063308) (lf 1531963) (lf 1531963)) (lf 1013431976446263456) (lf 3457383))) (node (node (node (lf 4630814725) (lf 1026919680415924276) (lf 4630814725) (lf 4630814725)) (node (lf 2885984291) (lf 9150666023434607001652) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 7674638250666331865110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129856929839)) (node (node (lf 385055) (lf 100065759117336) (lf 385055) (lf 385055)) (node (lf 57727112224777) (lf 136353133035596) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716465226540220432) (lf 7010555475006696325162) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2040033)) (node (node (lf 99516339626117) (lf 6641602578033813061672) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833297) (lf 8855419057754612645974) (lf 132503030833297) (lf 132503030833297)) (lf 1117015867454570648) (lf 3408183)) (node (node (lf 102815008792731) (lf 9150539918246993887276) (lf 102815008792731) (lf 102815008792731)) (node (lf 499741) (lf 6272586616372495335436) (lf 499741) (lf 499741)) (lf 127558718357668) (lf 3441009))) (node (node (node (lf 1122439) (lf 14630871130) (lf 1122439) (lf 1122439)) (node (lf 125905424130211) (lf 8043699250522946633782) (lf 125905424130211) (lf 125905424130211)) (node (lf 129207314800843) (lf 6493974574551758274586) (lf 129207314800843) (lf 129207314800843)) (lf 62129856913489)) (node (node (lf 3288473613) (lf 9150620972045170425880) (lf 3288473613) (lf 3288473613)) (node (lf 1044931881915957412) (lf 136354072559706) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 46734814781461) (lf 8781541988576371720240) (lf 46734814781461) (lf 46734814781461)) (lf 3195149)) (node (node (lf 118207768879251) (lf 7896026211044618059816) (lf 118207768879251) (lf 118207768879251)) (node (lf 837769598329962642) (lf 1053967672163516516) (lf 837769598329962642) (lf 837769598329962642)) (lf 122060489179290) (lf 3293511)) (node (node (lf 18143888187405) (lf 1008906384169156660) (lf 18143888187405) (lf 18143888187405)) (node (lf 516157) (lf 7969786150348663422988) (lf 516157) (lf 516157)) (lf 130857454854342) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 10201686040) (lf 286731) (lf 286731)) (node (lf 10805829787) (lf 8043699249423435006004) (lf 10805829787) (lf 10805829787)) (node (lf 11953940565910645915652) (lf 7010555462912068419604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136904835916005)) (node (node (lf 352267) (lf 123159933149274) (lf 352267) (lf 352267)) (node (lf 88859811084653856798556166) (lf 9150620988537844842550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362968260748) (lf 7305766425083811184672) (lf 114362968260748) (lf 114362968260748)) (lf 974931)) (node (node (lf 1543675923) (lf 7527091322972686172188) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 1008923977966075980) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 8560262132181328658494) (lf 52232641372183) (lf 52232641372183)) (lf 3293467)) (node (node (lf 48930482233353) (lf 1053965469382164520) (lf 48930482233353) (lf 48930482233353)) (node (lf 450601) (lf 6494001586253917896712) (lf 450601) (lf 450601)) (lf 1008928926708973726) (lf 3490139))) (node (node (node (lf 1335435) (lf 1116985075625295912) (lf 1335435) (lf 1335435)) (node (lf 123705863954585) (lf 8855419039062914973748) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106338197510) (lf 8191048005539336503318) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1630363545429098538)) (node (node (lf 112710479093893) (lf 92369177608216) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112241189) (lf 8855392020763685584954) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966989007) (lf 6494001601647080685604) (lf 14966989007) (lf 14966989007)) (lf 1693419988264484952)) (node (node (lf 86321931657363) (lf 1008918477186629660) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 8855419056655101018196) (lf 4228243499) (lf 4228243499)) (lf 123709622509781) (lf 3391789)) (node (node (lf 972861642219094152) (lf 112161729380396) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1414164371881811994) (lf 7305577262904345001996) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1876069) (lf 3342697))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 13221568645) (lf 13221568645)) (node (lf 11476967587) (lf 9150422830154240180278) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 7305766419586253045782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449927727)) (node (node (lf 1187979) (lf 112160387203096) (lf 1187979) (lf 1187979)) (node (lf 7046766601) (lf 125358553464916) (lf 7046766601) (lf 7046766601)) (node (lf 132506252353741) (lf 8781505956480817807402) (lf 132506252353741) (lf 132506252353741)) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 6715425583125804515368) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080961228892078224) (lf 1080987070233444438) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 52233044189211) (lf 3473723)) (node (node (lf 120409073885339) (lf 1035951071141085228) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 7010483400919983849484) (lf 4228341815) (lf 4228341815)) (lf 61029942616103) (lf 3391859))) (node (node (node (lf 1122313) (lf 1835147) (lf 1122313) (lf 1122313)) (node (lf 95119098552453) (lf 1008922876978036790) (lf 95119098552453) (lf 95119098552453)) (node (lf 8634058124478226456714) (lf 7010510430214329516058) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1657386792662138960)) (node (node (lf 5435957257) (lf 6641602571436743295004) (lf 5435957257) (lf 5435957257)) (node (lf 1400875) (lf 16107962480) (lf 1400875) (lf 1400875)) (node (lf 12544200349672429731860) (lf 8781623053369664536624) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3211535)) (node (node (lf 118209782145171) (lf 9150422822457658785832) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148056213) (lf 1080990369439416422) (lf 12148056213) (lf 12148056213)) (lf 6241820749) (lf 3244363)) (node (node (lf 720662262378037388) (lf 102266661453876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 499761) (lf 8191237151226128269324) (lf 499761) (lf 499761)) (lf 130857387475110) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 548899) (lf 548899)) (node (lf 10671579287) (lf 9150503893848021368884) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 8781442893991406600212) (lf 125908377247941) (lf 125908377247941)) (lf 136904835915945)) (node (node (lf 1400971) (lf 128657893974122) (lf 1400971) (lf 1400971)) (node (lf 127004935774371) (lf 116560715481146) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436465227) (lf 7305793446681575456800) (lf 5436465227) (lf 5436465227)) (lf 8121147495)) (node (node (lf 10134659219) (lf 9150404801462079504412) (lf 10134659219) (lf 10134659219)) (node (lf 95119232770189) (lf 8486484170782192386124) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976533143) (lf 8781695118660283990078) (lf 122609976533143) (lf 122609976533143)) (lf 3195173)) (node (node (lf 84122774184073) (lf 6862999537914772619308) (lf 84122774184073) (lf 84122774184073)) (node (lf 434217) (lf 8191210127429340741640) (lf 434217) (lf 434217)) (lf 123710025179345) (lf 3514795))) (node (node (node (lf 1597603) (lf 963864887586111532) (lf 1597603) (lf 1597603)) (node (lf 123705863905425) (lf 1053965470187470900) (lf 123705863905425) (lf 123705863905425)) (node (lf 118211393151171) (lf 7305631311597431685142) (lf 118211393151171) (lf 118211393151171)) (lf 15973834954)) (node (node (lf 7526974222789667537028) (lf 6715425574329711493144) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2751782921) (lf 9150639005135377612858) (lf 2751782921) (lf 2751782921)) (node (lf 16040714443) (lf 8560289139485441769508) (lf 16040714443) (lf 16040714443)) (lf 25502122044)) (node (node (lf 117108525670547) (lf 9150539909450900865052) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 1080987070099226708) (lf 7449600047) (lf 7449600047)) (lf 136903762043033) (lf 3211569)) (node (node (lf 32437673631771) (lf 125355869110316) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911211163) (lf 8191020978444014092300) (lf 105015911211163) (lf 105015911211163)) (lf 1603338648727339044) (lf 3457387))) (node (node (node (lf 11074183301) (lf 1080963975456096310) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 119858981978166) (lf 1400995) (lf 1400995)) (node (lf 113813212455107) (lf 8560145016600784257046) (lf 113813212455107) (lf 113813212455107)) (lf 132507192058063)) (node (node (lf 1302667) (lf 125354526933016) (lf 1302667) (lf 1302667)) (node (lf 97318121824393) (lf 136353669906516) (lf 97318121824393) (lf 97318121824393)) (node (lf 1008921229322190992) (lf 7969849220534656024624) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3514795)) (node (node (lf 30238650343447) (lf 7896017203845363302440) (lf 30238650343447) (lf 30238650343447)) (node (lf 1532085) (lf 1026943874973335642) (lf 1532085) (lf 1532085)) (lf 12765570287955625000986) (lf 3408193)) (node (node (lf 8043492070650799079562) (lf 9150611975841031946284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516127) (lf 7969714092754625363980) (lf 516127) (lf 516127)) (lf 61029808136231) (lf 3252619))) (node (node (node (lf 9740061028098481635332) (lf 15436177510) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125905424130181) (lf 1008923976489680950) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535388921925) (lf 7969849208440028119066) (lf 44535388921925) (lf 44535388921925)) (lf 16175194345)) (node (node (lf 9731940489) (lf 8855211860285916020764) (lf 9731940489) (lf 9731940489)) (node (lf 90068884532267569981440010) (lf 131956697071716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307415701) (lf 8560172060188781084734) (lf 119311307415701) (lf 119311307415701)) (lf 3326223)) (node (node (lf 7896026202252887867526) (lf 15033761832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309015) (lf 1117024664016584816) (lf 4228309015) (lf 4228309015)) (lf 6376087639) (lf 3211601)) (node (node (lf 87971467526284) (lf 9150422829054728552500) (lf 87971467526284) (lf 87971467526284)) (node (lf 1597507) (lf 8191327223218675843084) (lf 1597507) (lf 1597507)) (lf 66528037642343) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 819747500218302504) (lf 1204357) (lf 1204357)) (node (lf 14966579351) (lf 8486457135990288580660) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839618) (lf 7305793440084505690132) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1117024664621465828)) (node (node (lf 42334217805837) (lf 1117018061242564708) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035920284480454790) (lf 125356808634426) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214727) (lf 8781532972581023940640) (lf 5302214727) (lf 5302214727)) (lf 974935)) (node (node (lf 1237139) (lf 116558702215196) (lf 1237139) (lf 1237139)) (node (lf 96768634470540) (lf 1035951073288568908) (lf 96768634470540) (lf 96768634470540)) (node (lf 999917878962077846) (lf 8781587036667273412678) (lf 999917878962077846) (lf 999917878962077846)) (lf 3227943)) (node (node (lf 119307280507017) (lf 1008905284120641580) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120606745) (lf 5682263784414951669772) (lf 8120606745) (lf 8120606745)) (lf 15101272273) (lf 3457381))) (node (node (node (lf 2483101701) (lf 12080734260) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821472912) (lf 9150611980239078457396) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 963883583311200390) (lf 6494019608349008805910) (lf 963883583311200390) (lf 963883583311200390)) (lf 130857655943338)) (node (node (lf 253969) (lf 8043591147639215128600) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 125358016593996) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125297862) (lf 8191210143922015158310) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 210014640652350)) (node (node (lf 117108525703317) (lf 1117015863360159772) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703081) (lf 8855473099850629562452) (lf 7583703081) (lf 7583703081)) (lf 1117015867454570708) (lf 3375413)) (node (node (lf 85231410240267290920763402) (lf 1008918478260371500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124077) (lf 7231799293808627335180) (lf 4094124077) (lf 4094124077)) (lf 15571132612) (lf 3309935))) (node (node (node (lf 73735) (lf 1053944576715079738) (lf 73735) (lf 73735)) (node (lf 88255274378863047984037892) (lf 128655075131446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206375243971) (lf 8191237156723686408214) (lf 129206375243971) (lf 129206375243971)) (lf 131957436268750)) (node (node (lf 1695903) (lf 9150503878454858579992) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 131955757547606) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839167571) (lf 7969876242132420296752) (lf 5839167571) (lf 5839167571)) (lf 3260681)) (node (node (lf 84023517546404981246148614) (lf 9150395800859894513704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499299) (lf 1117015867520909402) (lf 1499299) (lf 1499299)) (lf 14899962058) (lf 3162439)) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (node (lf 12819316918) (lf 7010555458514021908492) (lf 12819316918) (lf 12819316918)) (lf 131407277777095) (lf 3449251))) (node (node (node (lf 6198790635083801870468) (lf 16644104312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 1008926175512969270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249052438445024641036) (lf 8191327230915257237530) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16175194289)) (node (node (lf 10805715081) (lf 7822230220953321111580) (lf 10805715081) (lf 10805715081)) (node (lf 837764100167843978) (lf 136354877866086) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295793812) (lf 8191246185913173721150) (lf 14295793812) (lf 14295793812)) (lf 3227927)) (node (node (lf 18143619768341) (lf 136350717116456) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292327) (lf 9150639029324633423974) (lf 12819292327) (lf 12819292327)) (lf 123710025195727) (lf 3391829)) (node (node (lf 4228128799) (lf 119858847760436) (lf 4228128799) (lf 4228128799)) (node (lf 5570617411) (lf 7231817312605183361044) (lf 5570617411) (lf 5570617411)) (lf 66527500738601) (lf 3473791))))) (node (node (node (node (node (lf 286725) (lf 756688302966505483) (lf 286725) (lf 286725)) (node (lf 4228112407) (lf 131953475846196) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 7674566191972782178324) (lf 1613893) (lf 1613893)) (lf 13282196226605860044840)) (node (node (lf 1138699) (lf 123159530496084) (lf 1138699) (lf 1138699)) (node (lf 56628003282983) (lf 1080987068085960758) (lf 56628003282983) (lf 56628003282983)) (node (lf 114362968260804) (lf 7969786161343779700768) (lf 114362968260804) (lf 114362968260804)) (lf 16174948529)) (node (node (lf 14027202705) (lf 9150395794262824747036) (lf 14027202705) (lf 14027202705)) (node (lf 1417261) (lf 8486457149184428113996) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 8191291221909447508030) (lf 48934106488855) (lf 48934106488855)) (lf 3195163)) (node (node (lf 48929945346057) (lf 1008926174573445160) (lf 48929945346057) (lf 48929945346057)) (node (lf 450613) (lf 7010483398720960593928) (lf 450613) (lf 450613)) (lf 122610245099679) (lf 3359067))) (node (node (node (lf 1335431) (lf 1053934681110429736) (lf 1335431) (lf 1335431)) (node (lf 10625473221738958618640) (lf 8855401024664405458996) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 8781587009179482718228) (lf 1630279) (lf 1630279)) (lf 61030076604459)) (node (node (lf 112710479126669) (lf 8043483061248158040088) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663461) (lf 8486421110491804434490) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 8781587015776552484896) (lf 7449862223) (lf 7449862223)) (lf 8121147497)) (node (node (lf 46732801155093) (lf 128653330300956) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 1008923978502946900) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882073) (lf 8781695136252470034526) (lf 66526426882073) (lf 66526426882073)) (lf 3195179)) (node (node (lf 720660063086346376) (lf 102266124582956) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638710399003) (lf 6493920523659648335884) (lf 34638710399003) (lf 34638710399003)) (lf 6913040483) (lf 3178857))) (node (node (node (lf 9463472261) (lf 1116991672695062580) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 102266795671606) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 7969786155846221561878) (lf 1663051) (lf 1663051)) (lf 7584211047)) (node (node (lf 647199) (lf 1008906382290108440) (lf 647199) (lf 647199)) (node (lf 3288670217) (lf 117661971955796) (lf 3288670217) (lf 3288670217)) (node (lf 1513271052884099088) (lf 7305703380186586021930) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 1974497)) (node (node (lf 117108525670533) (lf 94569274638376) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030800529) (lf 9150566962934502342742) (lf 132503030800529) (lf 132503030800529)) (lf 1117015867454554264) (lf 3424567)) (node (node (lf 120407194837147) (lf 1008923975818592300) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074925) (lf 7010456379322219577356) (lf 4094074925) (lf 4094074925)) (lf 1892455) (lf 3457393))) (node (node (node (lf 1237127) (lf 1835015) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 1008918478931460150) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314768067) (lf 7010483408616565243930) (lf 129207314768067) (lf 129207314768067)) (lf 62129856913457)) (node (node (lf 5435957261) (lf 6715371533333206204444) (lf 5435957261) (lf 5435957261)) (node (lf 1044928033423917192) (lf 15302656100) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51133264076869) (lf 7969930285327948841008) (lf 51133264076869) (lf 51133264076869)) (lf 3260685)) (node (node (lf 100615985504407) (lf 1008906383363850280) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 1080989269927788644) (lf 1482805) (lf 1482805)) (lf 6241869909) (lf 3342663)) (node (node (lf 88521223397517) (lf 8486322028001467220020) (lf 88521223397517) (lf 88521223397517)) (node (lf 516145) (lf 8781442889593360089100) (lf 516145) (lf 516145)) (lf 130857454854310) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 774704907143184412) (lf 548875) (lf 548875)) (node (lf 10805829783) (lf 1008918478797242420) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 7231916391796985692180) (lf 117111747289283) (lf 117111747289283)) (lf 128108608659625)) (node (node (lf 614411) (lf 123159933182042) (lf 614411) (lf 614411)) (node (lf 88859811120682653817520134) (lf 9150639002936354357302) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713499443340) (lf 7674701306558673305632) (lf 112713499443340) (lf 112713499443340)) (lf 811091)) (node (node (lf 1812111379) (lf 7822239228152575868956) (lf 1812111379) (lf 1812111379)) (node (lf 11068316686594672508964) (lf 8855401037858544992332) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 122610110881991) (lf 8781623061066245931070) (lf 122610110881991) (lf 122610110881991)) (lf 3178785)) (node (node (lf 5972959257) (lf 1117015864165466152) (lf 5972959257) (lf 5972959257)) (node (lf 450585) (lf 8560036922513145774088) (lf 450585) (lf 450585)) (lf 1008928926708908190) (lf 3244383))) (node (node (node (lf 1597579) (lf 1116985075893731368) (lf 1597579) (lf 1597579)) (node (lf 88521223381137) (lf 9150566944242804670516) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736550504384708614) (lf 6493974572352735019030) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1630363545428901930)) (node (node (lf 112711552835717) (lf 1008898685708599320) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288670247) (lf 9150539925943575281722) (lf 3288670247) (lf 3288670247)) (node (lf 16040730831) (lf 8191102056431446442020) (lf 16040730831) (lf 16040730831)) (lf 16712016089)) (node (node (lf 99516071190675) (lf 9150503880653881835548) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 9150566961834990714964) (lf 7449468971) (lf 7449468971)) (lf 136903762043093) (lf 3457325)) (node (node (lf 972865490711134344) (lf 116559775957036) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11584834534455803985946) (lf 7453151215494289850380) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 57731139264581) (lf 3359083))) (node (node (node (lf 10000375941) (lf 12214951990) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 112162400469046) (lf 1351843) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 7453340372176197894166) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110620845065368920025317422)) (node (node (lf 1187975) (lf 116558433779736) (lf 1187975) (lf 1187975)) (node (lf 97318121824421) (lf 126458065109076) (lf 97318121824421) (lf 97318121824421)) (node (lf 123709085556881) (lf 8781541985277836836906) (lf 123709085556881) (lf 123709085556881)) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 98967321215016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131953275011216) (lf 1117015867252473942) (lf 131953275011216) (lf 131953275011216)) (lf 51133398212635) (lf 3506491)) (node (node (lf 120409073901723) (lf 1053965469650599980) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 7231844329804901122060) (lf 4228341807) (lf 4228341807)) (lf 65427989127239) (lf 3424627))) (node (node (node (lf 79790579942186610048679940) (lf 15301959780) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692598437) (lf 8486457137089800208438) (lf 125905692598437) (lf 125905692598437)) (node (lf 8634058123378647646346) (lf 6494019610548032061466) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1657386792662138928)) (node (node (lf 3288604689) (lf 6715389547731715719196) (lf 3288604689) (lf 3288604689)) (node (lf 58827831877675) (lf 16644833400) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544182333624451366932) (lf 7305793463174249873470) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3244303)) (node (node (lf 118209782210711) (lf 112161460944936) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148048020) (lf 1117019166458445926) (lf 12148048020) (lf 12148048020)) (lf 6241820701) (lf 3342667)) (node (node (lf 87971467575444) (lf 7527109350565335220276) (lf 87971467575444) (lf 87971467575444)) (node (lf 499745) (lf 7674737324360576057356) (lf 499745) (lf 499745)) (lf 1908841) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774711504212951080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 7896161325630509187124) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 7969849205141493235732) (lf 117111747289221) (lf 117111747289221)) (lf 136905372803301)) (node (node (lf 1663115) (lf 131956428857456) (lf 1663115) (lf 1663115)) (node (lf 127005875314855) (lf 117660227125306) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465223) (lf 7674728328156437577760) (lf 5436465223) (lf 5436465223)) (lf 8121147479)) (node (node (lf 10403094675) (lf 102265050841116) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 8634058123372137234508) (lf 97318390243469) (lf 97318390243469)) (node (lf 122060287959238) (lf 8781541999571487998020) (lf 122060287959238) (lf 122060287959238)) (lf 3309861)) (node (node (lf 119307280507029) (lf 98967589650476) (lf 119307280507029) (lf 119307280507029)) (node (lf 434201) (lf 8781505937789120135176) (lf 434201) (lf 434201)) (lf 15101321433) (lf 3375461))) (node (node (node (lf 7158066364012550996100) (lf 1116987274916986924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 725166411895472272) (lf 1080987067951743028) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 127007486173379) (lf 7674566193072293806102) (lf 127007486173379) (lf 127007486173379)) (lf 15973834922)) (node (node (lf 7527046280383705464964) (lf 98966247473176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7046766631) (lf 116561923440716) (lf 7046766631) (lf 7046766631)) (node (lf 14966972615) (lf 8560081975002093977638) (lf 14966972615) (lf 14966972615)) (lf 7986864223)) (node (node (lf 117110136283283) (lf 9150548916650155622428) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 1117015867118256212) (lf 1450033) (lf 1450033)) (lf 123709622493337) (lf 3244337)) (node (node (lf 32437539397651) (lf 126455380754476) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466155389082) (lf 8559955859918876213260) (lf 104466155389082) (lf 104466155389082)) (lf 1603336999258325028) (lf 3162479))) (node (node (node (lf 13221666949) (lf 1116992772206690358) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 15033876534) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 8781505945485701529622) (lf 120410416455883) (lf 120410416455883)) (lf 131407411994831)) (node (node (lf 1695883) (lf 131951596797976) (lf 1695883) (lf 1695883)) (node (lf 128104984289447) (lf 119861129461846) (lf 128104984289447) (lf 128104984289447)) (node (lf 1080978823360118928) (lf 8191210149419573297200) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3178761)) (node (node (lf 47832447000599) (lf 1008905283852206120) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482915) (lf 1035951074228093018) (lf 1482915) (lf 1482915)) (lf 12765561280206010400794) (lf 3547567)) (node (node (lf 8043618172539944263818) (lf 8634112148975479734316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341815) (lf 8781370831999322030092) (lf 4228341815) (lf 4228341815)) (lf 65427854647335) (lf 3375481))) (node (node (node (lf 9740061028098951421958) (lf 15704612970) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 125906229502117) (lf 8486466144289054965814) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 8191210137324945391642) (lf 44535388921869) (lf 44535388921869)) (lf 132507192074449)) (node (node (lf 10805715085) (lf 6862999529118679597084) (lf 10805715085) (lf 10805715085)) (node (lf 102815948431523) (lf 136354743648356) (lf 102815948431523) (lf 102815948431523)) (node (lf 14497259716) (lf 8781532989073698357310) (lf 14497259716) (lf 14497259716)) (lf 3522835)) (node (node (lf 7896026205551489900678) (lf 125355600674856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691307031) (lf 9150621013826612281444) (lf 3691307031) (lf 3691307031)) (lf 6376054815) (lf 3244369)) (node (node (lf 1302559) (lf 112162266251316) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 8781650055176219508748) (lf 4765294659) (lf 4765294659)) (lf 66527500754985) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 837761898996252712) (lf 1335429) (lf 1335429)) (node (lf 14966841503) (lf 8855392017465150701620) (lf 14966841503) (lf 14966841503)) (node (lf 954875284410613892) (lf 8191237155624174780436) (lf 954875284410613892) (lf 954875284410613892)) (lf 1117024664621465768)) (node (node (lf 80999653353768227677749252) (lf 1117021359777448042) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322021408760414342) (lf 128655343566906) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6375989323) (lf 7674737335355692335136) (lf 6375989323) (lf 6375989323)) (lf 974903)) (node (node (lf 1269907) (lf 117658213859356) (lf 1269907) (lf 1269907)) (node (lf 95119165653132) (lf 1053965471798083660) (lf 95119165653132) (lf 95119165653132)) (node (lf 122060220711062) (lf 8781623065464292442182) (lf 122060220711062) (lf 122060220711062)) (lf 3260711)) (node (node (lf 88520954912905) (lf 9150395803058917769260) (lf 88520954912905) (lf 88520954912905)) (node (lf 335897) (lf 5903624713299868942348) (lf 335897) (lf 335897)) (lf 123709622460577) (lf 3506533))) (node (node (node (lf 4630585349) (lf 963869285632622644) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837687255184) (lf 8855473082258443518004) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1035941177349128326) (lf 7010555464011580047382) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1957999)) (node (node (lf 385041) (lf 1008905282778464280) (lf 385041) (lf 385041)) (node (lf 57727649128485) (lf 126457528238156) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 8560145025396877279270) (lf 1712209) (lf 1712209)) (lf 210014640521278)) (node (node (lf 99516071190661) (lf 8486529180390187106332) (lf 99516071190661) (lf 99516071190661)) (node (lf 91882494582086001678942224) (lf 9150621005030519259220) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1008925627905638552) (lf 3391797)) (node (node (lf 85232590831888008332066826) (lf 1008922876306948140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124061) (lf 7305586270103599759372) (lf 4094124061) (lf 4094124061)) (lf 15571132580) (lf 3342703))) (node (node (node (lf 188423) (lf 1116994971498381370) (lf 188423) (lf 188423)) (node (lf 88255274414891845003001860) (lf 131953610063926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129207314784459) (lf 8781532967083465801750) (lf 129207314784459) (lf 129207314784459)) (lf 131957436235982)) (node (node (lf 927828394321723526) (lf 8043735262827291246616) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 128104447385737) (lf 136353804124246) (lf 128104447385737) (lf 128104447385737)) (node (lf 6107603027) (lf 8781532981377116962864) (lf 6107603027) (lf 6107603027)) (lf 3293449)) (node (node (lf 84023517546408279848181766) (lf 6863008542915004121128) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499283) (lf 8855464095949909688410) (lf 1499283) (lf 1499283)) (lf 14899962010) (lf 3211591)) (node (node (lf 18143888236565) (lf 7527091336166825705524) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819316894) (lf 7231916387398939181068) (lf 12819316894) (lf 12819316894)) (lf 131407277777063) (lf 3473785))) (node (node (node (lf 684626317392527492) (lf 16644137080) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412490009117514285188) (lf 9150566945342316298294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724082885) (lf 8781650062872800903194) (lf 114912724082885) (lf 114912724082885)) (lf 132507191877809)) (node (node (lf 11879456905) (lf 8043591149838238384156) (lf 11879456905) (lf 11879456905)) (node (lf 1053936882281627786) (lf 131957099724906) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 118761551593620) (lf 8560181067388035842110) (lf 118761551593620) (lf 118761551593620)) (lf 3277079)) (node (node (lf 18143619768329) (lf 9150503887250951602216) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292311) (lf 9150666050922397696102) (lf 12819292311) (lf 12819292311)) (lf 123710025195679) (lf 3424597)) (node (node (lf 6375612447) (lf 15033860148) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 6493974571253223391252) (lf 13356277955) (lf 13356277955)) (lf 66528037642281) (lf 3506559))))) (node (node (node (node (node (lf 548869) (lf 810731504870522904) (lf 548869) (lf 548869)) (node (lf 6375596055) (lf 136351522422836) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 8781370836397368541204) (lf 55531042086981) (lf 55531042086981)) (lf 13282196226605860028456)) (node (node (lf 106507) (lf 1117009265149542484) (lf 106507) (lf 106507)) (node (lf 56628540203047) (lf 1117015865104990262) (lf 56628540203047) (lf 56628540203047)) (node (lf 936861435992506508) (lf 8781442900588476366880) (lf 936861435992506508) (lf 936861435992506508)) (lf 1085498367650955440)) (node (node (lf 7674638256168252833928) (lf 6863008536317934354460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131685) (lf 8855392030659290234956) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641470535) (lf 8781587032269226901566) (lf 52232641470535) (lf 52232641470535)) (lf 3244315)) (node (node (lf 5972893719) (lf 9150566937645734903848) (lf 5972893719) (lf 5972893719)) (node (lf 3691421721) (lf 6125057697579801018376) (lf 3691421721) (lf 3691421721)) (lf 1008928926708973774) (lf 3391835))) (node (node (node (lf 1597575) (lf 1080956277062172679) (lf 1597575) (lf 1597575)) (node (lf 88521357631641) (lf 1008926175378751540) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687883331) (lf 8560289130689348747284) (lf 56630687883331) (lf 56630687883331)) (lf 58830516477995)) (node (node (lf 112711552868493) (lf 9150287705672744402968) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751782949) (lf 8633995063081749282874) (lf 2751782949) (lf 2751782949)) (node (lf 14027448523) (lf 8781623044573571514400) (lf 14027448523) (lf 14027448523)) (lf 8121147481)) (node (node (lf 46732801187861) (lf 131951865233436) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 1008926177526235220) (lf 7449485359) (lf 7449485359)) (lf 66526426865689) (lf 3244331)) (node (node (lf 7969714099905612644488) (lf 7527109346167288709164) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576050203) (lf 7010429357724455305228) (lf 34638576050203) (lf 34638576050203)) (lf 7181475939) (lf 3228009))) (node (node (node (lf 10000343173) (lf 1116991672963498036) (lf 10000343173) (lf 10000343173)) (node (lf 6644097059) (lf 7822257256844736544822) (lf 6644097059) (lf 6644097059)) (node (lf 58829174317131) (lf 8781442895090918227990) (lf 58829174317131) (lf 58829174317131)) (lf 7584210991)) (node (node (lf 647215) (lf 9150404799263056248856) (lf 647215) (lf 647215)) (node (lf 7046832169) (lf 119860995244116) (lf 7046832169) (lf 7046832169)) (node (lf 123709085573325) (lf 7453277332776530870314) (lf 123709085573325) (lf 123709085573325)) (lf 16644964576)) (node (node (lf 117110136348821) (lf 1008900885805629480) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318323159184) (lf 1026943874704900182) (lf 97318323159184) (lf 97318323159184)) (lf 1794139) (lf 3359035)) (node (node (lf 102814874558611) (lf 1008926174841880620) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074909) (lf 7231817308207136849932) (lf 4094074909) (lf 4094074909)) (lf 57731273482311) (lf 3482023))) (node (node (node (lf 1368199) (lf 1835143) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 8412634131997808754742) (lf 125906229436579) (lf 125906229436579)) (node (lf 8043708269824413548682) (lf 7231844337501482516506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856716849)) (node (node (lf 2214731785) (lf 1008898685977034780) (lf 2214731785) (lf 2214731785)) (node (lf 1044931881915957384) (lf 15436873830) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 51132995510293) (lf 8781587024572645507120) (lf 51132995510293) (lf 51132995510293)) (lf 3293453)) (node (node (lf 118208171548823) (lf 8855256902879259574312) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557072917) (lf 1117018066946818148) (lf 3557072917) (lf 3557072917)) (lf 6241869901) (lf 3162443)) (node (node (lf 86322065875085) (lf 8855256909476329340980) (lf 86322065875085) (lf 86322065875085)) (node (lf 516129) (lf 8191210129628363997196) (lf 516129) (lf 516129)) (lf 127558852591782) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 10470121500) (lf 286739) (lf 286739)) (node (lf 12819112095) (lf 8486421107193269551156) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 7305703368091958116372) (lf 125907840311491) (lf 125907840311491)) (lf 136905372803303)) (node (node (lf 1155211) (lf 1117012563684425818) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952419553286) (lf 9150666024534118629430) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114362968211596) (lf 7969849211738563002400) (lf 114362968211596) (lf 114362968211596)) (lf 203417570787410)) (node (node (lf 1812127763) (lf 8043600157037493141532) (lf 1812127763) (lf 1812127763)) (node (lf 11068316686594672459788) (lf 9150548943038434689100) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122610110881943) (lf 8560289153779092930622) (lf 122610110881943) (lf 122610110881943)) (lf 3211553)) (node (node (lf 5972893705) (lf 9150611973642008690728) (lf 5972893705) (lf 5972893705)) (node (lf 991287) (lf 8560081958509419560968) (lf 991287) (lf 991287)) (lf 1008928926440472734) (lf 3277151))) (node (node (node (lf 1335443) (lf 819749699509993516) (lf 1335443) (lf 1335443)) (node (lf 123705863938201) (lf 1026943872423198772) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736550504854511622) (lf 7010483406417541988374) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1630361895557480490)) (node (node (lf 112711552966797) (lf 8412471985918548705304) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663433) (lf 1026943872825851962) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 8191210142822503530532) (lf 13893198023) (lf 13893198023)) (lf 16712007896)) (node (node (lf 117108257235091) (lf 8043735265026314502172) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 1035951073825439828) (lf 4228243495) (lf 4228243495)) (lf 119311441764505) (lf 3522861)) (node (node (lf 972865490711117960) (lf 117659287601196) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325099) (lf 7674512144379207122956) (lf 12819325099) (lf 12819325099)) (lf 57731139018789) (lf 3391851))) (node (node (node (lf 11074117765) (lf 918834388870463542) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 116560447045686) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 7674701301061115166742) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 132507192090855)) (node (node (lf 1302673) (lf 117657945423896) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 128657088397396) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353681) (lf 8191327239711350259754) (lf 132506252353681) (lf 132506252353681)) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 7527082322370501181480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131953274978448) (lf 9150621006130030886998) (lf 131953274978448) (lf 131953274978448)) (lf 52232909840411) (lf 3522875)) (node (node (lf 120409073868947) (lf 1080987067414872108) (lf 120409073868947) (lf 120409073868947)) (node (lf 516155) (lf 7305631306099873546252) (lf 516155) (lf 516155)) (lf 57731273252903) (lf 3473779))) (node (node (node (lf 9739988966106397196292) (lf 15436144742) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517145063557) (lf 8855392018564662329398) (lf 99517145063557) (lf 99517145063557)) (node (lf 8634058124478159274122) (lf 7010528444612839030810) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1657386792661942320)) (node (node (lf 5436088337) (lf 6862963500321660567580) (lf 5436088337) (lf 5436088337)) (node (lf 90067113590792198824411146) (lf 126459138850916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544200348022960848916) (lf 7969876249829001691198) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3260687)) (node (node (lf 6715326495144419672198) (lf 116559507521576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 1080992568462671978) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3490125)) (node (node (lf 87971467575436) (lf 7822257255745224917044) (lf 87971467575436) (lf 87971467575436)) (node (lf 401441) (lf 8781541968785162420236) (lf 401441) (lf 401441)) (lf 62129454243941) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 810740300963545128) (lf 1106053) (lf 1106053)) (node (lf 14966579355) (lf 8043735278220454035508) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 8191210134026410508308) (lf 125907840311429) (lf 125907840311429)) (lf 132506789388457)) (node (node (lf 1155085) (lf 136354475335800) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 119859250413626) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 7969876233336327274528) (lf 6376005711) (lf 6376005711)) (lf 8121147447)) (node (node (lf 1220755) (lf 7896044218846057807900) (lf 1220755) (lf 1220755)) (node (lf 792728653582860428) (lf 8855419052257054507084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122060287959190) (lf 8781587035567761784900) (lf 122060287959190) (lf 122060287959190)) (lf 3162407)) (node (node (lf 88520954929289) (lf 7527082324569524437036) (lf 88520954929289) (lf 88520954929289)) (node (lf 991285) (lf 8781650052977196253192) (lf 991285) (lf 991285)) (lf 123710025179297) (lf 3391845))) (node (node (node (lf 1089541) (lf 819754097288069172) (lf 1089541) (lf 1089541)) (node (lf 1008894837821505688) (lf 1117015864970772532) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127008023044291) (lf 8191093041535610290198) (lf 127008023044291) (lf 127008023044291)) (lf 130857655943338)) (node (node (lf 7527046286980976582794) (lf 7527082313574408159256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 57727112241161) (lf 119860458373196) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 7453340380972290916390) (lf 16040714439) (lf 16040714439)) (lf 7449862207)) (node (node (lf 86321931657349) (lf 1008926173768138780) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288703017) (lf 8855464092651374805076) (lf 3288703017) (lf 3288703017)) (lf 136903762026649) (lf 3309873)) (node (node (lf 50031738724379) (lf 136350985551916) (lf 50031738724379) (lf 50031738724379)) (node (lf 499771) (lf 8781316788803793485836) (lf 499771) (lf 499771)) (lf 1603338648727093284) (lf 3244399))) (node (node (node (lf 13221798021) (lf 12483387450) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 125356540198966) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 7305793441184017317910) (lf 129206509478091) (lf 129206509478091)) (lf 131957436268774)) (node (node (lf 1302663) (lf 136349643374616) (lf 1302663) (lf 1302663)) (node (lf 128104447402121) (lf 15034138710) (lf 128104447402121) (lf 128104447402121)) (node (lf 1080987069898670224) (lf 8781505959779352690736) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3211529)) (node (node (lf 84022336846697872777953286) (lf 8412526037910170271784) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482899) (lf 1053965472737607770) (lf 1482899) (lf 1482899)) (lf 12765570287405265141786) (lf 3178821)) (node (node (lf 8043618171440365453450) (lf 9150620983040286703660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309471) (lf 6494019602851450667020) (lf 105015911309471) (lf 105015911309471)) (lf 108203214782563847118798918) (lf 3408249))) (node (node (node (lf 92919001325701) (lf 16107044871) (lf 92919001325701) (lf 92919001325701)) (node (lf 125905692565637) (lf 8855401025763917086774) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 8781505947684724785178) (lf 42336231399437) (lf 42336231399437)) (lf 132507192074417)) (node (node (lf 11879456909) (lf 98966515908636) (lf 11879456909) (lf 11879456909)) (node (lf 129204227498147) (lf 128658296356966) (lf 129204227498147) (lf 129204227498147)) (node (lf 14497259668) (lf 7674737351848366751806) (lf 14497259668) (lf 14497259668)) (lf 3277077)) (node (node (lf 7896026205551422750854) (lf 128654135607336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 9150639028225121796196) (lf 34638307581975) (lf 34638307581975)) (lf 12913148743045081579550) (lf 3342673)) (node (node (lf 2214846491) (lf 116560312827956) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 6493929535256949604372) (lf 5033730115) (lf 5033730115)) (lf 66528037642341) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 11275427880) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104918) (lf 9150539922645040398388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026932878448541828) (lf 7674737328758622568468) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1117024664621449384)) (node (node (lf 81000833945388945089052676) (lf 1117024657037197323) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981128999046) (lf 131953878499386) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7449731147) (lf 7969885240535582031904) (lf 7449731147) (lf 7449731147)) (lf 7986798679)) (node (node (lf 1220629) (lf 119857237147676) (lf 1220629) (lf 1220629)) (node (lf 96768634421388) (lf 1080987069562355788) (lf 96768634421388) (lf 96768634421388)) (node (lf 1777753) (lf 8781650087062056714310) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 119307817394325) (lf 100067101294636) (lf 119307817394325) (lf 119307817394325)) (node (lf 991273) (lf 6051198665889813790732) (lf 991273) (lf 991273)) (lf 15101272225) (lf 3539301))) (node (node (node (lf 1409392645) (lf 123157383012404) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 9150620987438333214772) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 7231916392896497319958) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129856929895)) (node (node (lf 647185) (lf 8412526029114077249560) (lf 647185) (lf 647185)) (node (lf 2751766537) (lf 128656551526476) (lf 2751766537) (lf 2751766537)) (node (lf 1513254010252525584) (lf 8781505954281794551846) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 210014103650366)) (node (node (lf 117108257235077) (lf 9150611967044938924060) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318390276241) (lf 8855491114249139077204) (lf 97318390276241) (lf 97318390276241)) (lf 9150593986187843240088) (lf 3424565)) (node (node (lf 85232590957989897410068490) (lf 8486457131592242069548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 499765) (lf 7674521151578461880332) (lf 499765) (lf 499765)) (lf 127558718357668) (lf 3375473))) (node (node (node (lf 319495) (lf 13691347020) (lf 319495) (lf 319495)) (node (lf 95119098552483) (lf 136351656640566) (lf 95119098552483) (lf 95119098552483)) (node (lf 120410416439491) (lf 8781541974282720559126) (lf 120410416439491) (lf 120410416439491)) (lf 131407344877774)) (node (node (lf 1187857) (lf 1117015863091724312) (lf 1187857) (lf 1187857)) (node (lf 128104984289417) (lf 15034171482) (lf 128104984289417) (lf 128104984289417)) (node (lf 6107619411) (lf 7674737344151785357360) (lf 6107619411) (lf 6107619411)) (lf 3326217)) (node (node (lf 84023517546408279781031942) (lf 100066832859176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1532067) (lf 9150612001129799385178) (lf 1532067) (lf 1532067)) (lf 122060489179290) (lf 3227975)) (node (node (lf 18143888236557) (lf 7822239241346715402292) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819284126) (lf 7305703363693911605260) (lf 12819284126) (lf 12819284126)) (lf 128108608413863) (lf 3506553))) (node (node (node (lf 756683911430455428) (lf 123158993625164) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412526037914533249156) (lf 1026943872557416502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082829) (lf 7010555469509138186272) (lf 114912724082829) (lf 114912724082829)) (lf 16175145169)) (node (node (lf 14026940553) (lf 1008905283046899740) (lf 14026940553) (lf 14026940553)) (node (lf 1053944578930204810) (lf 136355146301546) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1761367) (lf 8781541996272953114686) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 2214797335) (lf 9150539916047970631720) (lf 2214797335) (lf 2214797335)) (node (lf 12282290327) (lf 9150666053121420951658) (lf 12282290327) (lf 12282290327)) (lf 123710025162959) (lf 3490133)) (node (node (lf 2080595991) (lf 125356405981236) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 7010483405318030360596) (lf 13624713411) (lf 13624713411)) (lf 13282196226605860044900) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p31626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ce032817282e301940b841d38122074a0e8c09103a1075e04881d6887f01a421f444180d2110221dc0690875358e2008d629cbb03fc6ac4e5b8096357a694c0671a51396602280f31b7136ce1068065032236ca72bc22f0d8d1cb63e3872c9cab0194106819702dd381e100805f06ee381a11bc597046d110e03484429bd30abc6f44e198ac216326f4c0e91c3136d61ba871e98730dc41b98c388edb1d443b64d79809235e2381c7e10e051ba6076808d1bd236d4374417b821605ec0ab407f80c601fa6adc0491ab5394e10680dc9ca3092413e46ef81f636e203ec06300f9032637780c89bd3124c6f4407d8a6201f2727c1051c9b12a406e4e4b820a391e25580dc927b24f405046fb85be01fa37bc7b90ded1bb602d80c900b61ba437687e10fa61b5437d806d1c8e055a724c6670981391e151836f053139163ad86d49c430fe47104dc39b8603226d1c3291b45390e2b78d3c9c83041471f47698fc61da271fc09301b911ae04a846a9c7b0acc71dc05b01921ba43f086d500e200146d24e39868603726e2c0c91b8a05623afc0c90dd21bb43f087d30daa1d7c0378007085138de1c083e09c6b14ac20e4e3381ee38c2237c09508dd2a9e6ab84c4954b2a9c3248aa49c63019c06e4e2d840202247164e2f86ee1c7a716c10f06ee37aa70ec0e909363872715c49300b60fe42154e2980b610aa712ce250191389e3b884c09c4b1bb436c80708de71bcc0644e2380b605f40ac4e218c4a114270fc6d90ee9387616486cd80b61b3270dc6e9019136966d2828a9c33060c38f47cb8fd21f2c3474e17879e257270ac683069d384e02d82a9007601b26e6c17d01ce0abc191871e9b63016c01e806e8e3f016c6e687910e3e0a2400780051b61373602d86dd0dfe37326e1cdc3051d3846341834a9c1f0c141a347079b8e1c1a394c7910e513836032821b0a1e05c23b2c7510ec9382e33b834e927b24f406446eb8dd603226aac0c9098a35543744e09849209ea703c10f02ad0bbe1d382ee9c0b022c1774e03841607ca700c7f70e931fa43a446e78e521e443734dff8d661f5c3f487e68da71b4c3bf4dfd8fee1e1e3f487869bf718f42f24df99b8e1c9a3ecc7db0fb11bc637880c88ef71fa43bd4df7842a0f826fac3d507551fce3fa87f31b2537ce0cb80809be312b406e4def8972163238bc0f30e2d1c8e3f087229bdb09142e982908e371f4c38d46d98fa61b626f5c05d019237140af4de981e203223a3c7f50e8d1cce081859d04751c96392873306791b8e3f186e28e631cc419e4d3d8d1e1acc69e87c89bcf378c35e4de59b26378e3598d3d0fe5378669787949b5716cc3478dab0f2937563f187249b87370c38d4dbf80be375249ec6e90fc21b8238bc08f008a02c2367c8f11202095c49e46cb8e2e1c7c36586cf0daa1d8c6df4ddf8dda0322366c0c90dd21bb436586cd0daa1d7c6dfcdbf00e137761fa8ddb819210ac3768dd98fa61d7a6ebc71f0f221d8a6eac2450515374e1fc850b086137460c18da09b9f017407482c50306032437486ed0d961b3436a86fb1b9b01b400181569ab301246ac47338fc61cca6e5c095094e03726e4cdc5019137066e080c89b8f1f4c37d4dc58df6370e3e986ec9b831bbc6b681568e6f1b3c39b4dbf800e10aa37cc7e10df136f602e803b01ce05f46d0c06d0192368436a47098f721c226d6cdad0e2d36ee0ff81569b73018c03e4db78fc21c5a03dc06300f51c163f187048eb71f843ad4db58d961c3411241d5812207526d9c11302dd1bf637e87b90e3936c60ab806d1b5f1be46d6c7e10da936ae3fa87c89b531b3c38f4da78fee1ebe3f487ae9b4b1c7c06486cf0de1076604881d89b47091414441d982320762398c0c90e6236863f086e89b3f019c12482988103018c0404d9d8ff61f1633686d18da21f126cdc6910d7634c669886aa9b33007c019827a9a97012c6a54d97897a12126cac09103b11b4e36987de9b271a4435e4d91845a07ca39ec7e90e79363e10e83dc9b1b14b46c44d8b8d3a1af26c4c14709ed361e116813b03d93596297813b09ed1cfe3598d650e7d1f363e6868e8efb1f6c3be474d8f161e4c3a647858fea1e126c2c101068d360e1da835f05f936063ed873e9aff104c2424d7d88ba121226cc6b90cd61fcc3fa87be89a3134406884d89af7006c018841c9af3018c07e82d900f5354e2008d529aef0254257840108dd35d6089814a9ae70cf438b87e10e6135c606780d10b1935be3b08d6d8f721bf26b5c0d501b200d26b4c5b71acf1acc3cc8d658fb61faa6b1c069095e10ea11ec063020608f26b0c4b901b9162610885888987124c2614d5f81f6018c11ec1a300f908de11e80cf046d35762cc84ab09ad356e03180fd05b201fa6acc06305ba01fa6abc75b1aab1f843b84d53812a12bc2334d518956135c067858c9a8b02541ff8d449a9f12a42c5c06907fa10f22c3c58b01b6161a6a6c4a909ad352e03180ff00fd352603184a90879351e03180ff00f9351623e84a708cd350e254843a9a8309e413380349a7f159c22485510d661e1469ec7f50fc934ee12782fa9a73112431647978fd21e5a69bc30d0d661cb43e387ec9a6b159c22485549a6717846944d318faa34be3fa87f291e70f044794671867219c2696c3cb1a570edc1d44d29849e0a82693c3390619) (ReplayFast.packedGroup 6 0x5da7a4c50d096a110279bc4af1e6d37260fc8dc902b91ff61d982fa8f131e2c3fe87890f66190431486890d713d1e07b80b49e8b0bb43208cca9e8702bc0f94f418b4a16ca6d5c5a51b553cfe3be87f89e7b0f446c54f3b822a074279cc6410d753cde200843c9e6b0cd4799c0af063d108e79584f08837106c00f84229e6303e405a4f2f80a21204796c3ff08393cae3bf87e69e5309541b64f278ef61e5c2d8868d09d1155e2b985569e4b104c27d4f2382d21472317c7cf0f6618ba790c45d0ac13c7e20985c08c5b19043164f1d88ba156a78dc1cb0ab93c663be84ea8ee71d643b94f17828a13ea6ffc5651e2d08a6118822901b932de6ff86aa989b051c1b647d98fb21ec261ccc4d18720dd465b44cf8956133c06e4f1789ba15526fbc3b31bed3c5602f87631bb236a46ef800b05153c4e04780f501b93c462ec87a30de93c3e02880b2985730ac0ff8f0e985730ac614820718e930ae1028201041230aa787c20304023142786c6e30eb93c2e1fc8f0988563c1e722807097b70c9c1998bda9e0b08440818e469e07017428587e11ade057a780c03f00ba0384780817b0dc31be43704f0183c6027277fc03d01d20b240384efd807a10ac77dce4500dd3be602280b2989b30e46264ef7823239522c1c5830ab53bd6109811903a13bce33185c90c99384616d8e109de30dcc0ab4eef868e0d3433b82e48e1f027438782249ddb04741a981d09da303f40258ed09dd73b942ad4ee9840a0ddc0ab4ee78af2156a772c16f02ee143c0d740a181ca010423c80a09dc71aa430241d58ab60752392c30704861c926e1c329048a0e9c1bb8dc29dc312dc2014edf8a06057a76ec76508513b6e6d6828a9db30ddc70386fd05113b5e1598da29dab12a421e4ed3841e0f72768c2df00fd370e6e182f29d9f09047098dad05113b3625b843c9d1f3a3c1464ecb820a385239fc73f06d13b26032821901b93b1e36f8ec58eee1312761c21b02dd3b061ba81569d7f006403f4e4f86520914045805f1bbe1bc438d87291c9d3af633b834a9ca701947294ebb8d8a0d3a75cc547037d3ade1d3820103753ad61ee835907bd3ace10e8d609d6318e432d4eaf81fa36e2756c3f508513aae3c986d500e93aa608981769d4f015c20e4ea5843201946f84ea3844a027c387c6e30e1d3a86024807e9d3f1b540384e9d803636e274dc28b1d33004c2154e978972197274ac3fd08753a4e1b7828e9d230c8c2e586650c993a3e6eb842e9d1b1bf41474e1f9c3e12fa745c3751b753a2623c809e9d0f12a42694e858e8e1f42741c3fd0a1a10ea740c3fd083939fe019841e9cf71e4c37986d50eca39ea73ec24d04f939ee0388007085135ce19185cb0cca35cc145440b85161c6439087590eca1eac205842d0a42180a73cc50b02bd389e3c98e269cef093413d4e7586de0f62739c2451b6e1c8c727c2891c9e0bca738c24d050139be25b858a9cdb36a436e80749b87370c3934e6b87ea10aa734c11302dd399e25b80dc8e4b0c8439282f09ccb0dd4731cda30dfa36ea730c6f91b75397e079807e9c9f0dbc716c3a307b138a61fe841e9c470ff42104e2180921bba70ec36f07bd386e36c80709bdb01b46d78dba9ba7040c2694dcd809236e26e1c71b1b4536f60be8dba9b4b05e403a4d27851e24f66eb842a8ddb019c37648f3810e24f23fac05f1b491fc602f8dc28fdf023470e46cb80c21b2a3f6c1f91b790bbe04582ee8fd7125c26247e9811a38823f2c32f1c591f8e0308dec8fc312746e9417b83f205ea37dc0690df51f6e0348e4e8fa707e471147cd83f237323e3c4951c5101c602d807080db016c036407380b601ca037c05b00dd01d602d8074837702240dd428980be0a22050c08701410bc604582f0837b02240de41bf811206fa216c061085910ae030842a813b021c04e444d811a1132214c061085110c60308430885f0184217428d80be0a32148c05f05210a2e02f828a851f017c147415f80ba057a0acc05d02b1056e02e815a82bb01740ae415780ba055a225c08d0895113e046844e813f021c04f42f381160bca228c08d08a11ef61e188f28f770f0469347b98fb61f323a2c7db0e891e663ed87988f6b1fa43f2472b8fd21caa3d3c7d30f4d1e4e3f08e1a802b1f8400a47678fc21ed23aac7e10ecd04463aa81108e9f1d543a747418eaa1d02397c7550e5d1e2e3c9878a8eff1e4c3bf476f8f261dba3d9c7c70f651e8e3e387a28f371f1c3cd46c98fea1b223d6c7f50f591d463a887bc8f571d443d547838ea21e0a3bbc7510eed1e463c887ba8f531e443d447158f221c523c7c7b90f1d1e063dc87808e231ee438847598fc61d62389c7e30e251ace3f886b28fcf1fbc35947e58fce1aca3e8c7e50d651f3e3f686b28f931fac359468f8fa21a3a37ac7cf0d1d1b263e4868e82231bd408840158d9200526d1c05f1b4536ee087805d1b75350e0348d429a9b03fc6a64d5d82063572233c09508cd02e604780b8816b023c05a4d3380ce34ca14cc067053111a604a846888db025423642a180ce0a8214ec06705390a6e033829a853f019c14f430381260c0a17dc09305f50bf604982fc85ff024c17f4d3b812634ea180c093060110f6034843c82df01940b7417580ca05d20bbc06502ed020e03180828167023c05940b1811e02c205bc08f016d)) (q (ReplayFast.packedGroup 6 0x174c3654e83896a3a0a84ec69b0d711d7e3af8001001a3bea84dc249053942661ba90869e133c24146509782fa408a84ac0e90d9542261fa803d05660dd484486d50eb636dc21580c7051d424e1478dad00d942466d7806e9c130124704508f859a367a846c3f50859422e25986310cb11b2e78486caa113060c039508784820a9c1445085897208742c64fe7848a3f9a841c053029d42062038f6a914723742b488a2a0ff041408085a2a0fb19143208af6a0f703f41a75079872e0e8445a507795ea17f44ba50758bde17dc57d4f6d95ea3db45775073818e031414490718dfa0572837c5cf051a1c743908d6d0eca0574062842ea0db090419782889df303cc77c506b85b60c442dc824b04f941a610b8f3a9a631a4469886b8a0cf0ff46a150658bb63b32831c24f05f9418607d8082a0bf0624073806ca0bb010c2d78408a0b712c42ac858ca0b3116c3194ebb82023aec11d505784320f7a82ac2490541414e17c83188e0f1c1c0df5051864a03c43348d54a09f0144058504d809636e2802c0fd2009412e1df8d3c9fe7174c7f950498aca137427450418fae159426e90409d4700fc75141d38ab2074a823c27b0b8141161b78df6a08735bc21850418ef613a281fc0d9019a120c26986c509a940f6103903b8a16056281cc47d09ee107204fc1e301c2027a751c1e31d4540de1bb87cc83cb033400b81e5090202ca81ac2ed1a59175e32285d6a06719141e88f7aa06303a415783230f26371436a800300d940be12287f49b7f0ca46df4ecf85523b3a816c011086120462b28810848f091c364502b8ec237646b68ddf00120562814c4ff0b1d409e2e0861ea04b16942d85023865e38ba810cb9d03f22e6280fc00d0861407637c8156a0371a4435c501988ba18ca80bc377065e372280ac0af091d364e1e78d929f1307fc7c44f098026001478450138daa1d6c214501189b613a277ec3f51df9403e03480650a31403614886fd02bd402e36084d69a4b173c2e98d24a0130f44628481786b20f72403c2750b81200e401839d072a205a401c8070726200a803c06900ce179a12ec2410eba1d8c3898da90f52097414683890c05401616f8082a0070b4c03d9001803a0a627ffc6db0ec210a4003806e9ffb18c42f14ffb86461fd26dac1831b691b2e365828a9ff3047408b81ec9fef0d641814ff584823fce198828a9fe312fc70dce1b0ee9229e0258080914335ac21e470b8bbe3e42384c8a7072e2282373c0d10cbd1b9624083a787fe119a184c251053102761d38309013a06ec001800f0dcd027638587090e521b94177800501393fbe2a781be8dcf0c843734fed83fe043c0af4feb80ba081c3784fe98ab2354a7f3c32905213f9602a841e9fc708140af4fe1873a0e544ad4fdf83de07cc08a8d949fbb0bac222863a9fb71f3c3d98628944b0e5c5124fd980ca05c401480dc9faf019c14d802b01b93f5634986aa9fa7169c2d84fd1841e38fa271c68d09c616d27e7c45d09193cb62de85bb00ae3cb27e6c63f0b5218a27e5c0af06353f2629a84f68f871e643e14fc7811e024c13a831c9db73b6c0384fc58b4a34f27e1c0950122157a628cc5106ea32ea7e0c57311193efe69786ba9f7b025404986389e8b0f547a24fbb8efe13a27dbc7b50fae36ce34886aa98ef14ac27b4c65812a023c265848a9127169c2d948498bda16f2408c4dd09d518de7db8c651b66212406983d90c6e204c40885691f5a223a408c813077a025404888110e9e0eac0db8561111d20461de86b28c6f035404a80930d861b047d68eb10c6e224c63b88109f7319046884c77836e2232449c095012602446378c7118ee18944494fb7879e21223a5c7b30e951f163e287ce9f6b1f3c3cd85b0909f0f2c4274f0b89363c2a7d9cde30d753e561dd8f949f631f3c368866e979709a418e4bc5811e024442ccbc510b22ffc0f08bca98cb0e3c4264bc5978a3192742c1b71d0a0eaa7d7c4d709153eb604a80910ac13eae0478091045e07ba6d9c08f01223ea46d981f09f53023c04881ee9f4f023c04881f09f4b1ee43fc4f2b8da21f3a78ccf190f912fe679584e8978b2fe40f18bc490b307740ef8ba69093212442e86c310b121261c788489f47093c14d4fa19b623e7e6d781569f3b0924166829a9f37014405a4f9982d213d428b8519096a162a7cbc6490f6a1fdc7bd4f9585da1f443a383a89f27022c19086f09f230924168829a9f1f165c2c7401580be090400a4f8d893e0fe42e984309f17174c2174f89821e37127c3c55d08dd3e16046849d0f253e0e19782091bbd3e06154824104b13dfe09e836c830b06140ae4f7d842a0ecc0e84f7b8d321aea7bcc101041e03727bbc101042203727bac4b708813dce34184a909a932d61888b8f84960bea5c6cb8d171e0acc65a4f7181f6012403d4b8d858e0ab41628b8c9edf17dc57c4f6d8be617c457947f38fe61f527b5c5a70b6911d623a847317513da633686d10fb93bee77d84289ecf2ec40c28b989bfb37f42a94f65820603d45d74f63892a3c1c2174c0986460c9c60447258c4a1c92373c3090dcd3d86029814c8dcf02743738e049ebf17841504f5d8216043c5cd4f5b823a36526e2c05d1b893d66068865a9eaf0c84121830705e13d5625185c908553d4e0688f5185363d3e00e807e9e9b14447a5c2130232) (ReplayFast.packedGroup 6 0x1b048d8c359224b0e5c89251af852e46b62f385e5235712dc21d50b7a16e35fa792c0951e4a12c482d858d1b0708746c14f2586ca3c928d4c3070cd9463e2dd86ad09e945be2f6866c9e4b2ba48c68f248f1327142a8c4df0ae61e242a85155870e237a316ca850c5a29ea87eca7b0ace2992462c39b11893c9678d90fd1aee111479289c7139e0efc8aa846d137600cc00f856722361f3c3e886c70a5a1ecc697878506b2155a8aac4130d8e463c87389c522de272a316c6410c5a468431482eb07921a341da81b10aa9155e31691a105d60f248aa85569e4b111478d8f25078a1f443c28d77070a1b1c8c7835914f629cc88cc4df2231469e1ac83851509469629b86ae9e4b3c6c1ac8f250276468e1c283951189155e1e88a7b0aae29ca792c38514f6159c7928a64a343190431486890d75467e2999112a33b1864357519b86be00d28ccc2571ad1465e57e85f715e146560b7851ca327147c27b51918d020c7a8c6c6c1231945ce1e2825722e5463e2968514a31b1b1489b514d96b6159c5905137a26e28dc89b914ca3170f7c6c15189809a03dc05851878ae62d3249dcb5b0ad224ea8c2ca0d0ace289a4a9c39f12a5460e1e0899aa3030e3c4ed517f8ae62d1a8b9c7c91b021e641b491730b6945f630b85c2a2f7098c2de51798c1216ea8bbc3950e1145d61cb91749fcb13d427b83ff1fc945d636289fca2e7101408f84faa2e324ec2b78b209653129c2598686960b2ca42b38b049b4f19248a18da71ef545be2b9916892632c9c2b48930a2db0e14535516b86820c7a8b4d1431b4e458a7ddcfbb0f39459e26e84db168923ae1e183c111d52afe2b691669323101c55f45ad8b5a34f24acc99112b1459e2b28936a2cb1fdc8b150d587fe43528b1c6490d321ae28b0c4dd17f1457e1c489a2a2bb101c7935153878a454a8adc3c10fcd45662b28a26a2af15942b58b10a2ab06c41da515384ae44828a8c50b1765400e07e9002a29f1ea43b15133a2661e728a6c38506b22a1a8a5c097061d45260b48516a1031924518476f809e02e2317c39713ed11ee20387e70f9218bc3b7879908f60c2c840514784ae0da289fc033003e44fa8a2c5ed0b75450e2d486490c51450612b9080a27f0ffc89ec5c10b76185c13d513b883a170289cd139126215bc58151398ad615b44954a71926615bc58449df93be29c450f49df872e277a892c385150d25564aa8397224944de1cb838f06b2276a89ac397140544ce3bf84f0a263147428a81690a8944be1748ef9063d44b60d8855ca25718242de494f873e253a0e7c1cf0ab944a625384688c1f183c2f15127880212bc2344a71870a29c2892c393131929f61c28a7c92b7256c1c589e8a247086428e51218b4e447e6b385b29fb7169c7ed511d94ae0e3c57a511b812a13d427b83ff026600d2422c8451b351f667e687d91fa944662b98550a22f17dc50251158d3615cc6f351138c261aba888c46f094e123a887c5f715fd3c5e1df83b713d5215620a8f16906f215441b510d8d86219a885c0db02dd442610a83dca20f1a8c3634951873e25423a5c74b075143f601390fca20b13c4274836709c5440e2dd85c104da1872880c69d07a21aea4efc38f13bd27861c789e0a1ff089c06e50fd81b211ba45fc3a1117d23d61df88f492030f0c48050f1877e43c2864c3bf219143ee29885149fab17cc7ea50f98c8a17cc6cd50f7880a17024f2c38f13c943d61c789e2a1e717dc33650f187862412877c4b30cb543b630585e2a1d716942f78fb4a1d3186413685c2a1cf182c2dd50e58f5e1f0433550e38d32191435c50dfa1be2cfa870c3591a51437e3228b3892cf0e4c1c28966a1bb19043248af8a1b70cbc6da50d98c8219245b54b3b8c82192459d48458c82211286bc573169125564aa839f146d435602b8420a1a70e5c57a50d181e2389a4c8c393072e2642867c5bb0cfe123a520c3cf0d7525664ac8a4090ab0e5c1c288548fbf1dfc3ef8db2a0fb41f457e50cd887617aa865c6411b3543261e18902a18f1ecc3fd86baa18b105c861c2770b814306306834e96f30e5c5bc47b18f721ec285fc6451ef542f610580dc96e30e5c5b850bb96e20e245414dc980ba372285cc51f0d5d42de33f85baa16b24a42fb8926a1671a042de50b18fae1aaa857c253060542b608e8034a1570efc1e188fa97ff0efc1e188f697fb093c1814a4397fa0f945ff49e793ce0e3c5214a3d9c021aea459c8c1071e22ca422c649147918be2d3862e906f21141c7883691eb0f0c1db88f492b30e7c4ac4fff93b60e3c5034ff181d63fc204ec32501391c3e070870e9dcb086c7724ea381c23a8a2ebc6990bad3fbe0758ffe9b6b0acc6da4f8380be3e0a7b1c0eb1ec53e662978f989e07081c7814ef389463bca76cc32f1db135ce1588d729bd30c8c6f44fe184063fba7c5c3a11fc13b7e1038ede9f0300ec7c04f6f89463e2a744c5f11edd03960728e889ee704147b94f8f84223e3a708c1051c213bc61028ef08aaf137c2ab42ef86560bba3f5c0ef0fd51fa624d87e88fc70cb43f147e180c21f82704c2cf1c1141ae02b906aa153068c830505b842e416a0e9c21703a5027e01f809e9c6f086471b50a78bde3d02852c21d07bd05ee02e817a8df703f437d500f8a5a403a72fc0451cbd428e0278280a14311a41ff84faa13f))) (q (q (ReplayFast.packedGroup 6 0x28c419c83d106923e5a4e6cad70a4623424e5c0d10b1d0e1e89b81cb070e3c6c6c1835f06c2158425884690b1e007c1ff91c5029a14cc3578619208d262e06d84d2931311146cb498586720f047d8446b896211aa4b3c2710b7d251e2078d40912b11142028484910b22141a99136910b221430a860b0bda0cdc1c38353146628644cd9183146a42048ac889186721f12442c88506a61b0419b883909c922363c28552910b221419b835313e922161c3833706a611c48ab8a33144e460c3e88d2f0f0a1eb469c86c114690cde1b2833690cf471402881f08c1f1ea430145498c82440219dc3390cd90cde19d83bf0c1e44dc57486c1066e15243da87e70fa21fdc3c587ad10ce0e1c8df486790ce19041ac8c7d1a724752433c6c1234d15261c391bf22ad12062b58b1e866f44dc2f686190c16436424087b50fce1f443e087f70f161eb42a48f1b0ae2458c5b5898913960cdc3364549a1b215243368339137634e44e3454996b22c7c5b58449228512061c391370c16436456485ed22ae3c6c2b8856b13762c7c58d83391b3a458a19dc3bf226e0cec44686c10f6a1fdc2408f1b0ae2219c1ac916309ca222c30586b90d3a2a02240d1370d82183c24084e506b2035c1ef91b28903152489b860f077e0cec44686c10f6a1f0444287c90efa1acc39787f70c32182c73b90d90b82261420284dd09de46cc08f83c903e23dec24089cb16ae2daa442c6c1070e22144de8b3309ca222c19c916e911b1b044e6889116de0ce427285ed0c161ed45b486b58f82188e322866c867744dc3078ae90c461b0443384e50d6a222c19d44e58b76105c6a88d3e86771b041ac88670c3235444b3834906720cec4a343498d82182c32b86190692473c272856119ba116420b887e91171b0432090d9112a182c87384171a7d1ad62b2888d0a92222c4c28d3e8c470e1c1ac916c8c1f072c0d89137070e0efc4c591570f6a1f9c3e887f70f161eb4574860f06b20efc3c487e70f161ed43fb84dd1bfe34d42a98c7d0d6a188a307cb27160634d42248d390d1a137c8a18b330c522c94597863d0c1e45e489584371d4d262e1df81cb226e1b048e891cd13161ed43fb8a830c820d648e991d5a20229ea8e9c641077e1f9c3c586b30e5e1ed43fb87c1036237fc222910113462d5e19c91d295070efc0e587e70f161ed43fb81b116b213746ff8359150a1a7488086238c46412a4c5c6c103960efc0d88b57139a2dbc26e83390f6a1acc3f387c10e5e1e2c2aa844523a618f43228b6907260e1430585e513160a5454151d38cde19b425e85ed091616f404b8255061d47468e6856523a1261630c8393130947460e58adea39f186430586ad0692195c67551cd870e2b228e5c7b50fee1ae28e4c4b108d1471e08f81eca37f3cb42b05157a2ae46fa8e2c1ed03e203d405a51c389ba34d28e0c01d006610728dfcb030ace2c9a8dec68b17f146ee30b82730b8534fe69f85baa373103c2e051b7877e0f044ce494b871e0e7c4a54549803e02ac20b8548a3670ed41af82fca36341e4503839511ad23661c288d8a3430e4c45848b3961622ca8cdc39312f5360e0698d828fe71fcc6d94faf8962163a6a8c08f012a032c06a8fae804302440108d50a2172b248858aeca31f07b47a581a8a217148456b50b7882e34fe207887e8aa3135c242438786a6442c69f841108320e1c2a8900f107621fa2a8d10b082634fc36090b7070e15428c6c13b22d314dc27b4d3f86a6442c69f90b79e36072c2b084b1118934fe1c38d3f1aca42da69fd10b08260e1c69f4d878276361c7cd81f09a7f289c5108a0d1466460c26f85731a7d452e2d4863f0c5527a6460838d13d145161e08994a27b452c24751118cb6178a885d18f0d8e13ec0a3814506be44f285bd0b7146d15465138a21141a28cc8c28a350892154285bc3a111793ea610781ec9e4b28142fe894c9aff0d4c8c64d51876a024c43f4c798196034c11d8fa896e735dc2358b71a2161472585c397070a0e5446348df83da07c407a823a91b30e4c4b44549a22212321c3c5491e36072c2b084b11f5a360c2c788c5236a35941c348c5882622061ff8468870f0d6444088df070e2a1a440c389118915262a4888123621064208858710ce14b427b813306be00d46b580d30b19220646c85490b0e46d4792888115be46cc8db8b73078a274246cc5490b0e46d45b84881882635fc85b8d5090ff0d848cd45498a922b7a3c4c38514f515262a483c5136115262a4841315d246dc8d991a70c8223643e787d10f6634bc3c28d39164221fc44087891615236632084130ace453443f888111b21e2620c84110a5a13dc099919a8a932ba48db91b31e4a15245b986b1078a273c4e889bb236a11243c44b7396e6190463c87cf0fa21ecc69787851a722c848da8b0b961642762b9909c9a7319042248d39234218a417583c90d1a0ed40d88d3498fb44045324c798c82159c8a691b511b32c2c2b98b0b0d361ae43fd86d113760ce433685ed072a469446c4b73963e2dcc2248567236a1f445a58785223115261df8d7f091a03e42a584bd22d219048dc85490f9e1b448a2866a8a9712b426b45498a9234842a58c788a9315242a68c7ca2d32dcc8da90e71696195c86c8b6b0ae645a48b187f70f6a153463e91b983ce13ea8dbd1b3220d46d629684f4a367) (ReplayFast.packedGroup 6 0x46821cec39d07160e34458439d918e0e744b448a987420e3c1cf88a892ff25fc1c98a1e94970f441e78a4a962b2e3416582c7056a2e2a587c0d101b608ea4c3c22d21fd25f60f882771ec1256e10881ec84ef07bc0cf81f084530ed431c8095096608a42dd85bd07fe015c136827504ca09dc327829b0d82256c233867b063625f4051803501ba07242ae82111ff125f65a1861492b719ec7e54277845216f4132826d0b76015c31c83ff0966025413b895b11b125ae69786be92b7401c01a81171ff204740f8855d04223c4a46cc96b0c7109de1ff84b3012a119c3728fcb069e033408080351e8604540f742298c7212cc11483190cee256a114c2290b7209dc87391790d8d09de31c84b30ce61972118c3cf217d08a631c84b3012a0ed4362895b04da099413b823111b216ec1ff846712fa401c114497d8d8a25ae259865c91b318e425986c512b60ed4136823111b209dc13286c3012a19742ee85db16862c3c58a8b2716160e5c1df8393130e25ac4be8983079e159c88a4b0f812a2c3a593c275164e281a5a1c06501ae2cae1ee8382964f09b413a839f12992c3e2328229845200d458781c9014607ba58ac22901ba028c7ef4b0f81ba07142be855c961716040b6851c846302bc7e5845d069e033c1188fde92b70c742de83190146430432e48d98d8609b413a8615929623621dac2f90c2a072c2ae83b5043a3ad230acb0f05f218d431c84b308ce2c2c1ff85c10b7609b413a835912b6185446c495b92b60be431a863909662c3c23383ff0d8e439c32e495b85f218d431c84b3161e119c1ff83590b8209d41368b0b0d86236646c895a961f0be431c80950c6a02bc8628fcb08b60c7433d826d04ca0d3c0668101006a071c0f74b0b85f218d431c84b308ce0ffc2e0826d04ea0d644a5c39712952c261e29198932b0e5c4ca4b07872e2812581c6c3136d2a1e3618ad2950b2b4c46b852315b928561cb8a1495072b1c2908ad494fb281c53dc38514bd29ce28c8ec30a2929ae7a581ec91671a8c1d088b294cb1a645a748c19f162302531c0cf07bd28be2d38628945b17ec2fb8978944f11245874a0d89ba136c5a149e98aca15ac53149e38aca15ac58a49e1872e276a4e7c3e51115271e1cb8a1c911b2cac2b38b06911719047b48db290ab101c561483f911a1f42364c79f061d1a960688590898f0f446f190be87130e242b2856716110e26596856b16310d862038ab6866f133426380dc828b051419b8ae486bf1ed48b24145828a0d4c1ac835f217628ca1afc35f06b20514892435f938e05141a98a37071227442d38359150e225c44c836106be45cc352914d10aa00d420684fb02764552352c83f0713222c1ac89cf1606457c352838914d6159453d46a58b4e095c1e2838922a61f3c3e887c914d61a943cd86c91b02138c8a349cf9116271e1ac835321e920fe41f8a8288d711ac5b9483f9aca31e41ac8f1b039620fa4e2c0b503dd26f614985e69377103427d4985823e26124d1cb0b13d1261620284fc917b0984137803491170514576483f8b0a462a3dcc397145d1eb61cb89e08f1729f4516478981e2199c19387308aaf06c48e3452d880e2b02243c4071571051619b814515c911ee7df87be828b2ba41a981450aae2c0c350847b0a5a271c4dd84490ace3f6c32084868a5b3594296918506b2468a296d1b5080a1f443e786c11a5e1e143d6879b1ed6095c5138a0d1a7228d223dc6a122ae1f4469787850f5a11ec4e389bb1a72121e36089ce88f71a848ab87cf0f362b24243847b1571121e5139141162105164d881450d822baa0a2c3530aae2c0c2438d650a5a31e40a244878f121a841ac84870aca222a243c7d11a5e2dac243478986b21e22243c4870c823f6a39dc5a709b61b243ca873b1ed6139c1b4462d8d36137c2b98dfd0d79155e1ac8b0306a61a842ab862d0f122d5c3e883850f0a29945398449223118b651389e3144246141e891148aaf0d4c581862d06b2155a350c3bf2305155e36085a70aae1ac43c589c7138a273c4d1864109be440435087f88f172a1419c87890c821e2c12b87b92202427453947b98b4e1fdc3fd87970e561ebc3688f6b061e18a4593866e8f17278c88087fb0da20e3433688bd0bda46922abc5a70aae266c4e387b91389155e1e08a8522b61f443c58d2f0f5a31f42ab47b98d36137c825462d8d820d4c58185a70f720f041ac888b150a26148ad87d1107e1e2c69787ad04ae121c1c2862c8f7326f41ac87b88f131e245134c7d890e2dae12b854913c52da62b98f3c96af0e1487e4a85950a0e1451a47b99336271c4d189c5077e15943dc4985a2b215943c4488ba2da2862055c0ab03e520fe51389e31442460c50c87b989ba20fa1c3c23b070d1a8635087b88e5f3784449447b889211ea0a2d1b5028a13da243c44506720f04359872f061e025c3dd87cf0f363dac3128405090e26120a2d00f028a222a593c097080a11142434b25a18e2c7e2d3862a9607072c5418fad1e3616141ac918a9507072c78d85611b063eba540cd671fa51e7e397879e9117103443f4487897a121a442c0691ccd21061df9144907f1a8469e44e58a2e146425a858c870f07b40f7804d02990d262dd805704f50cde8e6888503960cdc1a991371466266c41f88410d8228d41c384e511160d6430589e32306)) (q (ReplayFast.packedGroup 6 0x403c27d85b9162a20ac1c7881a826307940e3917904f21b143bc86bd081e04c40a2835106260e723bcc1e5038e09e436291790ef2103c098814506a20c4c4544779838e09e435ed12b22f2015c304841d005a009c3bc4313a2f2103c89580570c12251c80390ba82631824327813100ce179213cd12b0c120d220e3c1e51c2e1b144b281c706261af40a28b8d128e225c13c8f3d21750c4e4b28e1706261af61a8839c8627071c4b281e51c2e1b140a2813906a236445c690b31f4e34fc44b827915660c4c2ad845f01b90c4e5258b210ae21af44db87f704cf0f043da41c79c2e07943628965038e35041a889470739071e70b8313166a3cb43398635038e170413382fa92cb385c362835112c93cf620790ce928f04e46c88b8d1f4e3a841ab81ab219e01944a34d418a8a2e341ab835312fe11748254131a2563ef479e81311a810c36176830c93270edc4c950ff8af215724f7c13b1f9127b64f7856b13d943f60a38fa709f625c620c8970a1b3104427d50c78c9e18d2860cb8f08cd42ee85d8fad156542ee2a290b386ae412a79ec6090c9e18d469d85e4838f071c20e83ff166b25fc79e41c784f2071a590cb350ad62c8284ec6e70d0d3da604a8f68a103136c56a4d9182723642825c1391a69071e02a836c8263071c09881f09fbf156c594cb291fbd411e1e783aaa07f15c42ae5031881e16ea807c0cd068d3fe60e4855c9fbf44fc2344fcb8d0219ec79686329f7f39dc52f838b12f5262e067898a9f63084c0b84faf838607aa7c5c0d1068d039602080e496a3092c1804349849a0d225a2c213023205ba513cb45144e2d427b4c3ff00693cfe2c382171b2a04642724f3d918e3c4e00e803322753bae0ac80090f25119e31a86390ca244fc2334b278c4a0bc2132c14709f507960f2835304ca079235ec6bd1b162c9a0f2c6c503c91a9606786a49d870e244b5c96b1bcd299634d8a6492d70f3c55041e59c2e07942e0808f12d60d440278ab312ca225a460c94d1181369e7d78560951b12d421e498d8a163e224bfc6390496231a4b5c96b03ca45e472f80330062007c2e085bb04f625fc33f86731d86369c05a80cf01ea0d444b2839d149604e40d28eeb088a2a341c5898c9b4f11642424a8d951a369c5454ec388ca18ca4bfc96b03ca25fc2e04e77871e29524bfc0330062007c4bf827b1cee02940138e5f011e0d444b2839d0272037411381ed042606924b2c39f071e259273bc4c908a612124bfc27b016a033c6ca836b238925be019845b118d25ae0f288071c2d25560e48955239215824aac55b0aba11a40e48d6a8b0b16140e2855c9293193c31941e583ca0c4e1a9826586b218520f2c6c504ca0c140f2860900a20c4c028808f200e1de61a88ab306120ff42f343139cee44aa132c31304ca25141cf89b684cb0794304912b00a2023c13287790822401c099477983ca18248958315015e099413a8051080a3cbc20e8d7b07fa3c5c3bc910b0d7e156c8ab896f073e2b4c8b08ae28ef314642f3837f06c50c4e0f2912b00a2023c189841308221de47cd80cd049a2acc13d4779862610440f2912b00a2023c13a895486270794304900722560144047831304ce0d4414c8dff0bcd0c4e0f2912b00a239dc0f2912b0a76182480385450a3e0144202808f015e028c132841d07fa178c2f3863d0ca60a6406e8dfd042e089c2b8858503da455c08f831312fe2a8427883cf12d61de2189c95120363cfc27841e58d8a0c4c0f283051c2e16f413389491cbe0a6c58a89729d4f0f3c5224e17929a466c5034e0187fa22826ffc3fd156536761e88e1692a30e5c4a84b4380660a6a4a1c0cf07b907960f28943129303dc1a349438626079472f89430b7a099c14d8b151289250e0288e5f0b7a09ec1248b1512860e5c4a448c785f618e2189c5b906260d445c688c692e3104455949558c2a23162a1880386b636722a1c06716850c4e36289548453156c6ca41e583ca0c4c2dc83150a863cbc1148b29118908a611486348a87079418a85b90626099413a80a3015e014472f808f0c721b1430a8dff12e210442a188030d0e40fc6ce4803853638022a1c543100604ca700c65f01b635ac595c161165525c6202910b0d7e156c8ab829b162a25be78b896f22c225c26ffc61500a2023c6f18dfd082235944018d9c9bfb10741fe91309bc7365c34384b90cbd36761ae80349b2f12ac2694d838cbe1a1a558cac90a4e234235fc5870ac207142c784b909561a1a35cc6b90d7e1a641e78ab092b7017c8184953872e254a46fc95b11bd07960f290b3063107960f290ae9a7b0f3c1db86bd1c020eb2559c35706aa00d2279cab30c922ac20f2c0511a7a18cc31a86c507fe3e8c17b81e501b635ac1ee84f3161e3fe2279c3570c2a05841c141e59e5e028c0288e5f011e1b9427981e5189a200a0f2c0d700ca3cbc372813b1aca163c2ae81e5034913ce06e911b038a13cc4ad855c9a7f071411381ec9a7b19cc2de41c1838204ac11381ea826700d409984f69a730e5c4fe494d873e0e5c4a64d3583e607c41138d949a5702bc2454cdd87420e3c4614c7d82d20e0a5c6c13906d92dce2a28f230a7528f61e783b7147a0eb25b5c9fd14f70e5c53d4b57845e168a593c6991515287e1f283e7190925a61e78d2a8ebf01843af48c791520e72460c8c11f16) (ReplayFast.packedGroup 6 0x5d40b980cf1d39365e2578401088536462e58ff50e421eac300425d8b9e09742154d839e2a10ac6a0c00d00261fd24eec38f072e277269fc169035934f60a0836c99d3323c4014ccf80ae0a02647c4370bcd13ae26d85210fbe13aa4c4ccb70d12447a3e1c66b0f8616c23fdc7a30ff51f664c487d898f718342de4c2b88ca156a5f9d0bf1bc2429a5b9c3bd0f6923ae2d3879b0f6623ac2d94b5ba1ca18a23a6c0571ed1154e3a6855296530c8c84a4a8b95160e1451f4abf81e23922554c05b1c492996361900a9467177c2c54a1f84f60d4c17d49ed859e367a4d1c47320b9266e1ba8ed692ff1284756497d892a1414756496b81fe018c10e8e4692cb126c1fc842883a704640e946e1840e39e204fc09f0dc205ea4aac0ff0b26365a4a4c6310cb5251e0748070927b128c12086509263188432c40158076005474f48eb963e09541758318918b094c7fb48a98bc20a6a44cc35104fd225e1ba8de8907b02bc2464837957e24c23bcc3bf11d51d4e282906e8e57017c80b425d8582097235fc05d1b811af61948e728d0b0174815467b86e241b2328c5d3127a3fca272c71d0db601b4002828a87e305f47f78d6d0fa600440018efa870f02247c4430f80aa10720f2c1031be1072612a85b683832fe420285ba82d7014402a81ea8263036c32d40178262185c00b802184e216f200bc131002e0084057826d22d5008636280208267023c04a848c813b05ac28c8a8d0a2d00868d880170262185c3288021026604c430b809d0b750646048809501a638647e1409d802e0084098861722f6070418085bd0392023c04a848b01aa034c04880950ac216341ee808f0052076c4be8d3503de1a140c88c2b013a442c8a48b6a813b0354069858d07ba023c048809d1f8207948a4883d072e22220f2c38711310726098801703ca185c8bd840f006a04ac0e48131002e079430b917b081e00d409585bd04aa008433d81f103da025c187853b2216200c2c383db070e0e745258d08861f089c110803502c613944018e5b061e261c21c86530bc50c3e1c391b713a2292c187833505420b9a187c3f10ea61cac187467b8262005c0f2861722f6103c85641c98392158479781f08383005c09886170382194620985ba83cb105c8dd41c18262005c010861722f616ec2de841712fe3cbc23e8457026602547b481c101ba261c1a281e48043005c09886170b76105c2078021216e0d6441b402181a63ad401040178262185c00b846784da16f200bc6c5002d0c4e14a91ac81e703cc05a41338a8620da00bc1310c2e005c09981450626150c69f84671056200a233c4110b750c4e09886170b76005c09886170ef204ec86c88371a7e45ec5b941c38c2e16f2099c131002e34fc30b85bb0822070c7d68133045b0d644624133802e04c40e18fad0c2e16ec20885bd1a7e45ec41b8779026621fc01a813b1aca25fc7fc81c908c63e3c2c781eb019e02d20e1c6170b7610442de8d3f2182119c049887f00c6019c06c82e7074e19ec31940178262185c8bd801722f2255479689490d8a35ec0a28362829b287c071ccd307de323a00bc6c50262185c6c185bd22f608b400b8145029a2d6c35e81c30a86038c5948fdf0d7e05a4189851909770ff42dd40e3838604c430b8017029a360c5ad81450b7a1af411684bb1a72194204ecbf3199e33a463d8d0901c6027225dd14902d23cfc272822703dd0e1e89290f4829b04c430b8017028a360c1a280b5038616ec2a18d7b083a00b425d814d070e22a225dc1310c2e08b400b8145068a070c2a185bb1b06107401685bd05b2225c1c3c1310c2e070c00b8145045a0d142a185bb1af645ec6c18f69083a00b41fe83870976156c2b88f1704f23504532896a8977161c33d86850975225e06e898702ca06b2328d1b7073a29947614387912e44c428c8f3f02d205b41c341c38262185c00b814522f616ec6bd8362802f360c098861712ca16ec7968017083a18cc31c802d0ca23f2c1ac8d2905ce070c3bcc8b31345070e03c80b509a6070a116c1310c2e16ec6c881310c2e251c6c18b5b0a8a09dc0d8853b0a3e101420e83fd1ba63c8c3bc8571045a07cc08f8145133646dc59087d10f921d1c3be904709e22aa24cdc691072e378c4f68d3d13360bb45194de38d4235066a08de49ba704c430b8d7b1b2205148bd8362928f04c430b85bb026236440a28d830c2e45ec6bd841d07fa16f4166894706c527861c789e09b2315146c181310c2e25942dd8f2d002e10743198639005a19447e590e1130e0b9c01380791f363ebc06e4d838262185c13985bc9a830e5c1e789ea9a7f10648dd4b73905642b46c34b5b816a3cc484e4b358d22299258ac4dd09dd009e0d082e6802f005c013841c8ef3378c6fe46bd8d7a1de24b2cf2d1669255630b912b052a179c1398e80928f151429d8b731b1e31f2454c0dd1c0607c244bc55b0ac2160c10b80dc84f32b242b58ab88387261c0f781c301ba079603c8106826307940988e1704ea09e2415cfa7027631e240dc20b1b291de60f981ef022a3d8235ecb0f1ba6360a0a6c055029918261ae8d94873b461c5ad43139f5a255401a4279a32216f20e3c303063904c609881c722f244ac3048411083209e40a38fa7200e2aca13cc615118209ec6b291ae838f04c470b814706da0d4487e909b00c6)))) (q (q (q (ReplayFast.packedGroup 6 0x18842344e1b975e17141918df9010a01ac19a8e3b092a126424b8bab176e2ecc0348d91173a041c7598ba7206e2e642898d629bf300040058eda9b23171410884b500d217842ed8ba1176a0c8c15880851e0a03745d780fb170237946c88bac9bcb02342498e3a9b2312d410880690bb62ed404280dd01f62e042f08ba11ac6144c44bc897173134b61f28ba684432e647b38e2e83a708840fc81f717322e6c0f981d2999340a47b74c6f858e172433380f1092a31bc553842a998f2a9c2174c6f8cce03c424a8c6f0eea1312637c3f51752004c0038667064e03c4637833d060a172424a86d90e361e9c038828b0c022e045d085ab0096330c5cf83071746418c3108ef30ece1dc42624cc3859e3942637c66701e21ce624a8ec50e7131b65d283270cce125415180f118ca2ed46368c710e6e0cf418283e507de2e9c5ce820f18dd31c63b186dd1eaa001c0384c6f9e7e2e8412485c90f52180430285ab07423bf41ee8ba906a6333a636cba518ca01ac1744c65864e03c41518f3f1742199c24a82d1173e00ec61dcec700e1308e15182d705ba2e8449e8b9e97b30fbc5d24bd78b26163a5e5cd5b17870a9c5cf4ab187de2e72524cb9f224a3642509c0fb032e36e400d8e550a262ecc35b88e786fa2e9a46dc5d307ea128c21848b78d6e2eca456c49901d60b143338ec700e9028e05181f291072ac4576485190a20e541d08a1290f30d0487043d187a20f3c524487390e60a7a177c2ef1bf23fb2439d05505d121860b381aa82db05b428b48538bc23dd2428c8db072e22da427c84d184611dc5d7484d88f211cc5d6483b864a2aa2417c0eb1c3617f240ec17d02b9206625b88a90bc200cc221481583f214140ae480d892a1312405c10b0d7d1f8e1cb89568c6f0dbc3f1414f80aa053a2fec473098517ee025807e8beb3e8c7ce831c8be312943f6458d9b8a1a142a6c011085108ae11585a2844722b411188e68a7316340c880dc889304740e8444787a23a9a1e6c3c3076e24521ddc5390a66161a186cf2d0835021689d83cd089202141cf8822810b111c042830d079a0c141dd913b003200ac895827b06a60e7c40e43bb879a111c89d8bd9073e0eec1d180d3012a024c048914105da0f741e78cc918de15342a78de4888f44ec18683cd0be2111c40a45f1873e44ea224d13b0bea0f3440f44479f8e0f661cb8818879b0c342f6802122890c368a28353061a02145ec80930be220c46328857218e0eec43a87d105da1d1c696835110990c3689d830d0bf621cc40f885b10750f2e0a38fa6861b44ec186839710850c3689d8351071e2142042cbcb1f7a21d443c8bd9010a0f341e588310bda0ce41e091450f9e2f0c396830d04aa16f21e6c56510c10f2e89d85ed10f217f4233881e810b44ec8a3913f17b2202c0bc80d30196025404883531f8e05041a8834d07b218dc1e68bc31f4e02144d5882f101a11241e581b718e1021604a809305da0214441885308920f2c664409982723e9a042c2ed012a023c042809301220ce404c884f19850f367de887481330bb46638c6d18762f5c661844703fe043c04c83cd07961afa8a6c27118f5451e1cb883a8be317c44364bd99f5a218a5e5d13b10f217dc43641c189b607025e1c35310ad026e176809a90b7023c0498bca8137025404780930122026c5ec8bc3089206dc42d514590e620ea632c56710be319443551419f7a209289fc413026521ce1cb913a901744ec1d0880a8be344ec2f88872832303540c8513b90fa1b0c435513790160e5441d4c63869e0c6a423cbc903c2318a416c847105944c606983d8a24b2e7c2d78ba8908f0e4c4234ebf81963afa88dc5c50855446614a85e6a20309a45c650fd8062391e2b08e470ab543d622a857b0ab5430e20c90c2a0a70be482990e5863a03dc05950e184d20c6286cc5f30f89433e2f58d630c65430672f81a4a177101c7e945898ab2162285bc24105520a32859c47f01f2129c26a48b58a4e22d2856c6d500d9427e72280728eaf1d6c3ab448389063c3a84ec2a105c13ed62d28fb4a137149c46a85f711a5425656585f715a141be0b7802f054141a621c851aa0bb1a741ea83bd1f651cbe3978f38a0970cfc18f48eb866a23aa3ddc5eb06f60c223cfc2ed11261e7c3dd502b8a1a358a80bc4f7201f1584834855a861b0eec1864e7f803a39fa805c2750b79401e20984f49eef12e47bb44fd82d21462079c53509f9011602280f29fef31dc2958fef80aa13d21d4c3d507513f7e0b481aa9f9719dc84544d98bde191434c84d8969f0dc47e048e381260792291cb4f11c6148c59e4fc1865e0a3a7d8c28f1bae42327d7c5cf065e349a7b0c2cf04920e0414c4f3f8946427a54bc2ed1522112454b4c67895211025fdc29505c52f1e2b687b483bb2f1c0f081dd17992f1e5e381e318cd077e5fd81df18013bee2518efa9e7b2ea45d08bab1e47128c1208efb87ea194276bc62510e939ce01d8e729d870b2403a4eb5807601ba74fc2af09c93a0612982fa9cf3177414d4e73857601b2724c6970d2a2942440c4a71101380e00d8e029c8f085c0e84e258932128c5f64e038062107a6e1cba717322e6c5d08dc3174537f607f808284ff01242dd827e9bd303bc1124de39caa378600d8df29ba7093c14c411982323ec26bac0471ae9370607d823a82e7) (ReplayFast.packedGroup 6 0x18f43b9878117322a9c5d2895702f22b645d082d70ee618f43c08b99154e2e944ab817915b22e8425180fb0bf62ea475687611bb235b43ba884d06de3bca426c06302b605747ae81f5040a081c0488ba7176625ac06e8baf0962213455f4ad9864e128c76d85d306ea0a3c38e87211ada1d94816815a954f1dcc2518ed117523ab43b087631bb235b46d48775154e05e456c8ba10662174c1ba8291001e056a56cced117520b7c07d8ad906de3cb256cc0fb1fda05745cd81f50176081c0488e31176612c4255907b175a2ebc33085fc954f0b7c830495781f641345d483f512ae351c03d8c23175d255e07d904d17521dcc0248b9f12ae2e8416b8082934718847ab8ba292af0a9446d85d30ec636a47fa4781976e1dcc07d8197209a2ea43c08baf1cba351c5cf808300360b7c16b8e55174a2e84604836f11b6375c8434781832e1e04457d00517491e0e7188ba117963cf23c0cbb709461dcc07d8197209a2ea41fa84291bb21dd433380f109891dce07d84ff0ee62e640cb8781209a0fd45d4478181f608340cb81710036351c03d8baf18460b7c5d2460f87f2126c4b2842b09fe17fc5db85d317420b5c8548bb10a0a2e6410681971bc205c22ffc4ff0bfe1dcc5cc820d0c1d1dce27f85050a162ec45d981a31cb6165c27d853c8c1f03ec81745ff89fe036c25c8bb30a02142c5d88b99034605c400d8d5e87370fd424a80850a4609745d280f10cd20e6c21485ff09662eb42fe8773134517fe07d80631ca603745cc821122a10e6e2d7804307ea1d743ac89a3175a1d9436f87630f5214a45c0852304ba12cc5d2866907361802294c0eb00e10e6e2e78ba100ce1d9436f8dd9010a125403080f11dfe40a45c080fb01ba07d41078ddf064a2e9a12ec4271762396c5d483f5034617b407d84951af22e7c8928043058209745d082d3200601ec1a8801d053617142df842b12ae22bc3b1839b0c1d148e2138bb11cb62ea41fa81a3176e31bc3318ba51af214a45cf442781f6018c2138ba907ea2a9c2ff8ba500922e7c2918bb70cc614a61608f8a8a4744945cf8ba907ea109428f85ed010a12547bb8bb30a0210a43ae875913462eb42598e530b7e146c56c4427810a03ec031849500c2012c2ff800d07f22eb4291878109663f642138e5301ba2e640fa820f174e41445d28e8f0e021aa40c387830a513f6607d8495085e13fc28290631731148e025851f0bda12542128bb718de17245d286a91fb210bc27f85051732065c6f986af05a613dc2f485229fb331bc5d286630b9217fc00880fb0ec21d8c6b687a91dc60a8c15a82c100f637cc5d08b9f02f22e64847850506de056a2ffcfd9176e31bc2e48f550cc62e943b187a91dc61aa415182b5058217fc5d08b9f0b56423c82bc24911313f6607d84950f0210a427f85050a022e645d9820d032e12e47ec4781810a12543b08dd91ada1dd43c08e8f215a2e92747c0fb00c63ddc7bc80dd1ca62ecc5d3820b17323d741b986e08f0337643ba87631b521d843c080fb092a12e45d98501215a2e94354852902f2061c6bc807b17322e7c15182d31742173c33d82411d1e2e9c1b79056a15b03c433484c4954f31bc5db866901e22a9c25c84b317662eb428085fd1aae2592553c66901e2125455380fb092a25f47568b9909fe418e106902f832e3f62632cbb11cb62ea2611cc2318ca2e02814c5c5011a2eb40458ba318de2edc800c4b30c62197a7c5c5c9224a3d548a786009e5b0b4c779d00100fd3a9e16580728fe305fc6dd43d38f6e2e8c04983d317020fbc5d280fd1d4e2e6c04487f10fea0dd41208b99173e3b2416c83111f153a9e3db8ba3076644223dbc08b205d0f4e02f81890f6e0f4c045808906de2e8c6b9cdf717351ede3c987f50daa001482f4575811602345d18bad094e38fa1e9c28f0fe236dc00090ac83a739745da866500923b6c2e984a303a603b45ce823d17621aa430287a50eb636dc6b941d39cba2ed433283310946174c76d8ea70f6e193431080ff00c60cd46c181f507a62e9c2ba82fd1766194425583f91c7e074c5d64edb85620a941578bb5173e2e046648e5d175d3a9e2e984a31bb21c6c6b9c42b00263fca664cc6f176a22045c08d5901f62ac2440c0f106620abc79f41d3974a2e8c19481d3170203a479f478997521cd623e888083a7129c5d28ba3065209142e9828b0e42025403180ff009239745da81d3174e0fa435b80dd173a08445d941d38eca174c25181d317661cd45ce823d17621404217473581da07f46b941d3894e08743c4873503a62e7239ac7650e69284e24d8495175a2ebc04a896a8f130c8412285cf05620a2c3908765043a022c3328c6f09463a9c5d780ed09562e7439ac599199115d619182b10b963a4431082fd05161c843b284a51ae6080c10381fd0aea2e6c5cc8b9d085e065c5d58a1302310bf633285cb05620214191805f047e002c0098005048a2e8c17e8303060a0ecc19e8b9b0e6a376436c8f5500e22eac5c08789176612941018ea68f1301a425a821d12d638fc5d780fb09321e240fb8b9c9d23021474884a3093212945d58baf176601a47828ab09d8b0e847614d738cca172c15883231d4e022c044800b17462e6c6b9828b07660c1439082ff0ea218843264ea78646017c3fa8731047e09141828ba3075e0bea717c64d08e2)) (q (ReplayFast.packedGroup 6 0x3d8c3e384ff00223554061832b174e45bc5cc817d0a16055c5d9836f214945be1c0811b02ed355602d87ed0f262e640fb81fb17362e9c1c08f4a8c0304045ce8105175e037c068803b00b6022c2f08bb7065a1fb43c98529173207f46aa85c504aa1b5436e8db70f5245b45d085e10bbe2edc5da82c30cc6180474a9124a2db090c19482a9051536b66d680709d6b03f45c0803b02022e740828baf01be07e40be916d17423ad4249849504a22eb45d5829b0542365c151836f09fe01b46d7881c9d6b037c07e8b8102022e748b68ba101163ad45d5916f05360a8415187ed06560dec5d34eb582022e7407e8b8102fa07e4045805b020a2ebc06f83f10a163ad45d986d50dbe1e4c3bb832d176e3a5c33084c4a2df00cc068843ca2db07e41948db4a2cb05e40be916382de2e62716c321060e38b47024c2389fe142c6114ef7840e080c0fe8b9917362e7477b883b170145863ad86f922be0dbc1c08b99030605728afcd331a522eac8adc5c5085d45661b7838122ab3fb45cc48b18d5222c26aac51317651db624b8d548dd30ecc034821d096a38fc06f86e9174a03f45c0876d1a7736d45d0476d9a760cfc1bd8dd28dd30ecc10e86e9175a15647ad46e9876612d410e8e3f01be017404684930de61db43748bb11d0614345d4847508760fdc226803322a7188418146e980ba024c0c086e903b63df46fb801b0062200a8a2c48908ea25b284cc4ff066245448a285cb176a397484c8b9ea2a31c746b6837502b945161988375051d4506008801302b21bf4145513f8ec21d8c6b68da902b2003c1454bc3854603fc7508bc2a27701245e14eeb8eea1dc46e38eeaa1c30a8c6ac807f173e007c84982a71741424e2ef8f53087940b62e285cf0cba19dc5da47f180c603f406e464b86de0e043f88b98848f2ecc3258501176206645ce81fd0a0e14246db88e306de05e402d80df07ce2e9c1c08ba1056601d436d86df0e221ddc123879300160a22123c1fd01be034406780cd064639041988baf0fd6089425f83ed0ade1ed43e887c1048e19b42e7828c8c97238c8168bb30eb605e406f80d104662e740fe842f0ebe17143258bb70d8a1972816c16915ad40a60828baf01be2ea423a8e1f1b613f9e0fd83250f253916165842b1c8a01d2736c6310dcd2f5e045832b1bbd238e0b2806509222f5c81688e320522eaa471c16909221104032816920722f5c0d79073175e2e0405f816502f20dbc4718bb7093e12945d68bb3012a3c12471c5c511c617845d18ba11fce0acc7365073817e031424a8493092e12645d58bad17662edc04a8d971eee36445d24bd7a0722e0405f80c7092205a40bc836f17ae2ebc24a849309322eac5d68bb71d2a365c5d485c50bc236c45d086d5056636dc1474bd7a0722e0405f80c7092205a40b2817920c62eac2508bd71765418e1b78e9518ce2ea42e2803d06fe2e8415990929c830c8c1948ba51c822e8a828c4ad17ad40e60cb900111cd40b60b4902d035e03fc5d7849509262eac817cd63175940b605f80c51eca040424a8493092e12645d28bab175a2ecc5db8d911b2d40a624d9003975a025406e500187ce2e72706c1991c193f6621585c50b9e2e84169829b003a01ea73cc1a30b2e08446e0464397b203bc1fc849300c603f476884751cf22ecc32181fb03f207dc5d38b991736024475984bf176e1dd46ec8965085613fc2e98f4b1dff0e045d046439cf22ecc7688475175203bc1fc80610926023477f842b0eba37643b487751bbe11342fe86210cc2190c5db8f858972196a77fc4bd088a3b44244847501fa0b7c2e28d5900fe25b45cf801d054e0a6c5d04e799da211d40778493097e1dd46ec89650a1614045cc8bb103364012307c32106460c9c5d18ba1176e093c16b8e78854b0a94120832301e212e42598bb3175a183c5584de19732066c5d8460f811a1254030860f0ec637646d48ddf0512081c101836f17323bdc5cd460f87f2183c21585cf176920ee0308ba501e20aec01d80710daa1d6c6db883b17420c8c120888105122edc1b784b909662ecc5d68f8512ca081c10184ff17323d2c5cd483b974a03c415d803b00e21b7c3bb86dd0e6e1b543ad84911bc217147478bb7097212cc5d98bad011a259427f850b0a022e645d8819920de04641c08b9b174e080441d4e8f974a0aec078832718da199c7d1833d060e2e8a6f0c49101e238ac5d684b3176e375e33384c49a8f0b0c01d8f0a984705dc5cc4c0980fe2f2e07d80fd15b32f645ce4aa79d664542509c249059e0a6a2a6c2b90a9925f62508a13176515362a68ba1030e2a9c4be80c706420c9c5d18bb712ca10bc5d685c520012a9e03387610eca35b436f8fed102a056c0ae8b9b173a000c05d8205040e02440368ba717662e0407d884d12d63acc5da8523175d25f62a68ba1030e25f45c080e91ce61b5437c815b02ba0044062842892fb061c4be849501e210a40068dc9173a21342138bb492fb2ebc4be84a11766284c696497d8a3e3ab45d4804b12ca10a45d683f3207115360c3832306ea090484390730e3a1c846b687650a9a056a4abc84d174203ec85485fb17622ea41918187055a0dd44ab8b9f1cba2ebc4be87610ec635b46d4815b001e0a224abc375030e090484390730e421d94756484d8ee62edc2ee82d70f030a6c1ad829e8ee7) (ReplayFast.packedGroup 6 0x2e845db85cb06620bbc151877310662ec452482d9174a074e35486050f4a36dc3b38b4f0516074c5d382fd0c423a42419cbb70ee6130c5da8ba105de0a8c52481a31c411dce5d484c3176a2e842e582ef054603ec33086630cca2ebc5d282d9173e44947fa87210eca1eac2058bb1034639e42ce8bb31a9a12945d583f51fb1102e354860285df2e8407d82ef176e020c2058ba509862ed42e583310346065c5d88b99056a1aa41ba828f0e421eac3b98d4b14ce2eba3b9c5cb0c06356c892440b89862ed42e58331056219948548bb120c2065c5cc86a906ea0a3c39087ab0c090bbe5d082ef174a102c5d584b70bff130c5da808501f6018c76f80dc8817130c5da82b121522ec419184270b9e2ebc6a58ba90816065c5cc850506ea3ec2205c4c3176a0ac48548bb1084e2ebc6a58ba907ea173c19180fb00f63dc401b8b9f224a090420542ef81f60bbc0d1808285df2e842ff836f1762018c2618bb5010a3ddc5d980fb069e361433e8305175e09745d584b71d4a3de43f88e5317462e9c1058b99048a2e6c28182ee8bff2ec403184c3176a02147bb8bb301f6378c5cc8503069e361433e8305175e09745d584b71d4a3de43f88ba3174e082c122837705de2e6a261c0fb09862eac3b98833176e2e9c2ff8ba505be3b4475e90a917522ec44268ba106e2255c6f18b990a0a08147f587010eca423475684912059255e0318383041a065c6f9801900363ddc28a8170909b17742fa44c381f6130c5d082d72126007c03f44c389862e9c70284c3174e0a0c07d808300fe065c89d8b9907060ddc4af45ff8ee62edc70285ff094212545d98baf0cea35722ffc0fb0bf62ea44268ba10ee62edc30785ff1d5a255c3b18b991b52289a419c773176e148c5d08c6505ba0b7c5cf8ba5106612b41528bae98cb1dcc5db897d0bfe148c5d080fb0bf62ea475687631b52382c5d2832312ae2e64513cde3032e0dbc7b88607a10e2e7a291c0fb144e01fc513820f01f6018c15182cf05a60b5c5cf8ba5176a021430380dd1756148c2568baf07370e6c2138c648a4702140318bb70a4617243328baf1e0a08f42538bb317622eb4354850112ca453c3024a27841e018c00c804900962e7c5d48a2705460b4c16b8ba5176a181c5d583f507362ebc733c1e5176e19947c54a27803a0a6c5138bb50bbe17745d58773176d289e0258049173e17b43d3d125058216fc4ba460780c603ec107808501ba12a45d784b7176e198c2578bad092217b45138ba50d0e0b1c07886071762396c24484751581181e35484c50eea1e9c3038ee30b561714509912507fa012c210843f18ee2baa513c06301f6083c04280dd095e2eb425a8bb3096e12a4169907b1d7636140d181970d8a1b042fa8bb11732122c11c8ed320d218cc35485031e36289a6e0c20f01fa018c6e08ebb02f2065c5cc84c3176a021415a91731ef212d425b8bb3176e081c28183311bfb3a340ae44c3898620ca6e0c20f01fa018c15182d905be2e7c5da8241010a45cc1468f790fb61c8425b8baf0f562edc533c6631dc5167e0d18e5b1af240142df8a67174e083c2cf8dc094cf396c0d18d79200a2ed48928b9f05822ea407e8151079237f45d58e671abe020c27f801f05a6358c6a183830912213c5334dfd834640145da8e5b175212841fa825d175e3ebc6fe82d31741399e8028bb51af22e7c16080fd1cce020c37f82d31b5241b45d051319e6e2eb2826c43d07fa2ea2733c2051fda05745cd817f03062e745c08e791766060c5c0817f173a03ec105809100d21adc7334feb8a0a061c0ae4edf841e34b2752c4b701f6018c0498fd1174e0374729832f0422082c5cc8bb317360ddc7ae8ea50dfe36a48438b9f128a0b641888d849d4b3fb476f84ff1762357c00f91aa9c0b0b7c4a2c3e5174920ce07d8d59173e09041418063041e3f445d18329128a0a8c16f8ba5062e3a9418382890e321c746ea8d6d1c0a0e8c7f58bab0ee62edc06e85ff012200648988833173636e40b491549fd7018c07d8fd1174635645cf894505be2e94194824105460a0c1078ea505121c646ea8f5723062edc3129002928b018c07d8fd1174635645cf807f00323de41538ba5062e0c1c4a244c389862e8416b85df1ea5130e2578bad09522ebc25a849100c603ec1079183176e130c5d286fb1da20b7c89d914489870cc407d8d59173e09041418bad011a2ecc5d782ad01e2199c7f584751d4a0a24390877709853fae5cf8241050603ec82681971d4a2e641448da91fd5460e83284b7005a03728b9c0850b9e172c5d58e679cce2eda752c36f01f62e841ba8e9d973239540cb8e9c83a703b45ce82ad01e22ebc05e80df00c636fc147828b174609040498b9f06e20dd45d38b991fa23a942548bb703a62eaa806c3e91739002e102805d06ee002c6ef8deb0e36003c148400b8012002c80650d185221bf47f64d558cce434239ccb9907022e9a300c5e1175617745da80df01a2033c0658601170203fc3f88baf174a19a41908307057a1ce419e4601848609542f08bab0bba2ed42e280df01a200ec16180711e161b5436b86dd175a1c8c30087130e6e2e9419083071eae096c19e8621224a19a41ff8baf08fa11a2300c105175e180424a8499175617845db460182022e740828baf01be033c37c875b0076171404586011756))) (q (q (ReplayFast.packedGroup 6 0x18045538baa8f57093c5d18249173e13fc019802b004a1eac5d5850b0a0a2ecc5d884b91d66087475a8f8f20a2041a3d5c4b708851e961968bb706422e943008eb48ee7031c05e8067010a0fe43b985c5053e34a4150905505462e8c0178b9f064200ec5d280710daa1d6c21484ff0f4a2e642858eb51d662eca3d2c21902ed1dce05e8773174a423c6a38b9e8ee70fe4063842b0eca1b7c05e83211d862e8c0c18b99075e38da388c2b70b9e3c222e6c0fd05a601fc5da8049009616fc0258049224a2e7c16982c112e9171e021844b973a0fb61c083a587ce2e9a112cf9d04030afc5cf41bd8202394a08cc495007614a436f877701d604645db86630989046624a803b0a521b543ad84b309722eb45d983f91c562594280850b0a0e17342e384ff17622e642e280db007614a436d87110daa1d5438180eb023205e40cc8b9d03fa08947f883ed1c8504660b8906f023204241c08b9b1fc22e9c100854f074a06f4721844a8ea70a8c16b82d505a217745c08ba5173e1d4c5d5865d01b620ec55847538076177425e84b70b161d4c5d486210a521b5439187551eae2e8c8458bad109e124c1fb844c8ecf198c3338759976a0b545d24753896e1962377c2d721251ade5d483f51f1517fe16982d7174a31bc5da45fd8b3e2e94169829b003a30222cfc04315610f4e0218b9d01de05fc03183d30b8a174c2e78bb7176a190c5d6859f01fa2f622cfc4b3012a3acc06e8bb3042a142c5cd80891cc63e245d183231f962e921e9c24100862e74077817f03f2018c146871d1ada05740ab83d307de142c7ae8331174a2ecc0488bb701fa3aca2a6c2411fe6421c1468bb7064612b48168ba48a470b4c5ec442781fe010c5ce81f91d7e352c03f896b175200745d983f50536142c2e28426898708f45d38043173a05fc0fc82a305820a9c15c8ebf176a2e845d28ed101fa3cb403f8ba912fa0dbc00e83f5053617142058baf12d62ecc2858427a0860572205ced117520fd41b7897d01fa010c5ce8ebf02fe07e40318643175a10ac3b08d6d02ba055c2858f5d20f60d1c5d98217096238e21cdc37304820a9c197828904bb1c7438d8d6d1bbe00240ab423d808640020cbc2d71d95010e2618bb5030e148c5d3825d1756167c20582cf173e0e6c5d78043032e44942138bb1047a006c2e18e5514ae134e1b98b98884f061c20582cf173e065c5d4825d1756010c2cf84c3176a0e6c5d78523174e021407d80631d3a0dcc2fe4197830e102c1698ba5059e2e7c12e8bab0a462e9c72d86ef1762065c5cc83730a0a1532021c25d1756167c2618bb5030e102c1678b9f07362ebc04280631e0a2ecc0218e5b0dde2ec435791490d52140456e4043830e102c12e8bab0b3e130c5da82cf173e0e6c5d782d3174a02140318ba907ea010c5cc820d1ccd010e0c3840b059e2e7c5d4804304ba2eac1fa84c3176a4494031859f07362ebc0428f05176612842918ba706de03ec2fe850b176210a42ce875d0eb2102423886b709a612b45db440b8b3e061c2918ba70816378c5cc837312bd102e2618bb50b3e42a45d886a904ba2eac2138baf1a96102c89286af0b7e263a2fec2050a0a3fac380876512fe3c145d9440b86de09745d584c3176a167c8548bb1030e148c5d38049049237cc44c8b990b5608147f586ff0f52102c2e2829a8b3f0a8c2618bb501f60b0417ecea1173d09760c384c3176a021407d825d1766084425a8e3084bb061c2918ba704ba0bbe35b8bb684bb061c12e8251115109760c38523174e074e1698944830f130c5da80fb17420bbc15181d3030e2ec40d18e5b1cf22ecc12e8bab1d4a357c6e68ba3003e00dc5cf9125048a3b348d585c50a2236fc5cc87190e26096c1838ba506ea167a12ec187176239e45d98e5b1752074c5d084c3176a021407d80630b9e0fd4250842b1bb21dd417e8b99041a394c0f284b3175e2eb412e8ba501e219a42fe42fd97420bbc15184c3176a173c0c38bb11cb62ea41fa8e791766128421587631b521d846b68375051a003c370418783a60bbc1518ba109862ed404280fb00c60bf45d48753175e12b40c38bab07ea17fc5d18fd1174e3c147298bb3173212841bb8fae8bff130c5da81d30ea62ebc17782a3010a03ec0318ba1048a0ca417584ad03ca3c1472985fe8ea7074c17782a31742130c5da808501f6018c2138bab096e3a945d18329048a037472982110bff083c1058b9917662e9c5cd8dc30a060ddc86886210b8a197a0c3c1d3096e130c5da808501f6061c7298b98830f130c5da82fd01f617fc6e691250b7e061c46945ff9742074c7528ba3096e0bbc15184c3176a02140bc85ff174a39945cd820b0fe10bf628f81d305de2e842618bb50dde065c5cc83750d520bf45d78427175612dc1fe8ecd235617fc8898ba514be370463e42fd89862ed43548ba103a603ec2568a6505fa2eac2e785e715f50bf60e984ad0dde065c5cc82ef02f20a8c5d084c3176a02147528d4f20ce2e8c2e284ff0bfe36fc8a88ba503ea1f6a0e9c4c3176a0bf472d8bb10dde1aa45d0819717320dd4177817900962edc2e582a303a62e7c1208ff50e421eac3a986050c062eac33086630b560ff45d784211a8631dc6a646ef80961bba0e9c2fd1cb62ec42618bb517422edc2e5833105de0a8c16c8ba50cca074a17ec4c3176a) (ReplayFast.packedGroup 6 0x7d425288b71766086c10e8221174d043e6db87030df2031c03d8ba1021e17146df828b051e2e8c11f800f03a62e641bb8ba7041e08745ce8bb30fa6127427f902e83a707d406d821304362e6c5d9849d175a1004318830308de0e8c75c410f8df202fc03d8ba103ea074c5d3810f1766086c1088b990ddb425c5ce41d3841e086410a821d173a2e647ae8bb30fa6127427f8d971759043e24e913080f701ec0878b9d008608344c78b80821f043c376818900f7043c03d86f910662e9416981d3174e400410684d310a51eae07680e9084f2e740218b8083a701ec37c8427021e07d410c821504022e647ae8bab03a605645db87ab1ebd20ce1f783e5173a083c5d342ef85de2eca100c1f50432085410e8b991eba40ec5d9407b821e1b5403d8201170101ee087807b176a0b541688ba5173e03a4739407b821e01ec4198ba5059a2e7c01d8072906703a47614427821e109c5c088a9059a0b445d28bb501d220cc36a8ec29067109c08788a917020b345d2836f106522a62138b8106de01ec5cf803b00e61b5437c8819174e0dbc37c900110a708341058b991b762e6a419c6f91a5a20661078219042a2e746328b988a47010c56c4427821e080602185231739043e087820d173a08641d2410f80f62e644548bb7040220cc0874201819e3574532820111522edc5cc80cf030a2eac21385c51ea1061612885df0535043e5cc807b03ea2e04524885301ce043c5d88819030a22c66b686db00e922a65cc807b04a222a4458896b83062e02458cb99008622be0bf8b9c90a72e741078ba704222ecc03d825111520bba087cb8100f6039c0be8853176e22a41248b9f007601b436a86f9115e2e9c08783e914cd22be0fa82150f563d740ac4853970205f4073807b03ea22dc41988af0002000c01d86bf173e0c9c1968853174a25ac5d148af82fa01ec41980e703ea22bc03680091f3d22be524805b00f607d407388331bda36845cd8333042a2e9a40ccb8109fe01ec5d8818b0a0614145d98bab042e08446c2881917362e745da8bb701ce1c2c4198ded0b8f00ec5cf4201819e3bca03dc0cf05462a9c5cc821904362e9c5d988af0402171c14c801d00f6066c45882ee8b8f0a8c4578201154e171c5cc48af8546033c0bc8975170201ec0248b9f05820ae44578bb492eb25d4553c2a31a8e2a9c5c081830401357e3808765085d351e15180cf053200746a3817900f629245c04d4785460a6400e80cf00fe0802553caa70b8a0a8c0678d470bba177c5db8bab084e29960bc8082884f128c06785fb17520dbc0218b9d14ca2ebc213823d174d299625183f501de29942158ba70ec2085410e8d6d1eba1b845d94d47976a17341638ba4954f0a8c0678f5084032e046af8bb5154e3e441004aa79abe2ed42ee8bb71a8e2e6410c821b154d351e6af8bb50bba2edc2ef8bab0946370c6e08bb3043a08446a34dc397020a6412482009a8f351c5ce4dc19756142c2e281f506de057438087650be1357e1658b8091530a6c2ee88a91756357c4554dbd9ade05726c2c21b043a08445cc810f1739357e5da829902ca2e646af850b176608741088b9d021e17345ec4d5f853205945cc836f053617140fa815d0e0235b43b286db1aba2e0403980070859357602185cd15b1299e5da8a67174922c64588165061122c65d880cf00f60074024829b173e17745da86af058222c20c6c20d031a2e720c5cbb11ece062c1068b9c949306245ce820d131f060c5cc4975973208340c48b9c916f128c252849f17562ecc8158bac8be3142c21741d38546074c1078b9d0be205f4376c5231701074e5d381d30dd91d6636a86f91de11bb65c08183174e1bb45ce8211116d1bb65d3810f176a0b544c745f1842a2e6c044852317021d6437685f114911bb610e8bb3094a08545cd80891eba07d406d8b8101ce1d644c686ed17551d6619389750eb120ce1b780cf0532374c14f824917462e7c045832d1a9a17c44198b809a9b0dcc5d34d4785462e04429820094cf033c2ee8ebd1f460c72532c1f50666128c513850b1766085c5cd8f5d01121afa513c6851b92022c0068ba3086217147d14853821e2ed45c080e70492289c3858f91175617142ee8bb709463bf45d48057103b16e444c410f97020b2c5d38373021e2edc5c080e703ea29945cf803b1bda01b45cd86d5042e1be45d9881d09fe142c4298baa94cb043c5db8b8101ce2e9c5338bab14ca01d45d986d5042e1be4632cdbd173530261f48ba6821f2e04073810f1736085c553c8b7174d299e5d385e11f3a263a532c0e703ea033c28584a10ebe0fc4199832506562ebc5db8ba5174619f4166897f86220d2a087cba712ea043c5d584a312fd29261248b9e821f043c5d38975170225fc24f8bad14922e7c01d82c306e637b2524c40103ea035c0428b81144e0dbc7d08ba900ae200a513cba7211e263e1f48ba492ff043c04481f506e61afa4bac0db019e035c2f68b81017a0cb4199832717462e9c5d28fd10432085410e8b9d17323d745d9817d12d62e7c01d82c300da1b5437c87d3207a13fc5d581a51d2a16fc89288d292d7423c1eb8cb48ddb02241c386ed09fe00f44abce951751251624884a9175e03ac262484d8b92427c21745f1841e08745ce85f1176520ce1498f4e8f57093c5d18249173e00ac01287ab0bc2)) (q (ReplayFast.packedGroup 6 0x2e6a108c187175e010c5ce84b50876144c5cc81f909fe2a342e280c709322edc8328bb503160dd46fe41f586ee41c47e0418b85560ac45cf8d5b1749061e25a843b0a26018c03d80ff01ae2edc8328bb501db021406e40d780862e745cc81f91786426203ed065176901ee03e8baf00f6125c5d9821d174e0844800407b80fa2ebc0c680ed030e2e7406b8b8103162e9c10c8b9902fe08545cd807b17420dd474586ff07de36a45d28d5b173e0904153828c8317061c80040d7830e2e7403e8baf031a01ec5d080d7011200040048b9b042608545cc8ba702fa424477440d780fa2ebc0c680ed00f62e840fa80d7176a0adc71d832f174e086410a818b17322e6c107c0750daa1be474540d780fa2ebc0c680d7175601ec5d080db041e2edc2ed858b1752086c197832906462e9c5d18ba503163f2c6d8884f1c3d086e03e8baf031a03b403d8ba103ea38f2107c07d175e063407680d7175601ec5d0805f03ea036c52483311bbe38ec36c82a91b6201bc5cf8ba9006e000c1fe85b90876388c27f84f71b8a14445cc418780fa2ebc0c6807b174207d40c3820d041e2e045cc90db174d063607580ef084d03b62e280ed1702010c5ce80d7175601f45d7807b1742036c067843d08823cdc00f83fd09fe2eb42448db9011a11d40bc816717321cac5d38215043a2e6c2b18bb30a9e2ada076c5c501ae2eac03d8ba103ea036c076843d1e6e0ff45d68ba9011a00f41598aa881db01ec5d0832f050e0a145d3818b1162206206bc07b1742035c5cc8219174e0cbc03e8baf041a2e7407780ed1702125410585d3031a2eda105c2b30d95063603e8baf01ae2e641068b9d01de084c5cd808903ea01ec5d0805f04322e9c197821b17661db433080db02e7171432e40ed80f62e8402f807d175e035c5cc820d173a03bc24a8213173602240fa8219174e0cbc6ef871b1bb2033c076819b041636e41b7804b02e62ea427f8eac81db01f406b8b99041a086c5d98bb10b4603b428088d102ce2b5a076cbb101ae06345cc40d780fa2ebc24a807b1742017c0fa80d7173a03bc076850b1766087410b8ba717363d7419783770112377c35f871b02f205f45c0820b80f62e840678dcd01062e7c151906c81db01f45d780d7173a03bc24a80ed174e08545cd820b02fe0e1a105c07b17420c8c5d280ed174e01f45d780d7173a125407783f1170201ec5d08d5b173e0a9c1ba83d281db01f45d780d7173a125407783f10c0d035e03e8baf092a01ec5d08187041608441078b8117362ecc5d380eb0a161f9203ec07b174203b45da82b50dda0e6c5d280d7170201ec5d0807d173208645d3867b08df356c5cf407d80fa035c5c080430dda0e6c5d280ed176a01ec5d080cf02a20dd40d48d79173e0904146846f003e36e203ec6ed07362e940768bb501ae2e0403d8ba101b6033c6ad8b9f0cf609045d3821917320dd4144828d0a9a0cc42e2846f17562edc00f84410cfa01f426b46ed81ae2e040218b9d00f62e8438e8d6d0dda2e640bf8e8b173608541d246ed84322e9c06b8607847a2e02237c5c50b9e35245d5439b81ae08062cf8b8083a70cd417140ed81ae2e040218b9d00f62e841008ba5064603b40e9420185be3b2a0e9c0d7170239745cf8043173a01ec5d081d302fe2e6410c821304360e6c5d38b9b17661c6c04486071f05074e03d8ba10dda2ecc3038201011200245cd8213042a2e645d381d306ee11ba376c6ed04362e62376c217173608745d3807b17420ddc703846f8dfa11ba303c4a10dda2eaa237c07b1742035c5c08e5d0c0d080606b8b811cba2e7c03d8ba100be07d406486f11ada36a41cd820117310e6e03d8ba104322e9c1b890868403035c5c08e5d173e01ec5d0805f03ea074c7ae821507362e9a0e9c07b174207d476040d780f62e841008ba7043208540c58b991736035c6b68e8a81af035c5da8201174e08745d9818b042a083c5ce80e708de2eac3768b9b011201ec5d0805f03ea1b6c7098b9f03a60322376c4a5093a0c365db830d1759074e03d8ba106520c8c0e9446f84022e9c10a8b9b0112083c5ce80e7043a2ecc10c8b991eba062c06b8bb500f62e840fa84a10a1640f44ad898d1ada2e9419486db1746384c0e68b9e840308045cc820d20010c3620090648403292403d8ba106ee0cbc0fa820110a62e740738db4840301ec5d086ff1b520acc03d8ba106ee035c5da81f5204641b46d180e9173e074e5d18ba5039b0c4470840d780f62e8415b80d701ce2e74106820b041e2e645cd8ba706ee29244298ed91ada001436d8072821f19f426b40d7821e01ec5d082b703ea035c5d585cf1b060cbc5d3818b1162080206bca4901ad062e1078219173a05f45cc40d783162eb4046807b17420adc2378bb3021e07d406b80d3039a36c4709806d17522e7c01b800507fa353c2e287f51ff621fc1948ba5196a2e8a0e6c08d00f62e8436a86d90df23e0c5d38219042a2e647458b9a8317100403d8ba1056e11bc2f680db1e6e17140c58ba9007a01c436a8db71b7e2e8c0e98d771f0e073485741d38c6217920c5cd6308fa262c63b830c821f01ec5d082b703a62edc05f846f176612845d5810f0daa12745d6840100ea01c40c58037007a2ea46b1847d1c6a262a237c07b174207d410d821d04222e643768ba683a702fc063807b1742) (ReplayFast.packedGroup 6 0xdbc27f8fec915338ec55485c5007a4132429c2b3170120ce1fc842a8c9f1244084802f096e12e42598bab17662eb42a78fe107f2193a40cc07b05620adc5d287f117011db6011802900f6037c0c6870381ba12b45d746ed9eca041456c467b89460a8c2ff8b8118da0b5436685c91769193e22883a322a506f62128043037a2b622acc2d1173d0d161a2811b17310d16014802300f60d143768bb7005e1c0c1ae82a10caa03742ee8bb50c9e0a6433d8bab018604242ac876d1702060c3fac07b207a05645d984ff0a0a163c5d885970dd11db602182d301fe01e45ce8ba5175e05fc33488d48e6701ec370815702be2ecc27f85050b1e2ec42cb88ae8ab301ec1a286ed176e00bc381835d054219542ee82990546171433d8bab018e02f4018801b0e0235b43b286db085617c4217800707f20fd45d984ff00e22eb45d4859117021564790841f13da16f2398cbaf1eca041407f8b9d174a2e040be8ec28ddb0ccc376467b8e061cac5db83330cf62e9a395c02f06ba3d7a33dc029004601ec33d8bad095e03741ae8a628cf70d7433d471d804600a407f8e4c8cf711141a28703005e3d7c31943458e060d145db832d174619ec5fe46fd8e56057a1a2c703021200bc1a284b7097212cc5d58bb3175a1c74150836f0dfa2e6428586e10e5735bc4b246fd805e1c0c38e82a107022e9c46286fc8e3b00c400d8023005221fc1a285c509662eb425c8bb3096e2eac3818109005e01ec1818ba306562e9c1f08e3706de18067818b98868b1c0c018801b004600a4017807b01ba19ec1818ba306422e941a28601173e200c84743458cb20d1414d470397420cbc376cba700f60f7433dc0230062006c014887e849b172c19882b705161c843bb8944804b171431e802f003a01ec0c68025173205bc0bc8253049a09442f28ba3173e2e8437d8b810e0645b2012c499031a1714019805d0cf600945d0824f0bbe2e8c5da808b065a198c37887930f221dc432686210c4a2eb4257846908e21302012c67b031a08fc015802500f60cc4376808b011a2e8c5d6824b095e2e7c3f880dd170204041548b9d051605f4381cdb70daa384a376c33100ba12640c6823f1bbe1c6c1ba82908cf700ac012820703f208145d98b9d174e12d47bc463780ba017c77f8b98874b1264251849f175e2eac5d680950fb5004601d82a3031a01ec16a8bb5010a19ec0388e310daa04041a2875b0df22e740c483a517321ba400886370cb90e965ce86ed07491bf61958ba28ddb0e0453146e9973a07e47788157174e0dbc53145cd840a1b6402e818d17ae2e8c04986d50eb601ec00480110f260cbc1928ba1174a17345c086371f463e7415182d5173e2ed433d8e310cfb0f9c0808b9c8cf712dc08c8baa8c6f17142f087c7175517361698fa30bba1732303c18d00dd1536102805d031a000400380030076055c5cf87011b8e3e743b285c50f8e2eac2f08bb7084f12641998dde87e30abc4a343d3831a12f45d6884f092612fa1cdc4b700f61fc400c80850df62ed2178c08517690b1e5d0824117563fcc39087651ede0b1c5d985010a163782163c18b056b2ebc0c68ba1175609047f987210eee3cf440686670cc62e947688bb4832f041416f807b00c63afc6f88bb71da22ea472e8b9f032e2e8412082b50fb62eaa15acbc31df50aae3908db70eca1b54215800700e508960cc8732837b0b7c16985e882eb0634251832d02ea0824103820303fa2e9c5cc8b9b173a02440de82250b8a0aac1518f3f17420b541668bb502322e7a112c18d0946089415582a31e7e2e841c0825105410aae080818d00f63aec1a781990cc22ec42808cc6844b17242e98bb517420b541c0829e82eb06342518061065a022c3c986d5055605d42e98ba11f3a2e7c01d822500e105d6045832d09460aac030818d0de236a437987650f261b5403d86cd0f8e17c42178007173213fc037822502f22e8431b8174855701840c686f30eca1e4c36a807b0b8a1f1c2f8842f000e2e6427f806f02f205c41ae8174850f063403080431da22e745d481fd1bb90a167d1829b174608fc10dc32d164d08460c6807b0b8a08445c0821b17420b547ce8fa31fae0a6c1a58b9f174612e4258823f060a00ec5db8bad065a189417887270db20afc038421b8b8a174c10cce97176d084603d804305be2e7475f8643175a12c43f841f581160c1c398418b8956062c5da806301fe01ec076418b81fe12ac031807b0b3e2e9416f8ebf01b9061e34284288017002c0c38bb5003e1bec2914187801610041fe8ba9005a12d403d81870912213c46587f1175e17b40318ba50cd20b1c1f28ac112da2e9c34380791d65061e005803100862e7403d81871732144c0bb83e711cd061e00583fd0802061c07f801f1b72010c0a881a8830f12344aa400b896a010c5ce8a8d087613fc2898b9900162e842f085df176e2ed404281f5030e062c5d741878932061a0fac07b064e08620c5cbb5010a01ec07f8e30830f07e402e818d0cc63bac262400b896a10ec2898b9909fe2a342e28043173a018c03d8187175e08440c6818b176a176c5db8331070e002c0fa8b9b174e44ec04883b110060f820c5c211030e2ebc25a8043173a01ec042818b03ea0c8c10cc7f1174907d654685c5096a10ec27f8513173207e40fa8ba7031a1edc1c38ba30dd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x450489f842a899f263c5cc80850f562e940c68baf00f61f6c5d580bf099e0d1c2f880670b9e2e82267c7610eca35b436f903d00063a9a177c2ef174202140c68baf01be0a8c03d80651be22edc2e58b4f0e421d941a3c07b01be06345d780850f562e946f88bb70fb603745d584a71eaa0fe45d642ef810a1eac5d2818d175e037c03d80671be2392c177432b80b634a482a8ba3173e022c195803b1b410a163918347174618941428bab0bbe1c2c5cf8f57174a0f8616a8780868f127c1f08ba505aa0d1c7d143e1849e023419a87ab068e3e4469483810c6e2e643c981ff17360c7c3fe43478eb617142ef883317550a161e483f900c21d543ad8723093e02343f48625089a159c14287ab1eae1e4c5cf8f9105a2367c2e2838108622e640ff862c850b127c1fc875b174a446c16a87231f220a7c1428b9f07020c145cc8eb5068d0d166ca8b9a847704146f84237970202fc06280c704760a4403d8e4b046d0a46005802b003200b404a8085175a2ed424d8bab0bb6228211dc0671a7508de5ce8ba518122e745c0823b1742124403d81510522163c11b905b175a126c5d585e10a1a19745d881a709ee1b04441423780f63d745cd823707460dec1f04291973a2e040be815100f6164c2678bb1034e3a5c2f08bab0a0a1464467423b817e03140638db4846f0314248858f210a13fc2a387070fa507960c18074837b12e47c741bb89621622005c00b1189046e2e2901e819318c418140238ba63b6c00dcf151a8210c2005c02301922edc00d8ba102362e640ff8345005201ec3b6800b0fe236d45c0400b81922edc08d8b9903fe02240058bab00ba0d1424884b309721bcc5d68bb30eca0fe428584288047046c5cc801b17420dd45d2801b1742002c5d5811b1732008c014807b03762e9c0de8491092a25f406e8f6517021f345ce41bd974a1eac0648bb702362e640ff808900162eac1a2810900f637ac27f850b0a0a2ecc5d884b90b2a163a0ddc7ab01922edc00d8ba102362e640ff808900162eac02e8345004600a4017807b037a1bac3f286ff03761c143b484ff0a162e8c1d18bb30c9e0c0c06e86210c622eb41fc84510a8e1a920dec00b1756046c5cc8023005201ec248849501ba2ebc07f8f65170240dc5ce40c980162eac00d8ba10ba6046c5cc81bd06ea03220dec11b1732006c5d0837500162eac251811b173207fc1a2808900ba1bcc3b286f11b52006c5d085d31d320a42064c00b1756046c5cc8109004600a403d80df031a03745d784ab094e2ecc7818bac8037006c017835d0541006e01784d301922e9411b811b173207fc044800b175601741a2801b176e178c0de84a305a22e043c98b9f0daa060c739401b80362ebc11b811b173207fc0058bab0212008c014807b0bba12b40f28bb501ba2e7439880ff0daa2e0437c817d0fe9006e14a801b046e171408d8b9903fe02240058bab00ba0d1424a86f30eca17c48528bb2819308dc08d8b9903fe02240058bab068a00bc38e8baf01920a64847867b05a62e7c5db801117010326044811b173207fc1a2801b046e01740058bab0e3a2ebc24a80c91ada042403d836f22b2192c35f86e10a0a2e740bc8bb3176204042cb823a8e3b002c011802900f604146f885e305aa3b2a11bc5c500162eac08d8b990212008c014802f00f6037c0c687ab0eda03745d78ba50bc612ac25382d505322ecc5d6836f1e05006e017801b176a08dc3d5871c846f006c5da802f046e1c765d282d509a70d7414c4237974e006c5da85dd176e134c0058bab09460f3c0ddc00b1756046c5cc808903fe04241a28deb0a0a2ec42858bb30d7e05e402e86eb0e0a0fa40dd8b9d03b608da37fc00b1756046c5cc808903fe04241a28deb0a0a2ec42858bb30d7e05e402e86eb0e0a3adc0ed83e9046e2e7200dcba700162eac011802900f6006c248849501ba2ebc7b28105173a30245d2401b8236002c2f685e30eda2e640ff8089175601741a28109019235b426986e1176612e4399400b8016006c2698ba68037002c1b780310036008c014807b10fe0f821d2c4a9175d0e1e1598ba084331984333821882bf00f40c6882f09822eb42388fe882b70ecc5d1400b801612d45d9811b1732124410384a9175e06340848345095e2eb404686bf02f2034400d8db912d5002e03d800b175e056c38e8b8082b70e945d28031087613fc21e811b173204240ad850d1766081c0af8d6d03061eac2e2811b17320d1474f8ba10bc204745db8b9b094a0e1a0adc3a5174a1eac018843d0b8a10ec08d83450a2e3d9c0ad8d6d0db63a7c5d085df1d862ed21d2c00b175e00a403d87da801700c421e85c50876046c5cc8345031a239c5d9850d1762002c5c0894502b63d9c5d286ff1ada0e946d486db174201bc00282908017010c005818117392516018843b11ce2ecc286811b068a056c37f8d6d1ece36a436d872b11aa2e82473c18d006210ec27f811b17320d140848207092e37ac04488c48e571eac6d88ec3175228cc5da43a580f60e9439548cb919601c246ac2af07e2232e002828882b7046c5cc810909fe14347b3815a8e57046c5cc83450212008c014807b01ba1fc406f810117022e740be81f902ae1afc6b680010db601ba1d2c3a50e562eda269c11b09a5231608e8b9a916312d42578bb30a9e2eb2457c2a10886) (ReplayFast.packedGroup 6 0x2e8402f82d9173e0a8c0218b9d0b963fd438d80d71bbe07f45d984ab096a0ad206bcbb51742172c31e808d10e22eb425785e881070c8c24a85cf215a1dd46ec871b1d3500760218b9d003a0b7c5ec400d892a07e40c08505010600342c640838302061a00ec52300862e7475f801d175e06341438b9903f2017407e80d7176e12646ad807f010605fc5cf801f0352062c5d5909317420dd4198825d210d062e00e8baf050e2e64212823d09860b1a06bc01d175e010c5ce807b073614245d58643175900760cb85ed017e2edc1438b9900862e7407f818b1766129472e8b9f03f20174031807b0f56183c00e80d705ae2e841ba90870e3615d46ef40d78bda02fc5db82871732010c5ce80ff02fe01fc00f8d432126035a00ec60f0f5617b405f8bb7050e2e640218b9d02fe062c5d984a503f22eac1f0850b003a012c3428ba911b60fd45d0843105ae1714513836f05390a1e0218b9d050e102a1f0c5ed017e2edc72e8b9f01fe36e403f82a305ae0b1a143c44300f6167c5d282df1da203f475f83e10a120a1c5db8bb30962144c3c1846e87c3010c5ce8bad0c860f845d542878ae2167c5d2804305be3afc25e844300f614245db82870a221bec20085a3212625cc89d8ba0850f125c2b8859f174a3b445d480fd05be063425e844309fe010c5d583f5085237643ba84c50c8a191c04182870336168c434450989661fc2221c00b00f605dc81c817088172ebc1f78197832e2e921f0cbad097a167c5d282df1da203f4244847521c225b20c3c1f90a0a061a152c4951cd508f6152819b173217fc0218b9d0c862eb404a807b0b3e2e943f880fd1e5a3d4c2e2823d08162e9a152c5ff00862e743218bad092a40140418081054a2e94068801d003e1d8c6ec83270cce0a6c3c88775157e171471742a5892a229c0408ba9003a0fd488d829a84032eac5d083e1173e0a945db888104010f861918061031a1244068800b00f633245db84b309722eb45d9808d07f20f846c186f10f26377c2e78da90daa37645da842918460dbc4658d5917010f86005807b03fa081c5ce8b9900860a3c5c089650ec61d946d486df00ea232c0bc85c6854b0c8c19a84b3175a12e45d9808d031a124403d82a5170200ec41d8aa903fa2e720fac335176e12cc5d684b917660fe40468061031a12441418249049e2e7c5d1832107c207d43788ddf0cd21ca46ec8f57085210ac31385090a0e3c421f0c07b04323bda178cba50cd21eac25b84af176e2eb41788249049e2e7c5d182bd0e490bc62578bad096a2ecc25b8bb70f56002c150829b054608640c282008433081c1048738830b016c0468327092235545548475006e0ff46b540e782be2ecc24b818d1f3a2e7c01d80e7096e2edc0c28bb50586198c61d418585aa0612073c01100f6039a0afc07b096a057c00880e7853e039c178415f9e922ec425a8ba507c2110c27f851304a22e647b3872b0daa1b7c37c877705360a8c15088af06de2e6c0ae80c50c9608645da815f14662ea21f0c03307c20a8c14d43e187fa2ea401e8401175a12d40c6858900e10a7e03d80111c6101ae16582bf176a2e7c2ee8f9c802304045ce81891f3a2e7c01d8101173a04145d7806b01be002c1f0829f1a520a8c0088ba300da2edc75a86df0ece2e643bb87eb0c9f3b945d943e18c9e0f845da464f82022e7432783ed1731193e06f8f9d173e0b0c03a86d50df204045ce836f1d6a36ec5d18b9b07ce3e8c1278ba7067e1ff211fc23f1c5a2e8a325cba50bda01ac28f818f0d5221cc1f28ba7070206ac35788d68c6f2e7c0688ba50c6e196484589a28c6f2e945cf80df01a21984260847108d239b44d1462d801601ec27f850517320e040bb4603855e0c8c3d5800b00f61b6438d807511aa05e47b385c786de05ba2cec3fd0f5642b42628bb50cce41945db459b897a0abc19187ab00b617146f28df9175a1e4c70d8499176a176c5db4593975200f41578219105e44c2110cb99040a08822c4c6df0eee1b543aa84930b162ea423a803d105e0fdc55f844d0cc224c45db40d781ae2e82269c03b064e1eac79f807117421b54033872300f63d5c155ce3f174505ce2ee8fd6817f02fc5da8173097a3d9456c4173974a19d4256807b0556134c06e8093174605cc5d085dd0cb9134e0318065170206ac7b3880882e70ab45d887ab0cea12b40b98db70daa0fbc5ce804309a505ce0b98dbe89a72e04267c18f00e90aae33a84ad09ae2e942ce8ab0844b225c5c040bf976a19d42568105017e17140cb85dd0bb62e045d08bab09aa135c112859b17610896159818f044a2ea423e8bad09360fe421582ab0eca36fc36f8ba300e607342e34225807a0fd403d818f056642240398b990daa01943ad823b052210aa073c2d51fad02fe2568bb50cea197205ec06501ce2e743d58ba5031a2ebc05f80bd01be01ec0428df10fb6392c1a38bb717562ecc3b185c91b521ea4147822517620b2c354884d0c0600dc002803b0b560a2c5cf8ba104920b3444c908e844b039c5ce818d175e01ec112428f801601ec27f850102e206645d840bb810a1eac5d2818d175e01ec3ed8bab017e02f45cc898f0176142c5d98e4b00ce0b2c5d085cf06ea0aac14740bb931e2e6404287ab174a06345d7807b0fb62eac05f80bb017a133c5d98e4b0956019c5d088190b9e)) (q (ReplayFast.packedGroup 6 0x2e8c5db84b71c7d036600e8b81007614a202fcba5008601a400a8025176a00745c0807b017e1a0c2548bb71c7e135c5d1832d00be2e8412280d905460b6c1458b9f1b6e00ec36a905f022316845ce40d9804a38545da405f85aa177c7eb4043804a2ed4021868300be2e8416a834e80bf2eac0128bb500be010c3418111175a05cc5d483f5017e2edc06b80d882e711f426a41119756009402180bf176e2ed434183f901b20a8c1a740d98946194449e8245173e07345d1404380be2eac00a8025176a00745c0807b175e063424a8111175a38ac6ec877502e62e8c0498e311742010c330867709822edc23a833101b241ac1548b9e82e70bac0888bad17562ebc02f8025176a01ec0ba8ba105aa05cc718863b1dae2eda0bac015003a2e0471587631b520acc6df4111975e04440ba4043802a00745c0807b1c7e0d341a7806506220a8c5cc8b9f06ea010a0bac05f00f602547188ba1175600540ba8bb7031625245d1418b892a00745c0818d0652082a088c05f00f602547188ba1175e2eac0128bb5003a2e0433b8111176d05d600e8b8102230cc415980d9803a2e040c68f3e81af0074429405f97560054012817501b203545da801d170201ec15182db05aa2e7c5d0803b00be2edc7fa87211b6e1d9436a905f173a14a45d78e4b094e2ecc5d687e11f1a0a3c5cc405f803a2e0401d800b00f602fc25c8baf176606347b18c2306de010a00ac025176a00745c0800b00f6017c5d0818b05460b6c5cf803b047a2eac2e985d50ba22edc05f86771dde2ebc182818d092a084406b852917661b543ad8db70eaa09042598bad011a0fe44b280150a0e142c61186f50d1e0dbc3d981111b46065a120c5d3205a2eda11ec025176a171411e8baf1ee6353c79b848c847b00745c08025176a062c16d8b9f00760a8c02f8ba10b8a08f424884b5095e12dc5d98bad176e0cc41208ba907fa10fc2c1808d031a00745c0800b00f62aa4101820917362e9c1d88d94848312f4427882f07ee14a431f86d50eaa113211ec5c500f602ea0cbcb1f0a9e11420c5c02502eb2ed4340834e823345945ce40d78552090401d852904b61c5436e40bb80d20374016843c80bf17140128bb505aa3e747d1805f175e1a0c18e834a80bf17140128bb505aa3e8c5d1807b00be2edc7eb80d7175600745c08175176612c431c8bad0c4a00745c08f9d173e0b5415f897680bf0b542fa8ebc804b00745c0807b010a00942e2805f01762e84033829f1f3a2e7c06b8bab0b922edc11d811881af00745c080e7074902ee012808500f6172c2e78bb7110a2eaa012c02510de009403480670bda179a021d0b7007636b2012c01d17020b2c0218bb7010a01ec01280d71741009605d8043176e02142f6807b1c6200942f140bd8eca1b7c294402589220214005807b0fb610d45d780bd006e35ac14b8024817b00745c0808500f61f6c5d78663031a30ea05dc085003a2e0403d818b17420a7c7ce8b9f0176065c5d587db01ce2eba05dc01d170201ec05d80bd02f241bc1c08ba705de1e020cbc01d170200ec7858bad094e046608c8bae8317010c5db808500f6035e06e8331010a00745c0807b0922035c3658bab0fb612d42578baf17662eb43318de5049a080c104824517362e9c5d183b3196a09045cf40d7803a2e04005807b01760d1c05e876302f236a4749816e8087021403d804301b9017e00e8b81056e0b0c5d08f9d173d010e03d808504762ebc00e8b8109662eb425b8bab1c561d9436f87631b52376404684b9176612440c680431742017c035807080bf00745c0800300762e7c847836f06fe1802021c01d170201ec7c187111c3a2e9a00ec07b00c600745da808501ae2edc0218bcb0b3e2e9402f865301b9020e8b78ba68087062c5d5801d176a02142fe8ba10086034407e80ff10322e940418bae8087062c5d5801d176a17f45d085cf01ae2edc0428043173a018c03d8197047a2e9411d8509175e03745d6849509720fe45d9842b1aae1faa11ecba10316035c5db801d176a0214031807b056203742568201175d065e00e8bb501ae2edc042806300f6198402f8ba50cd21c0a02fc05f069d062e06b8bb70736148a0c3c3070679035e06b8baf00be352c07f801d176a3a843d38b9e81af035c5d5801d176a31bc5d280fd0cc6017c6ad85fb173e0b0435b40d780be00745da80d701a212a42578baf175a061c5d28d5b0bf6122423a85bf224a2aea0c3c0d7095e2eb40468043173a12d45d981fd09522ebc00e8bb50cc6063424880d10c7a017c19a83270d0e061c4138e270bf611d20c3c0d100be00745da82bd05f9035e291801d176a021403d87f080bf00745da808500f6167c5d2805f031a2ebc3ed859f174a01ec00e8bb5010a1fc45d582a30b3e2e9416c8b9f05a62e8403d801d176a0214031805f031a2ebc11d8bb70b963fd439087650016129c2558bad17663e343f084ff17320b1c0b8405f8b3e2e9416c8b9f05a62e8412080fd054600745da808500c6002c03d87f10922017c0618331065e0ca45db8ba717460e6c28484b922e62eac5d68bb307f210ac3b087630f1e36a4146836f184615dc2a78d7280bf00745da808500f6167c5d287f109220b4c5d082a300862e7402f8bb7073612e45d58bb30b9e07f46c1405f803a2ed4042807b0b3e2e943f8849105a6) (ReplayFast.packedGroup 6 0x945d08323000a2eac2578bad011a1bac38282af01ce2e8c03d805f174e0f7c1ee836f07460ecc1448b9b001e22c40df40e780862ebc0118005175600540128ba1064600745c082af0f56016c03d808b048a1edc7c98ddf0b8a1ca436c806717520ff479b8ecd175a2edc31282f3079e393c5d34067807a14a2021c005175601a403d84a9008603b405f4043800a2eac2548069003a2e0400a802517420abc3d5807b00ce38fc5d181530b8a353c5d4803d00861dac36c871b00da039c6d14043800a2eac25481530b8a10f41f98c6700862eb45db807b00d2019c71f8ba30c4a008c22684711d0e05cc5d981fd022105ce2898599204105560fc8b9c82a7010c5d68bb7000a2eac254807b00d2019c71f8ba30c4a00945d0824500460054191801d17020abc0058dbf0e321c846ea87690ea20bcc32683a30cc21354238844f0a8e06e41a24067802a00945d083230f56010c5d6808d003a2e040118005175612a415788a8808700145d584a900d200745c08015004a2e84157807b1c7e2e8c79b85c5008636fc5d48db7007a1b541f8402380ce008c5d7406780ce2ecc00a802517420c8c3d5801d17020abc0aa815304422e9c0028bab00d212642498bb7175a0254759402380f600145d5806902e62edc24f802282e7019c5d98015004a2e8419187ab003a2e04157815502a608845d38005175601a41488eb280cf00145d5806900f6019a0a9c005175601a403d8153116e2edc0aa8b99018a00145d580150f560074741850d175205cc5d782371b223dd20b9c01d170200f40628005175600540128ba1055e124c2948bad0daa166c6cb4155800a2eac034800b00f605cc0aa817082e700145d58069001601ec471817702ab144c0a9cbb300cf125c24e8baf0047372c5d64005801601ec00280c500ce008c27f817111c605da002c025174200145d78065002a0c8c00e8b81055e1eac36540e786de002c03d817902a6458a06cc19902e101962e980e68047019c0328023093603645d64023800a2ebc00a802517420c8c00e8b81055e1eac00d802301cf173c05f8bb681b300145d7807b1b95019e00a8025174200741124005884a00540128ba1064600745c082af0f5601ec4408201092a2edc36585c50b9e2ed40338ba3012603740328b9901ce200402d87931bbe2aa473d86d50e36001403a81550511019e0128ba1003a2e0400a82af064612543d586cb0b9e2ed42e28881176e1094100800b048a019c5d380d901ce2e647648091012a2e6c5d6820303ee0fe45d98b9d1c1a197c30186210e4e1dac17981b908a1039e1038bb30ce63a5a06cc025174209140458495003a2e0400a8323055e1eac02d800b00f61e4c6ef8e7b0daa1c6c27f8075051205e40aa80d880cf00945d082450116125400e8b81002a0c8c15787ab00b6002c03d80670f26377c73d86d50e3613fc03a828902f20ddc06cc1711731019e24a801d170200540128ba106460abc3d5800b00f608145cc806705121c846db86d507e201d4003817902e213fc76e4067804a0dc45d0405f87ca0052021c173218e1cd2012c067002a00745c0807b004a2ebc6e58bad00be2eac162804280bf00945d7806700f612a406e802d010a2ed42ef8ed4808700945d7806700f6010c5d984ab1c7e03745d18085017e2edc3128085017e2edc5da84ab002a00745c084d30ab2207a021c49b011a00945d78067002a1eac00e8b8100862ed405f8bb7064e017c3668aa90b8a00ec7c88b9e80bf00745c0800b00f608641048207174e2e64142816f0daa3692021c3f9002a1eac00e8b8100f6021406e84ad176e17243328c711eaa1ea43b286050dbe3b12012c067002a0cd400e8b8100f600945da80850592037402182f1175631bc5db81f5097212cc1508bb3175a0dbc10c805f173202f61c08d2c80bf142c37e8965000602f2021c01d17022ed400a8669059212f43d58335001601ec0218bab0bc212d42578439176e1a1c5d98bad12f20a54149817701b20612021c5c5092200745c0801518de2edc2598bad1c5637643ba90ac804b005419a801d170200945d580430b8a17745db8c6d064e199c02f82c50f5600745c08529006e001c01e803b0f8e2ea45cf87630b72092439b827d060a0cf202fc667092a1eac7634043804a2eac00a8335003a2e0403d8f91173e00ec15d85290dba1cdc7478043053607d47eb4043804a2eac00a83351f222e7c00e8b81057600ec29486dd0e6e3a3c5db87ab0ea6198402f80431745017e19081868087019c00a8335003a2e0403d8e3f17b220ec5ce4025802a1eac00e8b810bbe1c2c0af8b9f176600ec15d8497004a2edc3338c3a804b177c03d84b70175005600e8b81174a00945da804300be2ebc00a8ba10bbe039a06cc2071731005600e8b8105662e940218069002a01ec06c8b9f03162e8c6df87191baa063480180d9173e062c5d18ba5002a36fc38c8dd5031a05d40218069004a2ed403d844501ba208c2ed863b176e1894412418d848a05d45d28043095e12dc5d68bb71c1e086a0c5c17500be2ebc5d2804300d200945da801d170201ec71f897f20d612bc3308ba9175a00f441740d980be2ebc5d2804300d2005400e8b8100f603620bac05f175e2e940218069002a00945da801d170201ec15182db05aa2e7c5d080d981b21b546db916d1fea))) (q (q (ReplayFast.packedGroup 6 0x33400e8b8100160dbc0078ba1002a022c046800917462eb4127801b17521d345cf8011175e3d940828b9d174a05f401140118016022c5d1824f011a2eb400280cd0e9a2e7c0448b9b001200041b780071732081406f80d1003a2e0425e8011174a041c0118f67004a1b5437c8fe309fe3a545d586e11766165c0dd4025803a2e0415d800501be01c2011c1571b5e39ca008c0071732001400e8b81020200445ce829502fa069415f880480370054004800106de001c5cc8205000a037c00e8b8100362e940808b9d02fa3e7c037401b802a00240038b99040a001400d8f652019006e1b78007173200745c0801b0df2060c0ab401b803a2e0436a82c500cd00560038b99040a00745c0836f0046373c5d2401380261e4c35f86d5000601ba009c005000e2e6406f801d1702022c0048ba302ae41ac6b68ba90db636c2007c00705060e0a003c005003a2e040038101173a062400d800f05460d64021400f804a2e8400e8b81056600945d0800f003605a41b780151b6e00140038101173a04145d780df003a2e0402d8013100a368c36c8ba30086017c5d381fb1f820cbc21385c50f262edc37384930c622eb202fc00f02d200140038101173a0ecc1a981eb11821b0c1114043804a2e8400a8db700360dbc6d18ba3000a001c65a8b9f20da250c5d340258036001400381010895006e00d80251741006e03d800b02de00140038101001e007400d80150eb600140038101173a04145d7800f09fe037c00e8b81001612547b78965085e2edc5d685c50b9e2ed47e58ba306521d7c0fe864e804b01ec005816f000e00745c0908f173e00ec1848005003a2e0400380110b8a04145d78101001e13fc1518f63003706bc2888baa802b00140038101173a037c00e8b81001601ec36a80151742094400d829922ca010a00dc005000e04045ce801507da2e8200ac6d5003a2e041598013800a001c0808b9d01be00745c0818900e9001e00780071756144c5d98511003a2e045d280151742001406f86030eea004c5d78497097e13142ce90ad08ea199c1868bb480272e9400281031561001e5d2801517420c8c00e8b81055e003c27f801b0daa1d6c6db800700ca0a2c009842c800f003c27f801b0daa1d6c4b28bad174a00545d08323003a2e0400280df055e3cfc5db86df0eee36dc39180cd001601ec5d784951d5a2ca42148ba90b8a17542e883f3000e004c1fd82890c6e1d341258ba306e21bd45d387b30d7a3f3461d401b803a2e045d2801517420abc00280df001601ec00d8da502dd006e00e8b81174a00545d082af001e13fc00280df06de006c5d9850f01cd006e191801d17020abc00284a1003607f45ce8f650a5223540038edd0e41006e00280df003a2e0402d801b00ca2ebc73d80010a5100565d2801500f6002c05e816e802b2e94007800501be0334065801d1702002c0b4802517561444289825106122ecc1508f5f054610dc2ef8bb7006a2ed425280370cca30ec00a4025801e05a40bc8ba5000a037c00e8b81004a1b547398b9f04920a64021c2a300e900963ad800f02d205e45d284ff004a2ecc2508043064e0c845db915f1745010e00e8b81174a0b14391807b00862e9c02f85c510e63e4469482a1047e2e7a02fc4a10eb610ba021c4a10eb6001406f801d1702016c104879302360caa012c00f09fe001400e800b1dca09447b282a1092a456a007c00b00f605dc0128ba5001e02f45d0400f804a2e940078bab001601ec0bb817102f2001406f80d1003a2e04157804300ca041c11980750daa163c1234043804a2e94191801d17020abc0078bab001601ec0bb817111c6001406f86ca804b003c5d5800b00f605dc0b888e302f20dbc00280df003a2e040118ba707022e8415980750daa36dc784800501a20902011c67d0009003e005807b02ee05c44718179000a034400e8b81001e036474a8023020e40a48174023801601ec0b8817902ee001406f80d1019a00745c0810520c62e94720832501062e82007c00b00f605c4002801d001e00567b281ae801f002c03d8171000a007400780151749003e0078bb7003a2e04005807b02ee05c44718179000a037c16280750dbe1ddc856859d176a2ea42ed8d9707a5003e011800f1749008e00e800b00f605c40028015820206ba007c01d1702002c03d817102f222b2002c01d170200540028bab00862ebc01184b7176e22b400780051756008c25a8bb3040e2e6400e8b81001601ec0bc818f02e214445d84023800a2eac00e8b81004a2e840118b9900f601a471f8ba300be1b546db899a8047008c0028bab00d200540128ba1003a2e04157800b00f605dc1b7805f0daa36dc6d182aa80bf008c0218baf000a2eac00e8b81002a00945d082af00ce255a011c005175601a400e8b81002a00945d082af0f5601ec71f8ba3004617146df8db70daa017c28880e7899e2ec202fc07b000a2eac034800f173207fc5cd809101b9008e0078043175e00145d5801d170200540128ba100462e641038bb30b16164a011c043175e008c0028bab004a2e8400a87ab003a2e042888f370c062eb43ba84bf0b3a11d2007c0e71746024c0118005175601a400a802517420c8c00e8b810f56016c03d800f1bbe02345d684af01b9003e0738ba3012600145d5806900f6037438d801d1702016c00a87ab0046) (ReplayFast.packedGroup 6 0x1d941524187827606ba0c2c569036e20fa0becd63090905d62b5915c82e7106c2108051091505c64f38385072e2a3a0afc15f16fa19245bf415f8c8219145bd410f895a043a0adc4a30ba6349a0aac61708cd054e2d290e30ff6175a095c65d0c65049623d866a80b7191402d4123824614942938ac48247233429088ce8243273456441138a32044c539411b8506074a08cc3b906d1044636189b0820715c48a4410182d23664029880281db095c39e836881cf14b456840d987820edc477406980d237fa06bc4790b5e2aea066c529092a404a062cf0712c9030606580d3047102fe176914a817b15fc2d184a90a3502c63a5862a811b0a5463e816906b2145c28c8943096a087406e408b8c720c7425986e4811300cc17d408180920202041c6c90b6501f617c831c80f709ac8b54075880e16c2038c41509f501be21b85e280a7014c02481aa80db15b448f406b8062007c0a5406780ca24bc0908a1680cb048c09288fc80bf0d64304405b8bde16943e140438a5e13da012c4050391008e0958f42803b136c203856b09d1006e53581a4802b0be431c401388ba18e2008c9bb0069003e242848d01f202c2005c26d18f5001e23f8f31003e44a2002cf6d1d1241d4580400391b2195a000c0071732006c6a6801b06de004c5d08003000e2e6400e8b8100222e740be8001000a037c005800f211e2e7c01d87a500da2e8c36a824f0df200547ae86e8801f006c1b780131742001c5cc801d170200445ce817d0002031c00280df174a041c1938321001e2edc5d18bab017e34a43b985ed0b8a2eb477e8ffd0f11006e0098ba1000e2e6400e8b8100222e740be8001000a037c005801b174a041c1938321064a2edc5d18ba7017e093c76180150daa39845cd401b80262e8400080071732001400d8ba700462e8c3d28b9f06f6423a011c01b174e004c5d08003000e2e6400e8b8100222e740be800501be002c1278015173637b401b803b173e0b341888a1e803700140828baf00262e840018007173200745c08011173a05f400080c70186037c199854d176e01b436a85cd203900567be80a30ff9004e008800100160cbc1948ba71746004c5cd81f31ef9004e0038b99000a000c00e8b8100222e740be80df041d000e00e8b81070e000400e8b8100062e9c1928333174a01ac5db4011800200140808ba506460c945d08ba7000600040028101174a0c945d3832117460c9c5db83231742031c0618007173200745c0800f1756004436a916109fe18b42858bb1037a2eca008c005003a2e040038b9901be0792007c001064a2e9c1908ba3064e2edc1918ba106f634ca000c0071732001406f801d17020004062800f00223d92007cb9d00262e94007800507d2298c5d34013800203140038b99000a037c00e8b81020a2ebc008c0111a75003e000800f175603140038b99000a037c06880cb003a2e041b780131742005424c8493176e2eb4200801b02022e740be871f103201f200dc00106de004c5d08015092e2ecc25e800f175603140038b99000a037c066801d17022e9408382af20e61c7c2868f66802b001c5cc8005003a2e045d78f65020a2e743e68ba48027001400886ed175d00460078bab003a2e0424b849917662edc2f0815e801f001c5cc8005003a125425184a1175e3d945db823717650006007801117420004001c37b05460c22000c007173200745c08183000e2e640018155001e00445d0837b000a3d94001801b0dbe1ddc36a8723000e2e640ff8b9b001e00445d0800100262e9403d8df7174600545cf8d9f05a242b45da4015848638b2001c00f00222e840008013174a001c5cc800501be00745c0805b1b4200dc001803d00761afc5d48b9f06de0092000c0071732001406f801d170201ec0458089018200040048ba3173601b41d986d50df239d40ab4011803a2e040038b990306035c0078007173201ec00a801103fe081c5cd8bb300361b546db90a506de0f746d1815a8037001406f801d00ea2e02008c0d70022001200ac0071732001406f801d1702022c04480c117462e6c822871e8027001c5cc800502022e740fc801181be00745c0805b1d55003e0038b99000a037c00e8b8100b62e9c1028011174a04045ce817d001e2e841bb9023056e3b3c5da8013173d003e0038b99003a2e040028011174a04045ce817d001e2e9c06f908f173e00ec00a87ed00da00243ac4015803a2e048478b9f007600140038b9902022e740be8105175e081406f805b0546374c5d18bd70db2181a008c00f003a2e0400882bb055e006c5cf82491741004600280df003a2e0402d800717322e9c10280111bbe1c6c3c986d5002a2e841bb88d4802b003c0038b99174e081400e8b8100b6001406f80110f261b5400a8ba9004600dc01d8b9f004b092400280cd019600745c0800b05420a642e280351ed20ff45d682d117561fbc5da4023800e2e645d38205003a2e0402d800501be00446e84015803a2e0401e80148023003c5d3800717320014066801d1702002c045808d000200245d18bad00222e7c125874d1752006c00a86d50df2060c778401b803a2e0415182af05322e8200ac00501be00745c0800b00f6019c0368f65023100465d3801d1702001c5cc8183003a2e0400480071732081400280df06e6008a007c00717322e9c102800501be)) (q (ReplayFast.packedGroup 6 0x93444c860b22f201045e78bef17be00040fc8e250cce042c35f889f073e20a2020c15d01de039401f82cf009201fc0408249053205e41b780df049a021c0208c031942042c24c86bf018708141bd8c8a8083057407780e500ba01241678e5f04920a64040807f1426178c0ab803f02f20dbc06f81f9013e308460d849908f2010406188f2813f07e4043810b013e1afc24c82d482bb03bc07282cf009201fc040824905320dbc07f824d1cbe2fb468c8c9d0342307c78080c3860a030a077c2cf009201fc50982490532178c72f824d1ab603fc0ab80ef02ba2f841f78bd082bb0b3c024807f1426020412482990bc609346ad80df01fe0dbc01f815701ca03bc0ae8179010e05ec6028ca50216128c35f837b05b105ee04382cf010205e4124804905320dbc03f80ff01be356c0fc83ef19ce3044251880a82bb068467283ef1945055e124881c81df039401f8049059e01fc509808104920a642f185c502f20dbc06f8d5b049a397c0ae818b03c60a9407787611ada055c0d083ef17a5055e2f6817906de2264000860b22f2042c0bd815717aa081433387f31601078e0c58249059e397c0248299010209346ad807f01be284c2e2803f01ca05741f78bcc831709241678e5f00920a64040824d1ab601fc06f8a130b8a00fc072815d092a05e41b780870142062c0d083ef1802042c35f820506f632220c5c3ef192d028615282af0eba16ac3718e51060a02820aec04902ba06846758c8517c6336c0fc8087058d05760bc836f113216ac0ae800117922f740c5817a82bb125404382af190230340fc880a81cb0124167807f1426020412482990bc6171407f8d5b049a397c103815d055630b45dc8c43188a068444c8bf70b72078c61f80e51e1a0a92155c049059e01fc50982490532178c103815d0b8a03fc72f88990b5616e41558c6117823174157c47900820fd4152875708110aae02482cf00fe057407f824d05560fbc61a42ab859e012450982490532178c44c85b922f2182c333829d86a20a72103cd5b059e02041038c4103363382103c2cf049a05741f78c3282bb0b3c0408d5b049a3d840cd814c807f0b3c040824905320dbc6ad824d1cbe00fc061830502ba0aac1038f61033633e41928ce085570aac1938bef1a3a328478081a118410aae6708c8317be068415b415d9ab600fc15782cf009201fc50980630196092414c85e3018603fc06880cf049a397c28f815d02a2146482b860b04ea0d645fe82bd018e200c23285910b460aac199832719a10aae1648d1e840f317c1938c4082bb00fc16782490532031c1bf8c5f0666312a063c249059e0dec14c40c384920b3c0618298807f09241678299007e030e1a88e08807f031c0618049059e01fc509808104920a642f185c502f20dbc07f8d5b049a397c182803f040e0aac0ae82f107de329c0d08899180e16e40858c9b02ae062e0c5870085e3348c6528bf103423c04612415d818e030c0bc815c8557321c15582f0840f00fc1678a130102092414c80c30b8a05e41b782f30a0a081a179c03f059e02041248299060a0dbc6ad824d1cbe0dec193833317b631fc6698f010342302a01fc2f3064e0ccc167824905320c146ad803f06f630f201fc3270666030c167808102f2356c1268e5f1ec2064c5ed8c7f181600fc0f1870e85e70b3c6ad824d05e6311c6438f6107ce335a179c2cf049a0c941798f6107de3242179c2cf04920a641bd8c5485e333ac5f28c8703423c0460942ef859e09241bf829882bb0dbc2828d5f02b90abe1578ce3065a3312157c321064e3332103c2af02b903be103850b1b7a03ba16cc1f9040a323216acd1508f22fba169cc9b08f22f5215ec63305790b2e68d908d1a2d0b262818a21169a0e644c042c787ea0b0215ac2b5190d0b0e161838f0716260a161c963073e29e2160c0610946376a15ecbfd06350aee15d838b073e244a15dc8e5071e23a20c0c1f90302055a15bcf01181d0ad60068ce2856312646eb42af8946357a155c1f50a0a357a154d083029e1702111d0f304461efa14fc26d18f6440a083c0790466041a14ecb0716010a5e17b8634852709a41b6429187ce0f241f2884714850a3e16b86ef0bbe2d0a146c0931ac10a2e10a83b1089109062b98240851311cc31442878ade15ac48d428584ae2fca13eca710ada15ac496425f8932355203ac56b080e44cc03a425d8a02140c625425b8916413c2424251808614bc0e481f7049f0ff427a424d81f63a82125cd450c6505b62c0816c848f2f14409424585d618d2120c56d036e13742a983aa847f354c28c423d84be09ac01a42379af6053a033c06711ba049c45d4225a22e281a111cd2f1ef5088638491770742241210dc397129d086630c8466842715e410442119bea15c4896420f85aa2ff418b420b867e14e2104c55d1dea145a101c26d22f908065bc8a3883fb07f41cb88be83ff434c4ff41fd91c20e5451d411d823a075a0fbc12f027e00d20a9c5ef02a503be25085f0801b03bc00641f5830220520f5c0ef1019079622c90fc821f041408741d98092330a0e9c08f1c6507360c98d74839314bc27e41bf84260762010c619004103e607c8482837b406c35c41bb8d621cea0dcc3b7208d048e0918a84832f0ff427d418f9ac6419c24540f581ea3c3a0c6c7ad0f15056e198815a8317) (ReplayFast.packedGroup 6 0x4340ec8d0a821b0a8c0ed8123088e0f6c1b2861b0b8a09040858109182a0db40bc82d105ba0b6c65c88611722334c1918f5b007203a42728c730dee0434094424182460766084853102b739dc5764123888e056c30f804902460f340ec80f704820bbe1cf838f12bd07660ad861f00920764091c44707b60bbc685910b024604e40d342ef8a8204e417c415b888e056c1e682fd04560bbc07b830d1d0a2a0c57142fd86220bf40ad83cd088e0f6c1848d0a8623056c1e684470bda0c240ec424195a62a84571824115b90c2607b830d06120e3c571911515b90c26529911514a103de07b891a83b30f3422381d885fb056c28f83cd088e0764177d11d05fa07e20ecc30903b20bbc186c56d0ad22b1a177c7d10f6a34bc3eb82ef15c62da456e41d994be294c0ec8a50861324a448f891d03b315cc3f941778caa03720adc109088e0f6c0bb815b0b0e442c29d8d0914aa0e3c1ce415b86ae2e34137910102720a8c7d5822f056a07b41f981bf1b2a069406d813103b20b742f280050882314c6898cbd19fa0dd40ad4307876e08aa0d3c22f03e607b472f81bf034d0be629d822f03e607b472f82f882ef042409c83db22022e341658357060e442c29d817705ba29542238d0b05fb0e3c17e430786ae2e34137910102723eac1178d35056a07b40df8f5b034a036c0228b8f08b63ac482c42fd95a62bd48b38ae30d3a03962b280e485f306fc0d242f580e200d2179c9090ad2294a152c33f01b908d61528a7c83e3034406d823482af055c0f842f1936a095c50042ef9c921aaa16cc3b7154106be1db8a9a832f065c2f34177835e06ac113817685ab0e3c52e42d385ca3abc171401186ae0042165c3b707822692008c147171a09bc165801105a6156c06780b51a69006e16e801a845708ac55042d3828e004416082291b0d085610a8fa8851b0d8457040f79252148448e40b781ee02da06fc0df0519094606f8250847b037c11e420b81be082a0fbc0df03ed040606f8100811b037c04642cf81be33a2165c0df0e9908ee06f823a8023037c00842c981be14e2163c0df130d0b0606f8f68857b037c4b842b781be0cda15ac0df15650ac606f88bc855f037c43f42ad81be38fa155c0df1d65037606f80dc806b037c01a42a5872e3ffa14cc3bf140d0a466b185ea851f15b42b5891884ff0d440ae425f8ada24820eac1d50abd09362fb86b1080e0924344868b1f7616c2124c175216101b62b2806c84572a6c2fb8a9e840f02bc18e42058da223ac33641fb879231f20fcca5d0bee297a0fac397140107ae1cb89f483c72b4c0c9c38f149d062e2a78ad482e705cc6be418195a6215457a417b81be30ac01a415d872e27fa0abc81b03e5017620684f4805f037c057831d1e660d0c7a181f100ba1324695845708aa00bc6bf81c6805f00bc17a881a821729ec7ff81390213337446b838d14bd03be31f833a81cb16b45fc40df81be03941a9854281cb443443d838f1095037e886887b072e20e2063c2ad1711030e31f866a814716942f785b0814331ac1ba8c28813f057c68940879d0218e2040c5332339018e298822a80c3465c5bb910f16fd017604890bc80930124516907715e5012658090770bf225ea020cbeb18b632647808c1c8013018c0248249059e01fc14c80cb00120a3c02083fd100501061a8827e80130924167829906a2356c167804900fe03440048a130bba0924067824d0102397c13d80410d821b0c357865b034214cc051831b05f23ff42c781d507ba1b0c490829110b101061678e16807f14c4363400d8d4a168a004c24900920b3c14c807f1426171404080ff01be356c1268e5f0bc600fc0ab804105de0024030805d092a003404f80a1187e30c45dd8667010e07ac3b88fe706f63122050c2a5014237645dc87750561027e5e080a118b9003624a800d0a0a10bc6ec8775097e0b4c15884bf190211e45e4405d8b8a037c02e8c35192a2f4465283f5010e0b043dd82d880bb17140bc836f01be017428281f50e021d9416584a3203e372202ec5c518c22efc62c8087058e07ec3dd8c4e80130b3c024807f01fe00241268c9d1ab6337c06383e919ed002602482cf00fe092414c804105de397c6ad803f06de03fc06f824d013e2ef45e78bef17be01740fc8e2505621dd43b88dc70f2600240c0409f80920b3c509808104920a642f182ef1ab6055c01f824d013e315c23c8c3318be030c04380e50cce097c43b86c510c903960bc8c4119b2064c23c8ea3181d030e04f8049059e092414c8d5b1426178c0ab889922f203940fd80c30cce31047b08cd081cb0b3c1248299049a0dfc61940c3813e01241678e5f04920a6403f8a130bc6055c07f81fb0186315c7b08cec818711e42478ac0813f021c02482cf04920a646ad807f1426178c0ab803f01be093402e809f1942320c64984990cce11e40618e26813f01041678d5b007e093404f83ef0569027e1678e5f009201fc06f824905320dbc0408179007e356c50985e302ae027c0fc805d010e126435f879302121c343b88de903b603941588c0e81cb010428f8049059e092414c8a130bc6055c07284f521050396167824906a20a62020c2cf0102356c12680ef0082068467083ef193d01060ae80ef01ca01241678e5f04920a640408d5b00fe284c2f18157007e05e41b780ff01be)))) (q (q (q (ReplayFast.packedGroup 6 0xc8463d43c7845e04ec29a918e878b409c2e143b98a8a29ca1d9d015058234aa1d8cb3f20662ce2077ca59133e03bc52e43af94ee29d407789a086630cc43da43ad87860edc48343ab87860f0447641878a6a061a14fd0e9053d03b61e280ec857b0af413240638b02018a1d4c3af215d022e0458634874b0cb454543a38ad2282a0a4c3b702910af61e582bc8737029c82543998606081a124d00f08d2036c79d8248872345341c8437d86fa29ba1c8c35102190ac6158856d0aca243a158ca690ad2243209ac13505620db2038c355026a01c415a438788a644421c0c3b7077e27c21bfc1311f0a4652188c56506210df659f89c1206a2aaa1bdc37b09e10c5618a8f4686f713b42b584db1619061626f857303090dde1378f7e86eb0dd447d856b11f10dd62b6856f14110c5e506831686e70efc4804371815201ea1b0c87305cd0cbe349832e869f435c5aa4349871e0cc21a3c3c3078223c20adca6d02b624421a2c55d0ab63bd4893851a8287050c13782b4868716147fc9194867b2e341ab8a7282870db40a182b4866f0efc1e089928667014c1404331866229842b7890c866315b42b5890a865f1a5434b8a74865b0e5c4f2432b93ea15bc47b432984e22e32143c52f00ba07dc021406d850e01b40df832904e20bba14ec56d05390ca6424806c861b29a42b38a60821b1a8c086406d850e06fc351835300d90a1e0df89e0842301140f941db867e01e417441d983b628620dfc397037e0a1c10881d886130a5419485e6837f0c340df85ed052a179c184832989760c4a193c4bb06410a1e2f9828686472c6c2b58b2e863712045994309861a06fc184827104220c6c191432587fa1462191cb070be607d218dc5ed052a323c1ae831a864309cc1318034863702142f68c7b22f609cc01a4317a09213a4188c56b162d0c362f681bf061a084480583971e490c361a88309037e17b41a44309909206fa183cf590a950be61cb82f885fb07dc7e442f9874222e2179c16507ae0e0a0a6c37d02990b662078417045908e606880db04710b561cb8a1a853b0f1c0938f18851f0e5c511428786a2280213fd17f16a509262ae84b1201d091606789ca848301440f941498786245a09ac149026903661e180d8846b0e7c1d088aa844b3fdc112422b9fde13da112c41f09e906fe0df82118d8a07e61a88d3883b715b447f41d98d460a720c3c22f030d06fe1cb827f0d460d441124115822a075a0dac5790a2904d609a80348367132c0d7cf331a56435480a415b87862f1a0accabd080e2b32094c9f70aca27ea091c28f050e2ad2086c38f00220e5c1a989da802301b457686c50021042e29584f481ef097c56440e58af2145a036c01100c30e3c3628a54807f2b7c2b98ad6802300fc0088aed046a01240844011846a0e3c008404982823f22008c01100da00fc52b81f9088e012428f84f702820422024ca5d0d2224240248cb70ade0182008c38f007e44740fc8011028e464a008c44707961fcc2b88109073e34f4132895f04d20984008406d879a3c5c1db803f035e051c1158d890a3e36cc3eb879709f6101479485b6807f00fc11a4061a196366c31e810c807f00fc072806115ea2c0452f8aa115a61a741ea80f70e9e01b207bc7ff0d661aec79c856b0c7a2bfc80c8ac280db0f5434e8df5075206c4175806d0ad62bb456190ff00262b7457f84db1e72169c7d2406da07e379a030c0f7212a01b401f80e504561a4403090b50ada06fc1ea87d11bce1d1c1084061837e0f545798923025215b43fb86bb1e7218f403087d10e8e09141d440f7832600fc03680e50216048c28f852102b603dc575821315b503de1ea869101ee1d3c3ff86b30d763ce4147856d0c7a406449240f787aa148429386910a8e37d41d481b101ee15b45e3905d036606d46f38743094a19141c885770f1a371c38d81591b7e0de207bc0f721fe24820adc51f14aa084c52841238a3e2a4c54c852104262a52085c10b0d2236cc3eb87d50e9234bc0918a4f15a2246c1ea83a91e722dcc1758acf050e004c55a41239b661f5c091815b178e249a0adc3d51b3618f46d987d51a5e1f5c3488f391f6e2f1c4929019051d04a65658bc71245048e5e3890882172a4c48a856d1f6d01b60ad8193007e048c290838f0a3e2954036810b14a1048e01f8447223a0b5434890cb1b3618f409182490325048e1c7810d94b6406452640e5879a0b64183803f076e2a6c54980e50a3e149c2908a9911922a54085c22f027215e477381f32166168a072ca450d2e2a7c3588db304921f5c5488f27080a111c16590cb015e3f3c54e406d949e149c461403f888e00fc1e6810b02b600fc22383cd02160394353838f00da0f342238a4f14ba29145298909021a13740db87f70fa21aec79c87850e8e18f452d85551fba0eb2036c06d061a246a086ca4512120bcc5b940e5888e00fc1e680e502172b4c5508ae3125201b474240e5879a0e3c024c2f31f6d00fe072803f0a3e042c08481a71f7d00fe22383db01ca012430f81231a1600fc08440e5821a039428f81d9021604240948aec83b3147c0ec813902522bac2fb8ae483b3426c84a41bf83f2295a072c10d060e03940add11d071e07e2072cad315ea297c571869d09ba0392086c10d0a3e042c084815b025308bc0f681bf03510436091844707b6) (ReplayFast.packedGroup 6 0x44e43e787b3065e0f845f48cf5145e448423b80e70bde2af2042c1350d8204d403a80d716a20954010804307b6021432b8289044b08945b242898cae036489c844709a2106c1ed87cf065e0f843d98d0719ea169c1448ab8810b03640218135004201d489c80850d661d3c5788a57153640d44d94085826a184c06c8043004201d489c80d704aa111c1c6853304de106c1ed87d11a5e0b0c04282b500620b34723912708be4442166c03f1b162952161ccf32242264456440d7826a01d41ed838d06da04f405c82ff0d82035c88984470543195c19781111962332c1858be881af04d41aa836d071a068406b81e18d5a050615082e481af0db41c681a1026a14cc28f86c100ea047c010804301b20f6c30982e908563bb41fb834d1eb2111c572858722721f24359877d0e9e035c574803f1f71035e1be80e706f501d61c68075018307841b6813d018101d61c680d7006604d403a86c12226102a03ac38d00ea035e1a2826f1f7a0ad203ac135071a14cc22380210086106c89c80330d82134403a80d70586050423284028283095457280d908961a241a340d787b6184c204858715d600fc2168d0f1a0a179c33482cd19a901d6223801f026a008402186c100620e34299851f01b20db408f81a1028201d406b91390f921f443be8d2f16c242fc1fa40d78042106c89c80d91e56035a03ac58707b6008420d913901b21f3c36880d700ea073c17d8cae80eb11343e88d2f0f921e6403a42fb8b0e16bc0e78cf080eb16c407390bf165e01d455e40d78b0e008400f80b900660f6c30982e9066a0bec31a863d15d600fc337866d195e2f9c06b8cf0868b0db4096813d06aa3ef401a4135885e04d2123c27f03ca00a415a41e184de098418888c6826b0d541c6836d027a04b409a8aec8283391c04a8465056904d60038011023b1704160808681830c44043404381b20f6c1c681411a7a09841ab834522d2292c06081351376091c3b79171023a010c1ce858718ea305c5f381e1126a445449c424793761024723845f214103060608246868b0e340a08d3d04c2001c463834509f50d1e1a38de7089616941a7444d8d1a169478c8b2e868f1ef45f983468897447c3da81cf0fee379c6c5869b0d3229d2224c42b06c1110e2d2911e871b0e341d7c6c30211083610683ae88831b0c008443d9fca403a1c6c38d11a1060e30986c682ff0f6c22388d1030606240bf8b82830730bc0c18b84871b0e3452a4439808e396407e831e8867044c2008433086e04aa218c6c10a89107e1a982b50112107a217c271002110b66b18086881300c4204442b819e0d32214c34d21390b0e17d82c285a70a8416944278b6e3d042038b22883f0fe415a427f83ca064401a41cf84fe073a205c2fb000510262328e4687f7228c2b685651149087610e912287f3116c31c43f79b4e15721facb3710222d7213fc34f0bde09fa1f8cffd08050fb6229845f0759011e6e68db9008e0db21f0caf115ee2fcc57e43d595d22bac52a869d0e5d0f4e5278acf1e8a2a4a1e5c4871591089653f8aaf16c63d144e4410b8a56042c1fe8224878f0c1c7ac825a877b14740ca8514875f0d5c0b743ad88d600c423643a7874e04aa038c3cb00e209921d5c3cb00e10e8e6c4841a872313446b184a9091a029426b434580aa02541ff82b48663177417042c39ac60b0a197d0dd20f90c4604a845b05690b160bb863308c20372161cf750c75000e0018634813721d442f88571062203c04d886285670eec01f900884eb3dd42014185877a061202bc2c5057e0acc655405580aa015c1b641258c820492038c40d00e108262b685651271073e5a5857316b10396298816901c9069e188888c8327159c2b7893682b70f542b783a2821b043447e856511f504362b68569142d03be3cb87af1fa6225451740a98ad2159c495406186b207941164007800e0e3c52d4007871e337403686a31cee04341f681930a62018405480ef000e0ac42bc8ee71f5a11641048445039e056c1e983530c29056e34881a702b61f043fb86bb14ba06e61f2866c82b71ebc8a1815a834f19043248a8881df02a41c78e7719ba064c29883ed037102a61c7810d13c2001c05483e707561ed407740a9800e27841c783ed01520eac19880ef8f8201841c7806d01de0e4417740a9871e001c4f08e7719ba064c29883ed021a09d4403834506a60db420283ad023e1f243e8877d0e8e06dc27784dd14a5001e4f08e7719ba064c298810d0d4608bc0548139065207cc0038353034d064e1c782c3075e064c2b6890883270fb40c942c393c20fb41c7806d0d460ebc19783c7075601843da8cb70f820b0c52743c793c20cbc1d783ed021a0e3c66e806d04ea0f9c403836d06a610148e08d7b023e04f41d682c11c8e1f9c65b877f15062c5452743af93c2043473b8cdd045e04e419481ed03e63d2c860430d9aca0f1a0dcc1b90af20f8477341b993d20c320dbc90d148e29a40db81b8858714841618391075d0fb673b8cdd00922782197c6950d460b0c1c8832e87d32cc42b58b1c87cf09d48dc8fc7218a0ad20dac6a3002d001e2988ee70af2001c5ab40a984ea3f1c298822f065204e436285bd06a607cc0d380a9204e01a40da43458af20d4c1a243c387860aea1f0d1270a290f7e00b86c687af27e429089f687ab23e42b388fc87a7)) (q (ReplayFast.packedGroup 6 0x11941f98033001e17b409a803d05ba2e3421c840a807b1344007826522ae0f6c1518447007a033412a826905960122066c36d171a044c090403d9a062e4467c8cef007a033427f8587007e342209ac6ad01ad027e01d87e70efe027a08ec6130bc5035e1ff80d6822b03c44b3801081e318340084047801e011c04cc143013231e2023c00f008e02163608084808f011c00784b701e2196c02a84b702560ff41328055086e444c29e9101010d03c602383fd01af0044064c2710b81015604a84010285011e00780470192015436086730cf2122c047814320620042038c7cf08462fe43cd84e280ab0324023800f0d8e008406b86570c2601c408a80550842003c02380c90d8e035c32b8613022a01544de911300e217141ed803107e644442f38307092212e41d9811d0ab604d40bc8b8d233e0024223803f1a0a2e4c67d8d0f19aa03c4722413586fe14f208ac657090a12b488840d78042035c02a83ab084200cc01888c704d20ecc0878f3281af04cc41e896f0285032602380c90d82003c02380850193003c04a814308b6116432b86c70c26035a023c0c90d8203240108047001e04541bb8139231a106c2018fa7056904760438f59069904560648021008e003c08a805508360e8c70181471b1a0a4c8e280eb03e63e6c0438f58822b31e420181428223034432e40eb961e206c7c7855a8193003c064810881c701140d181f2810b005c00840478966038c3608085001e011c07186c1171a04e488080950286007c259853301d647147a5865d006244442f384650012206c0d240eb81c61b0425986130cb9038e007804701930ca40084047808e003c04a81430066032443c84b30cba011c0078095028600cc06482690872038c149863d0c26179c18e828303d205fc0a880eb0d3a2952075c4470d761fe43a2837914a9038e023800f012a050c1ff88070021011e02384b302121b04042d1130cb9011e007809502860ffc13280e3008e12cc29f858f0b0e1b042328130808f003c04a814307fe099401884b3077210c432e905b012a050c25986132222119446f8def1ae20dac21580470109038e007809502860ffc132853d001e02540a1801f006214745a2820d02de033c4e240d980f208cc0d640a1871e0ac2024c03b0086359c024409f8846204420184650519003e1a9800e809316dc21390a7080e2af2021caef15e6131c52b403b959a2b442638a4e801f0e341bb800f04d20a4c69e811f0076119c0aa800b1f8e201c01083e70bda01cc15a840507fe0ff4694809f0c6604ac024863d01b612e408a83bd1d52010c22383db01b2078c07180a118a230e412e818a81c7297c2758a5081b3111c1e684231b362b4a04fc37704d20f9c039835506050126024863280770e34007826905260c141ed817906ca0a8c00886c101c6036432b80eb0d5e111c1978cb100762e540ce82df013d03ae007801101b204441c640d981c60e341bb800f01b2216c15a83f305260d5413480110d86091c08a8d3d027a1b041ed81790b8a184c889919f01ae42bc0cf81a1032a0eec18c831d05ca087c0e98491086a178c2018307080a111c57483cd15ca00fc5408b9319f634140758e4481c70e341bb800f01b2216c15a829306aa09a400886c3048e045469e813d07361b041ed831107f2416409a811d025634a42028e2301b608e425c83bd1d52059c35781ad1da2111c0718aeb029209746288a5482932d245a3814921d5059e1ed83cd05662bac57290eb14b104d688982c5033e06541dd821e81b30e34007826900221b0c1aa837701b204b6181807281b30e341bb800f04d201cc1498d3d0022216c15a80d91a521b041ed841b088e0444357811d0c6611942008461025a3be416f831e825b0a8c170833f055a04b42c3803f195e33ec6788d111e4632ea096c167047d04763188ee10cb904461aa829304d206840f040d98c26444c8cf81a108360b941f88d631a6618ca04fcc9107de335a042c33105d101ce872831880d3186c002809e807700ec03986d70e2609647c08243197e34a466540498256036c25c8eed0ac5003e00786c5071a003c0248377010a03040038069004209c48dc8a4b01b20ad444e885d1f2a20d2082d12107c1036605c81e5056a221c2b68812817308245968569126502161c6800f009203641ed8377017201a4010827106da04b41aa811d000e0c0413e8a4b18f6195c0af8be9199632c43e8830b1a5e3dec4eb4075a24235a44c88ace80d311040074043869209f2007c1350d820e341bb8043026a021409e8075004203640349113020a01d409a838d06ee010c042813d00d2444c32b802101b20f6c3e487cf0f321b44223832f022209541f08f6b1fb61014222800e8223044465882ff0d5e2bac66585ed235104f641b81e503220ad2082c3d115de3e5c578406980ea0e340218135010a01a432b853307b60414130826f048e161c223803f065e3442082c13500ea03643e88d2f0d661d3c3e4877d071a010c04280690a66147c1b6811f025a04f41aa827f020a3c644089080820b0df40db8549076101a601086131aa201a4130826f056a091c06b800f1c460f1c2f140d79aee0e1a034c36d027a06841749189069a0344082911100d2123a042c135004201d402180d907b6035c12a876f16a2021436091130cae111c11286570836) (ReplayFast.packedGroup 6 0xc08a813d0d46252c00583a50d2627740b889df0ad6001c1da8645088e3c5c7d9401b9cee04f4001811500da1a8c4a588b313ba31ec18689df0ad61a8c1d2801b02e102865158a11143a0284501413d836a000a050d1c30aae2042045d0cb21f22502001c1150d46185400180a1000e070c63d813d028604e41cd851f000e170463d800f081e43147de81150d46022c01a88b316d6058c28d85810afe03720a1c5c10006104c0a1813d800e31ec0e185c10006104c0508405022a04f409cc45d2032005409584b901b60752001c1150d46185400180a1028e04e428f80070b8201f408a86a3038631ec0a4821316d50526003807d11ea1a8c1d380d11e1e0c7c19a8349065a05c432290d8828f000c09c8143822a045e1cb83d6800704543518615000e170420880a1218604e428f8115038631ec00183a709ee045c0a140038a3e000c17b8d6b022e13da0a1c07d06c6391c14b84630cb904e635181150c2a045403681c318f604e203ed05300a201f2050c5bd022a1a8c050860d0c2902862de80a10c2e0bba07dc5fb01f606a2050c1150ef2001c2e08fbd0d46051c3488143081e105c0a082af088e0cb40b880a10c8a3eca0a1c6a30d22050c0a3c0070b823ef42088419055e102c12980028037191400d8994828704543bc806d06920cb40b886451f660f943e2414188ba40640958111095a096a09ec6a3065a05c44ef818d20823f5209cc6a31b661f5469787dd0da20cb40b881358c8a06e47bd41219cae07ca08ec9a7154a0cea08ac35100120bba045c2f70115044e04780cb18c504260048e7c820b14bc27c404f809e0c52078c38f12c103be07789390ace24b2077c56f0ad22c62075c4071f6903a615b848a81af1f4469781bc819f1fdc85f40cda2123b4c0f7400183ba077c00040c98b6a3dac2d28b7a818b276454089d28183006406040c394822a4a060c02d084204ca05ad1091b1e1572004c3510011029658285650ad62c4a04fc3a107f502663ec80c2811316942ec4085897204aa037c645067501a6021833b135208c44df4055897a03ba024d1390f69011e7f29016807b13d41158e28807715ac7d9401b87822242007cf371cde18ca004c0090d8a0d4c00486c30076006c32b800f000e0f6c52580690652042200dc03b0012003c7de8143003e00f4023910102722e34117801b018204d2023c3af001100f60078fbd0286007c004803d008e2e341b6800f001200f4361803b1f7a050c00f835706aa0b4c30d85c123720ff41d384330b2a2dc2023c36b04d20d5c0ab841f238a02d40678d9480770d4c8a6803a803704e45c6822f003500f67d68ee70af2050c20090fb068500ee220800986a60022010c1cb08ca1582004c00f0132003c042800880232a045bd40098066011c007800920b2004401d8089004240c4223832f07b6344c1128aeb007317bc57340218012003c019804720b200ec04483db0042103c112804700124164007802100220eac22385ed07b60cbc01c803d171a09541ea403d8a7a0484686403987b60ffc82c811309fe0ff41518d0119fe00f416d82dd06d6335c5ca8c19007203a4062403d87fa1ab419e4021801e0024019804720b200ec044801107b6044c0108225008e002482c8011088e0f6c01e832f19e900f61ed8447008e002482c800f006600ec0088113004209942f68089065e0b2c01e804904aa0dac08284e7183101261ed800f00762e3415080a51cb210a201ec03d15a1010e59d90de807b0f4c4d6403b84d20e62008c047030601bc004914d001e004408e805507fa0e442424009801200f41fe803b12ce003c1328033008e012422380d707b609e419782cb19ea0f2c0214049807a003c02a80470c65002601e83fd0076259c0078047002210d421b83fd04ca007c01691130bca14f48808139171a0b1c8e280091e9a069201dc00f007a011c02a80490c6600ec8808293088e0f6c13484390066071c0f4832f172a32440c488d08077003c023803d00aa0ff413280490c6617b421280330602111c01d831b06460fa42d485d70ff642fa01dc00f008e044c01082650bda111c01d8255059601d4021403b84ca0db41ed803b0542079c2b040498c2603c201ec3db001e00f40038047022a012415e80210652292c0af80cc8093003c02380490192027c08a801f0062106c1d18147189a0a4c43386c71b1a4634075813583e6011418a8360822b047436340c9807a011c00780c90226008404f86ad0745027e024840280770f6c8ab84d1065e027c1658d0719ea332c01d8043132211cc54b89aa8227001c1ed8a4b0c36057c15e8329019b15144418d0c8193184c08a860d083617ac1688c4c8093011c024811d0042003c1ff8265007a00cc06480cd01af09a4880843902810336222809e8193011c024811d001e0ffc132803d07b603241348293220210e406681210a7a111c1978d0c819b0eb41f68585068639a410582e1041e07a40bf40c9808e012408e8021001e0ffc1328445007a027e22383db04f20b2c197803b00863f6c4c88cf4809300f40038aec807b011c319803d01ae42e401e804701ae047400783ff04ca11948ab8049013e09a48808438813f03248ab8031008a0b2c04f811f02ad01260648265003e00c4019814104d20b2c224809f1b2a047c8e2403d808e035c08e83ff0192))) (q (q (ReplayFast.packedGroup 6 0x59c2d580c1029a03441ac81bf022e36cc3eb88f5022a058a0b5d0cf0caa05320b3c1bf022e36cc3eb82f302ca23d41c180b502c704343da414d856e037415280a7020d042e0048117037e001c0c1825503d6042c0a6415185e605941c18ed30359042e855824d2191027e35185ab0c361b141ac8009031206fc0a181170216027a0a6c1171311050e08e8611052a04ac883853500ba04c4049809501aa3ac486641318a6a0174098413d835a04de03b822c82630d6c17e412d83ca0d6c0fb82f48257002469c8535000e095400481bf0b5613d41ac840511ea011c0968d68815b002469c4059815a04fc20a8058824b103482c845b04e904762d586a30c3600248ba40f98f421fdc07c401b8c8a006c1f583e30445006e322801a822b3eb487a80dc803743641f2801a821b0e5c086410b872e0762007c0090306001c12a81bf001e001c12a90c906e60f8c5f9400fa23e35a42d28397001d03fe048802d01aa03fc099410988ba05ca010c02112dd03fe0b58420810b021431940a59ff2029202ac6411e72049402a87f681eb04c411d90ef1a5502ae09b80aa81e3240c2b68a1c8177095c69b40659cfe333a003c0bb072e000c4ff800706a20192026c04d038d01965ff80bb03d6001c1a88d3900ca02ee1a8800680cb067c0038359000e06fc7db851f01760194001815120f203d41cb81088177001c0328183037e1f243cc80f106b202ea078c6a312a242ec4ac40bb800e06fc03281830f921e6407f8fb70a3e02ec14a80f1022d02ee00381bf00ca060c3e4879901fe060c0df8fb70a3e045c0b480d90a2e05b427e857f017503fe17c90bb22690196003835900061a8c032810b025a15bc07f822082172534003839700ca000c83c810b052a03d44f583cf01fa006a085c06520f2001c1cb8003037e3edc28f80471f3204264f589fb11ee06144fc40f582160722032c007030625341cb8065037e03d2032c1bf1f6e147c0328fbd02d205b427e914901b212d406e40f182da0f7463e40078d46001c0788009078503c65ff8007873e0424078810912960d4c3518d9d0576001c2b7801b0fa218f43a3838f12ba18d4175896882130e5c004918081ff14d421e8fc881fb18f486740f9a1c614042eb40f59f6e22d44fb409d81fe1352018c0310139036e101829e8187042473840a59f8605ea050c2d1041d003e50784071435000e08a800f0006002c4a6400d81ea3c3c07c800c80db1a9483f4003822a000c0078067129901ae3488841196d019e895860d02860a5417280fd0699003e08a90790d46003c03389ef07bd019e03385c080d30e5c0b34067822a41e4033800f0006045408b80691a71019e08a90790d46069403591c11af6003c0338003022a01b43518017045e01a40c485bd0d5618743eb87dd0ef61e1c3688359038e030c05080a51e2e3eda052c13d0c8a0292061cfab045e052416081b70afa15842ca857b03ce0a940a681a880d71a8c00780170d8e1a8c001800f002e019c1da8fbd238235ec202811500da062c117818901b60524355811f05821f5c3ee87d50c6604ac3bd86d11a5e18f425c817b027a13c40614067822a01ac007800300da05bc69c8067022e41e4034c22f0369019e1ac8337238235ec2028067045e06d40c486ab196e1f5c3ee87d50ef61ebc3688d2f023a15c40348149036d01a60d3816300d106de160855a823b04742b580431a61047635587d51a5e1f743688ac11b2604720dac53102d206a4192830e82df06d400740678d46019a035c6a3001e005c0b7806a80cf0be4428856b00cd06960078017220d04f609e81b9034d05ae00c82c702d505fe4a1834c82c715942b589b9062e02944f180bf1545052609b824081430e5c05040db9af607cc0f68f2f0c6604ac06d84b9045101ae8e0840a801f1a8c0bf86c702fe058c08a8003001e01ac0368bff033e06243e88d2f072e280c502814907ca3ce20b1c00f02c6000a0cfc397065505fe08a917482b70e7c1ec412d872e056a026c04d0259058e7de81630b8101ae7cc806a82cf265c508806f141d027e47a8cb6801f045400781890306000c036811700fb063465b400f822a34e4007817f000604540d2907880cf1ed43eb91bd0d55003e08a817f00fa23d40c1806d001e019608b8fb6801f1a8c00785c1080a05fc03e8003022a01b41ae86c700ce062c0cf809f05f2147c34886ab0da60192007c5c1080a05fc03e8003022a01b43518f13038623040078167053631f410e83dc80fb01f42e041a58b82470411b835902e23be40e3419f8b8201f41ae818b00ce0e9c0f8857f0b4612b412540679dce43fc79b8b0b03a10196278904900ca019c452418d86b223d20c5c5c10a62003c27e417f82fe045483c41898d2a1a4c147417f82fe17020c1c39706e905fe08a8779000601b411b91c11af605fc89c81230096147c7db417f9af6470408a8237000601b40918531009505c60b485310355059e08b895102ce15ac10d416f86b2000a091c1170d22048c3bc8cb682cf25444a987df2021058e20c8157882208b20a8d01709ee13d41ff82488297104427a41498c821f120a3c61d0b79050e3068bfa80d731dc7fb852b00d602740a540e38342038a025c169035613f40258e00827b069c87c80a480371a447d94003822a1a8c001801b11660c345b5401b8036) (ReplayFast.packedGroup 6 0x46dc2d58005004203bc06e40218a6a047200dcfc9027e0a5436189ef001246dc2d58535023a03bc00d84f50186101407d85ed00a5006e2d58535013e3f244f7811d00360024010819d039a0d6409e84f507fe021a010c009052a16ac03282e0803701b41a64015800a0222008c0250d820044013801b00423e6409f805d0012003c030839d127643c400a40258022006c09f80e90d8d00867cc81250181006e013801100420174007801b004a3e6400786c106b245c400490f10f923604097811f146e01447238249088a00cc57f8fdb09e6046412a804c804b1b040608f9906b21024028401b804e3e641ac85ab001e01740108011004e012c097800911ea016c29b91a5008e17b400d87cf0f3601cc019804d004a13d2039c12f027e07dc11e825300e5016e47a917100a2057c72384451fb62bfa025c12f027e03047cc83590066002447a84090036014429b91a50bda13d420282c10c6618f43e78fb50f360d3c2d886892395009e0108011018a0a5409583410c220c4c2f38027049d005657d835f15fd00460848021015a016c360805d0012003c878801509f645c43e7879b068210140648255225e17b47da8010802b0084056805b00961b0402e800f002a13ea028cadd12522b8c0c28aa0802b45c400490f10b56380c73f8051006a0b0400a8633081218f41ce80d680a3014403d405b86820a54308835d00b60b8a010c05d0012003c04686c10042037c08f893b0ef21f246c080bb06d228da05dc9d104ae28da010c02100ba02ec06fc1090041004e78e901900263c84122821701bd0236010800f00ba02347cc80090ef204a4096811f027e042c074c53701d1042e2d5893b000a042c12a811b13a104b6007805d004204a40468f99001204b48b485870ef216ac1ce80050c361f3c613879b02663d045b641338b56001412a836702362672096d169127504a605680bb827e0182056c4f70a6e1b1a046c08d06ba02b4094893b0256184405d89bb062504ae36381298a6e444a062c35b039210dc0fb4053950216ac02980c4824316ac00280dc804316ac02e80090ef2041429b86c1234a444c2f6811d003613d42d584051cfe2a041ac840b14063ed401089d48037064c00d411d86b2011a085c7cf0f363d0439f8a3e81bb037457d40bb827e00242d58295011a184418985e700660d646b18281201e02ea082c00f15d9012e1ad852f020a00c402540dd8f9e1e6c7a0810b136d02ee1ce858700121de414a835d02f20a8c1b782e505c601e419a85e50bce12dc1ac80dd03ae274451b816504ae02ec61b8cad1cc631a2044c0891f6a275a046c52f0119036606c82e48237161c2d5839d0c3632cc085c257140d04264dd84fb082a08b206cc19b070502a678e845d010902265848fb5147d0176007813b09ee14dc576400f801e01741a8815a80bb003c00491468043095c0108b0880a72c245014021930a1cfa00dc0a91621003e007805d20f2003e1a8894d0b56003c0108053011234e4072809f021a1b1400d4089804234e4037c1690a62036411780bd2292160406e405380a60d6c14340538a5e35940b4800700a6030a010c35100422532035c39705aa266403789c68043042c0df8d390042045c0c486ab0fae1f7436887a30f2e0e5c5008f4104aa1b1404440219a72042c035800f037e045c6d987d70fba1b4414a85ab072e1b1408d899510822c1c19c867104ce2f1c44584bd025223dc50180210211046e1cb89c713320cec31e8641219e280a085c06b026234e207dc2e305ca01e41a640898b561a8c30d808881830d6c0fb40ad86b204b2035c351015a03040df800f022e01aa060c14d015b0d440fc800f0b5602ac00380658a6a019427a40ab845e04ec108818680bb002411a400f86a2003c83c402f81f606aa007c94d22ea003c14a835d005e01746478c7d06b202ac06983dc815708f4056405d801e0a5401785ab220e017411789ef018202ac2f38d631c4620f2060d10700ba27bc08b81bf02c50176883800f052a042c060810b005e14d402e8312821704ac08540ff852a3ac42f2405b832e08f2007cd390d8a34e400781690a6245242b88519084a2c1c0a981f480372c1c00d81f4801f34e4362894d1a72003c0c4802f037e27bc08d400f929a003c07f808f012a04cc2458405097a2c1c02d81f481ff003c0c4802f037e03fc08dc1171b661f5c3ee87970f461b4408e825501132c1c0fa86450112046c879411d960e429c0fa4107899a029c19f810681ff03fc02cc26b00b103fe69c80f58a6a03a602e822c801f003c00382551a7206fc29a84f5080a16dc3cc8bff033e1f22056c13705c9016603b8058805f0d444a680ad0d8a16ac351861b015a00bc00491b1013f0a542988c7d06b205b41ee402f80121a8c8d8811d013e1a8c2d5802f024203a41a081b281d316ac351811d013e00bc07f8009022e048405781bf0c360a546d980cd0fae05ac3cb81671e6603d414880e882cf002412a88932269048601786c7068219fc0d740cd85e605940668382805f02bc4f7813b10563d0c4dd822702420dc401782d1047a0abc595411d813e00240df811d13de045c0b1cdb30fae06fc004811703d605d4317414d872e27d42b589f6823b1a8c08e86110d8d050e7de8177219d027e00486a32362050c04f8611052a02b408580c18012)) (q (ReplayFast.packedGroup 6 0x4361800f001a2a8457d8b01079e1a642d2864504623ecc3fb87970f961384051400d80021b0c0068020802b000436282950002027c00a86c3001a003c543801b0bda2a8456e83cf0d3600746fd8fb2803b1b0c2b6856b12522b0c057804d0bcd006e007800d0002005454386c3052a027c5508add16020f3c34d801b1f6618f432090cf15fd006e04f86c315ba1a6c14a856d0ad624a456180af00aa03340b58afe802b000436280010d8600240078a07001e000436185ab001a002400e8005003e2c0400d80270d661d040378014804f0394361806f0171006e5508b3515f626dc1e786450035007e59e8b4113862ab41e78284803b003c00086c3013e2b74007800d000200743618ad31542003c00086c3013e1a6c14a89b7079e009c57f801f0bda1794023863d00762b0a00fc257003d009e12b81bb1f29007e1e7879f003603f457f401d8d862c0200dc47b067500565038aa1136e24a412b81270231000600086c10209000600a801d080a000400680090b56007c08280270a66006c5758039007a2b9c012825f202a12f4019403d880a00f42738ae713fa26c407683390d6900f63e787d10da234bc09a86d10e5a26d41788671067212f489e40398a6616ac00d8405001200e401e853300862b3401f87cf040a2b3a01fc033097a405407b4039880a2b342d28033097a123c4fb89ad012e095c19c80828067040c26c4027803e00742028001001a009c5758ac900722b9c56b85a509b61a7c3228fc50aca097c56f80af107a40547e78445097a2d6c5744027803e2bac004802700722b9c56b89fd1362136c34f82571b5500860078ad2803f00742028001001216ac14a835d0d8e467c8898613003e0d6402091ad0bce00cc851804c803f012c11e85e71ac610d4027804c803b000400486c7007e0074299919f0d5e210401e801f0042028c3ca8d2f031a02bc1ac80a103f642fa00fc00906b20e0200ec03f0d620034363800100120074028801f004216942f780a30f3a1e5c3bf805301f24042029c3bf14410086004802080a3002414a861306ba0144025823d0bce358c21a8e9506b220f447a4051801201261ac8336807f0004363802700922bac01c803f15cd012614a919f0c260d74024804b047a179c6b18435009a3a54027c0a70aa101366b1818f0919012e17185e5235a179c08783fd02f9012630991130a3e467c14a800906b2010412a804700e201244d88ae915322b5c32083cf05da1a6c592404996962dbc51a869b0375011e4b791ac80830b8c0bf80d8807f028c3ca87971a5e1f0409a403d8a6600de8a484fd1e6e0212013c00d1591000600683cb000100963e787d10da234bc09a4001802a0002010c3bf1401007e1df8a18803b00241df8a04802b002400a4001820a0034000801d04f216ac01080251ad2006c28f801e804b00242d587cf0f9243ac3cd877d004a006c28f8acd220a2802012c7c90efa1f3c3cd90eb0b621a3456684ef06ce28c2010c0090b561f3c3e4879b0efa2be4812801b0a3e009200ec5ab0836467c88986130a3e09e400e825500e22b2200ec295060a0dbc0ed80d905ca01dc0d081a3033617941ac82ab07ba02d410a80b3007e010200ac3591e2d0006007800d0002005200dc5ed0d5e001200ac01d079616ac004884100361abc5908014803700242f6801a803b444c5764001801a000414a800f001200742998b21236e048200ec2950012007401080e702b216942f7827910821f3c88f86d104aa188c19a82e901c60f9401340218a3e21040108279003e1f3c3e4879b0efa0bc42f7802595a24414502401d852a147c00485ed004205642d282791082447c3e4877d003a095c50c80eb13e900764d789ad003a26aa010c841003709e47da89b516122802000c5ab001e00340108025000200f402380090ef20a8c17382e506b2006a00fc7cf0f3601c42da85a51599006e12a801b085602dc1ae91390b5632d40e883dd0706066406183f70c6a007c01b8587087e11b403a81cf065e347c5fa8d21198232a45cb8d2501c23c2a01ec03d008f01dc03c834d01860b8a01ec35d05ce0b94215834d06b2034465a81d101fe44641fb8d52804b14cc57640018bda0034010913900121de42d5841b0a76184c01281a10e2e068c0cd838307920a2c0138000804b003429d86130bda008489c80090ef2009417082551ad2110c0ac4025801a14ec30985ed00420d64012402782b2039c02480ce804b10ac05b833506ba44e400483dd03a20e0c0ca8199004a039c0ac80470da2188a012d13900121de42d5841b000300040138fb50d9d0086071802105ce0b94215804f06b20f741c18195033207ca010c00f001a00242f6802105c209540128613007a05647a0879b04f20d64023c3370f9d00f6420802784f235a2012c5ab03022c848db8d688043003421580110d5a14ea00dc1110699004640b8c7c801b004436280110036003402c80f4801b003c008801b001a1b0c29a80090b5627bc00290f109ea101401080ef1f6a2bea006c6c30a6a00242d5809f052a27bc8788025023a03bc27a803d080a00342f385ed1ad2095418f40258d8600242d589ef21e214d414a809f066a0cfc08e80ef0f9e13d401e879b0da210142f385eb0bda3b4431e8fd302a219b40a18b7e80370044098800f0022006c36189ef0012) (q (ReplayFast.packedGroup 6 0x141c280070d862952003c00114f5001600089db071e281c36189fc800700040018a550002000c00482ef0d86297a001c00100120bbc1c5897b0d8625ca000c3510016000400280030066007404f802d00520064015801a800b000c019801d01a6001414a8010800b000c00c8029005a00ac45081690006035406980cb05921472000c00100061b0c00f4001800a000c7d6800300021b0400a801706b234e400640058016000c06a802d0002003c0098fbd003a10ec00380030016003c065801900fe024c0898004803b056c416401390860e4c410400f8026000c007801d003f451c43e401d80063ef4047802d0032024430c86af1aa206441ac8277083a43a404d401590860e5c44d4013801e004c0018d3910f9004e30c91a4801f000c000886c801b21744448813030a223a005c351226e000a002c0cb01aa034c7eb80190056207c1a5827b0019000e1a8800300820012003c65b21d900160108003800e000c0aa800100061b040ff40038006001c01886c3000a004c8d8800b0a6208bc0078466800b00c40038003000a004c005801520f1004e0138030800b000c0188007000a002c00980158a620d6c0234005800600c436190f1000208040fe893f01ca027c5af8b750ad20014012400f9a7e0b7c16e82d7063231f401b83a88007000c36280070006055400080030d820072001c015000e004c017800b0062003c13680031e3e007c08389c700be00d402e40158026001c018802f0016003c0c481bf04da000c78f8117003e1aac3ea8d2f0fba1b4400a810700460b542b6805f00ae00d611780af03de071408a4023837e04d200fc007005e09b4005800f00063c7c00a81170312000c0df801f226a28944458f3500f9007e58381bf1b661f5c3bd8003003e0b5487b9010803f06fc6d987dd0da21f5c3bd862f2022101404c9134802b004c003802f04da003c0018f1f0062045c0058189037e0d6c06d90c5080a103c01a86ab02c2008c3eb87dd02721dec3d1810d002a289408b8189037e005414790f90c8a0f241c182830bb21a342748a14802b4044317400f80621b0c5808013000e00c4017800b04da007c00780390d86057c01d801515a500ee3618b3515a615942b68ae3125208bc057820703de0bac0d881cb147a2a82007c01f002600c43618007005e002c1ad80db007200ec13e8389045e0524007841c807743142078035004604e405c4023845e008a01cc00700621b0c01c802f04da16f42f6800b004a2bea01cc3590071007e0098031003e00ba01cc3b7077e27ca018c6c7000e086401740278002009a017c001007a009e36181fe803b1ee45b3401380a61b1c0038219004d001e0008013003a1a8c02a803b0a6205a400380430202000c02790070062051c2e08017005d001e00986c5002600ec02a81690a62039401c8007045e34fc05e8045013a018c02640078072004c02a803b02d214c400e800706b60ccc04f80468073004c01d8055013e14c40188039009500ee00e894d00261b14025801d007e004c02a805900a2045c0df8db30fba1b4401d818900b60d6419b8cb70ad601a201fc01d00260154025805900a2045c01f805b0092017c0548061140606fc42289cf160d01861cb801c80bf159408b81bf1b661f5469787dd0da20e5c5158135145101260df8189009232da028c051015501660258055003a06fc0098059000e098c091853502960bf202cc04b00aa00740df8013007e016402d81171b661f7436887d70ef23edc5e3810d0282015c02ec39701e1015e04583e500ad016e08b81bf1b661f74368806a80b314d4803404b8096007202bc66d111619144a040518276104c079404fa2560b641e2402f829e00ba00ec01d002601063618e16803b013c00e804100a1011e018804680a3004c027801d00aa0d6c29880e5006200e4023822f1a7e01148a48581009b017c0f7404784a205a429882a902e201dc01a851907fa170416e85ba80730d6c128853100723f7c69f822f055100e603b80352062103c16e85c0803b0144027803900ae004c3618b010d862bec3618add0d8646dc34d801d15a62b0c322856b008d007658186c30d3646dc569864509b6007457180a906b22bfc2d487b10099011e7d983cf008d015e009804f00aa007e29a801e80ab004c029c6c3236101463628012809f000400986c315e9013655080bf15fd004e69c8012809700040ae401380262bb2023c3591541010e1cf87e280831834033829504e60b3a01fc60d20620c4a01dc60d061100e63068067052a179c1ae83268027004c010401f89ea08ac0ab4013803e1b0401e80810c3200e48d286af0a3e1a8456b89b1159227f45738aeb09b6191414e801d12422b7c0e0827900260514574803b153100f60008ae4807716a417683cf016100e630590e70b7a0a542f3835d07fa0c82013c00113fe0e54469400186a20002007c465010a0292000c027001e281c1c98001004e003c4bd40338d8603540698095012214cc70c9148804f1b0c1a88001004325cc1c989fc801b003402b80c7170d003615c82a7057e2e2a000c00d0d860004004801f93fa0e54468401d8d3615cc2b291ca801b00248d8800180021b0c006401b8a62228427e400190d60002006c001001e21f2000c00f00120004361829906b2003200ac56b1585003600086c5002a) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31626 : (runProg 6 (evenMask 217) (s31626,get4 s31626 0) p31626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h48 h54 h58 h63 h64 h87 h89 h94 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31626 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3927 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z719 7),(R (R Z5358 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z7074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2689 u36 36)⟩,⟨⟨(R Z191 u100 100),(R Z4528 u48 48),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z915,(R Z5489 u48 48),Z915,Z915⟩,⟨Z1957,Z7436,Z1957,Z1957⟩,(R u128 Z2922 128)⟩,⟨⟨(R u71 Z368 71),Z4947,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1074,(R (R Z5705 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2194,Z7786,Z2194,Z2194⟩,Z3430⟩,⟨⟨Z553,(R Z5158 u48 48),Z553,Z553⟩,⟨Z1384,Z6713,Z1384,Z1384⟩,Z2434,Z3729⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R Z5383 u48 48),Z758,Z758⟩,⟨(R Z1762 u100 100),Z7157,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2719⟩,⟨⟨Z270,Z4735,Z270,Z270⟩,⟨(R Z969 u87 87),(R (R Z5530 u36 36) u100 100),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1995 7),Z7473,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z452,(R (R (R Z4995 u36 36) u48 48) u100 100),Z452,Z452⟩,⟨(R u7 Z1132 7),(R Z5736 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z7841,Z2245,Z2245⟩,Z3506⟩,⟨⟨Z587,Z5213,Z587,Z587⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6888,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R u128 Z2500 128),Z3786⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4288 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),Z5413,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u100 100),Z7241,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u63 Z2827 63)⟩,⟨⟨(R u7 Z308 7),Z4797,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z985 28),(R (R Z5660 u36 36) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2053 u36 36),Z7631,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z482,Z5047,Z482,Z482⟩,⟨Z1221,Z5786,Z1221,Z1221⟩,(R Z2292 u100 100),Z3570⟩,⟨⟨Z626,Z5274,Z626,Z626⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6916,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4476 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z5454,Z892,Z892⟩,⟨Z1909,Z7286,Z1909,Z1909⟩,Z2878⟩,⟨⟨(R u7 Z336 7),Z4892,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1017 u92 92),(R (R Z5681 u36 36) u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2141,Z7714,Z2141,Z2141⟩,Z3372⟩,⟨⟨Z522,Z5091,Z522,Z522⟩,⟨(R u121 (R u89 Z1280 89) 121),(R Z5838 u48 48),(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),Z3647⟩,⟨⟨Z657,Z5319,Z657,Z657⟩,⟨(R (R Z1605 u87 87) u127 127),Z6987,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,Z2658,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4002 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z725 7),Z5363,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u36 36),Z7106,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2693⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4616,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z938,Z5500,Z938,Z938⟩,⟨(R Z1973 u118 118),Z7453,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2939 57)⟩,⟨⟨Z387,(R (R Z4954 u36 36) u100 100),Z387,Z387⟩,⟨Z1079,Z5715,Z1079,Z1079⟩,⟨Z2206,Z7791,Z2206,Z2206⟩,Z3446⟩,⟨⟨(R u28 Z563 28),(R Z5173 u48 48),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1398 28),Z6795,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2449,Z3738⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4179,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z788,Z5392,Z788,Z788⟩,⟨(R Z1787 u36 36),Z7179,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z290,Z4753,Z290,Z290⟩,⟨Z973,(R Z5544 u48 48),Z973,Z973⟩,⟨(R u71 Z2010 71),Z7487,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u28 Z3091 28)⟩,⟨⟨Z461,(R (R Z5000 u36 36) u100 100),Z461,Z461⟩,⟨(R u7 Z1141 7),Z5763,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2267 u36 36) u48 48),Z3524⟩,⟨⟨(R Z595 u92 92),Z5225,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1469 u25 25) u61 61),Z6893,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,(R u57 Z2518 57),Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4316,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),Z5425,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z7257,Z1879,Z1879⟩,(R u63 Z2836 63)⟩,⟨⟨(R u7 Z317 7),(R (R Z4814 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z989,(R (R (R Z5665 u36 36) u48 48) u100 100),Z989,Z989⟩,⟨Z2059,Z7654,Z2059,Z2059⟩,Z3317⟩,⟨⟨Z486,Z5071,Z486,Z486⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5797 u48 48),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,Z2297,Z3591⟩,⟨⟨Z632,(R Z5292 u48 48),Z632,Z632⟩,⟨Z1553,Z6935,Z1553,Z1553⟩,Z2619,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4487 u36 36) u48 48) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z901,Z5465,Z901,Z901⟩,⟨Z1920,Z7317,Z1920,Z1920⟩,Z2897⟩,⟨⟨(R u7 Z340 7),Z4919,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1022 u92 92),(R (R (R Z5689 u36 36) u48 48) u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z2157 u58 58),Z7727,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3382⟩,⟨⟨Z529,Z5100,Z529,Z529⟩,⟨(R (R Z1313 u25 25) u58 58),(R Z5843 u48 48),(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,(R u62 Z2358 62),Z3663⟩,⟨⟨Z689,Z5325,Z689,Z689⟩,⟨(R u32 Z1614 32),Z7008,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2664 u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4096 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z740 71),Z5370,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z7123,Z1746,Z1746⟩,Z2699⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4658 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R (R Z5521 u36 36) u100 100),Z943,Z943⟩,⟨Z1977,Z7460,Z1977,Z1977⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z410 u25 25),Z4961,(R Z410 u25 25),(R Z410 u25 25)⟩,⟨Z1103,(R Z5725 u48 48),Z1103,Z1103⟩,⟨Z2224,Z7795,Z2224,Z2224⟩,Z3472⟩,⟨⟨Z573,Z5188,Z573,Z573⟩,⟨(R u28 Z1403 28),Z6852,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2453 u127 127),Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4208 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z799,(R Z5398 u48 48),Z799,Z799⟩,⟨Z1791,Z7194,Z1791,Z1791⟩,Z2761⟩,⟨⟨Z294,Z4766,Z294,Z294⟩,⟨Z977,Z5579,Z977,Z977⟩,⟨(R u71 Z2018 71),Z7538,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z3193 62)⟩,⟨⟨Z472,(R Z5014 u48 48),Z472,Z472⟩,⟨(R u7 Z1148 7),(R Z5770 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2275,Z3545⟩,⟨⟨Z599,(R (R (R Z5251 u36 36) u48 48) u100 100),Z599,Z599⟩,⟨(R u89 Z1485 89),Z6897,(R u89 Z1485 89),(R u89 Z1485 89)⟩,(R (R Z2581 u54 54) u58 58),Z3805⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4348,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u89 (R u65 Z851 65) 89),(R (R Z5445 u36 36) u100 100),(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨Z1897,Z7262,Z1897,Z1897⟩,Z2854⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4842 u36 36) u48 48) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1000,(R (R Z5669 u36 36) u100 100),Z1000,Z1000⟩,⟨(R Z2077 u100 100),Z7698,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3335⟩,⟨⟨Z493,Z5078,Z493,Z493⟩,⟨(R u121 (R u89 Z1265 89) 121),Z5812,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,(R Z2316 u61 61),Z3613⟩,⟨⟨Z646,(R Z5296 u48 48),Z646,Z646⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6941,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2629,Z3841⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4495 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z905,Z5471,Z905,Z905⟩,⟨Z1924,Z7364,Z1924,Z1924⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4932,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1046,(R (R Z5694 u36 36) u100 100),Z1046,Z1046⟩,⟨(R Z2162 u58 58),Z7773,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3388⟩,⟨⟨Z541,(R (R Z5130 u36 36) u100 100),Z541,Z541⟩,⟨(R u28 Z1346 28),(R Z5848 u48 48),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2401,Z3689⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5337,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R u32 Z1630 32) u64 64),Z7030,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2668,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4128,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z748 71),(R Z5375 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,Z7144,Z1758,Z1758⟩,Z2707⟩,⟨⟨Z263,(R Z4668 u48 48),Z263,Z263⟩,⟨(R Z964 u87 87),(R (R (R Z5525 u36 36) u48 48) u100 100),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u7 Z1987 7),Z7465,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z424 65),(R (R Z4991 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5730,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2239 u105 105) u123 123),Z7823,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3500⟩,⟨⟨Z579,Z5198,Z579,Z579⟩,⟨(R u28 Z1409 28),Z6884,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2489,Z3778⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4266 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z808 u96 96),Z5405,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1808,Z7221,Z1808,Z1808⟩,(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,⟨⟨Z298,Z4789,Z298,Z298⟩,⟨(R u28 Z981 28),(R (R (R Z5656 u36 36) u48 48) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2023 71),Z7601,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z478,Z5034,Z478,Z478⟩,⟨(R u32 Z1197 32),Z5779,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2287,Z3551⟩,⟨⟨Z615,Z5260,Z615,Z615⟩,⟨(R u62 Z1507 62),Z6906,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2602,Z3823⟩⟩,⟨⟨⟨Z87,(R Z4396 u48 48),Z87,Z87⟩,⟨Z885,(R (R Z5449 u36 36) u100 100),Z885,Z885⟩,⟨Z1902,Z7267,Z1902,Z1902⟩,(R Z2874 u87 87)⟩,⟨⟨(R u71 Z329 71),(R Z4852 u48 48),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1008,(R (R Z5674 u36 36) u100 100),Z1008,Z1008⟩,⟨(R Z2082 u100 100),Z7705,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3353⟩,⟨⟨Z515,Z5084,Z515,Z515⟩,⟨(R u121 (R u89 Z1274 89) 121),(R Z5820 u48 48),(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,Z2336,Z3633⟩,⟨⟨Z651,Z5308,Z651,Z651⟩,⟨(R (R Z1600 u87 87) u96 96),Z6976,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,Z2635,Z3860⟩⟩,⟨⟨⟨Z184,(R (R Z4504 u36 36) u100 100),Z184,Z184⟩,⟨Z910,Z5479,Z910,Z910⟩,⟨Z1937,Z7387,Z1937,Z1937⟩,(R u128 Z2912 128)⟩,⟨⟨(R u71 Z364 71),Z4941,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1058,(R (R Z5699 u36 36) u100 100),Z1058,Z1058⟩,⟨(R (R Z2186 u105 105) u122 122),Z7778,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3422⟩,⟨⟨Z546,(R (R Z5135 u36 36) u100 100),Z546,Z546⟩,⟨(R Z1367 u25 25),Z5860,(R Z1367 u25 25),(R Z1367 u25 25)⟩,Z2428,Z3707⟩,⟨⟨(R u7 Z710 7),(R (R Z5354 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z7059,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2679,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3978,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z720 7),(R (R Z5359 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7075,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R Z2690 u36 36)⟩,⟨⟨(R Z192 u100 100),Z4544,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z917,(R Z5490 u48 48),Z917,Z917⟩,⟨Z1963,Z7437,Z1963,Z1963⟩,Z2923⟩,⟨⟨(R u71 Z369 71),Z4949,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1075 u87 87),(R Z5710 u48 48),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2196,Z7787,Z2196,Z2196⟩,Z3441⟩,⟨⟨(R u28 Z554 28),Z5163,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6755,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2438,Z3732⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4172,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z770 32),Z5385,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1764 u100 100),Z7158,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2731⟩,⟨⟨Z287,Z4741,Z287,Z287⟩,⟨Z970,Z5534,Z970,Z970⟩,⟨(R u7 Z1996 7),Z7479,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨Z453,(R (R Z4996 u36 36) u100 100),Z453,Z453⟩,⟨(R u7 Z1135 7),Z5744,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,Z7845,Z2246,Z2246⟩,Z3517⟩,⟨⟨Z590,(R Z5215 u48 48),Z590,Z590⟩,⟨Z1447,Z6889,Z1447,Z1447⟩,(R Z2502 u110 110),Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4292,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),Z5415,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,Z7243,Z1817,Z1817⟩,Z2829⟩,⟨⟨(R u7 Z314 7),(R (R Z4801 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z986,(R (R Z5661 u36 36) u100 100),Z986,Z986⟩,⟨(R Z2054 u48 48),Z7634,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z483,Z5057,Z483,Z483⟩,⟨Z1224,Z5793,Z1224,Z1224⟩,(R Z2293 u100 100),Z3574⟩,⟨⟨Z628,Z5275,Z628,Z628⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6920,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R (R Z2612 u118 118) u122 122),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4484 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z5456,Z894,Z894⟩,⟨Z1911,Z7296,Z1911,Z1911⟩,Z2884⟩,⟨⟨(R u7 Z337 7),Z4896,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1018 u92 92),(R (R Z5685 u36 36) u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2145,Z7717,Z2145,Z2145⟩,Z3373⟩,⟨⟨Z523,Z5093,Z523,Z523⟩,⟨(R u89 Z1282 89),(R Z5839 u48 48),(R u89 Z1282 89),(R u89 Z1282 89)⟩,(R (R Z2347 u105 105) u125 125),Z3649⟩,⟨⟨Z663,(R Z5320 u48 48),Z663,Z663⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6988,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,(R (R Z2660 u113 113) u123 123),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4004 u36 36) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z733 71),Z5365,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1736 u36 36),Z7119,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2694⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4622 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z940,Z5501,Z940,Z940⟩,⟨(R (R Z1974 u110 110) u118 118),Z7454,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u1 Z389 1),Z4955,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,(R Z5718 u48 48),Z1082,Z1082⟩,⟨Z2207,Z7792,Z2207,Z2207⟩,Z3447⟩,⟨⟨Z564,(R Z5174 u48 48),Z564,Z564⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6807,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R Z2450 u127 127),Z3739⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4182,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z791,Z5394,Z791,Z791⟩,⟨(R Z1788 u36 36),Z7185,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z291,(R (R Z4756 u36 36) u100 100),Z291,Z291⟩,⟨Z974,Z5548,Z974,Z974⟩,⟨(R u71 Z2012 71),Z7490,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z467,(R Z5005 u48 48),Z467,Z467⟩,⟨(R u7 Z1143 7),Z5765,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2269,Z3528⟩,⟨⟨(R Z596 u92 92),(R (R Z5247 u36 36) u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1470 u25 25) u61 61),Z6894,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,Z2560,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4322 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z843 65),Z5429,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z7258,Z1893,Z1893⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 Z318 71),(R (R Z4838 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z990 28),(R (R Z5666 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2070,Z7659,Z2070,Z2070⟩,Z3318⟩,⟨⟨Z487,Z5073,Z487,Z487⟩,⟨(R Z1231 u87 87),(R Z5799 u48 48),(R Z1231 u87 87),(R Z1231 u87 87)⟩,Z2299,Z3594⟩,⟨⟨Z635,(R Z5293 u48 48),Z635,Z635⟩,⟨(R u32 Z1554 32),Z6937,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2620,Z3835⟩⟩,⟨⟨⟨Z141,(R (R (R Z4488 u36 36) u48 48) u100 100),Z141,Z141⟩,⟨Z902,(R Z5466 u48 48),Z902,Z902⟩,⟨Z1921,Z7323,Z1921,Z1921⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4921,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1023,(R (R (R Z5690 u36 36) u48 48) u100 100),Z1023,Z1023⟩,⟨(R Z2159 u58 58),Z7729,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3384⟩,⟨⟨Z535,Z5113,Z535,Z535⟩,⟨(R u89 Z1322 89),(R Z5844 u48 48),(R u89 Z1322 89),(R u89 Z1322 89)⟩,(R u62 Z2365 62),Z3665⟩,⟨⟨(R Z699 u94 94),(R (R Z5328 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z7013,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R (R Z2665 u113 113) u123 123),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),Z5371,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z7127,Z1755,Z1755⟩,Z2701⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4660 u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z947,(R (R Z5522 u36 36) u100 100),Z947,Z947⟩,⟨(R u7 Z1981 7),Z7461,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z415 65),Z4964,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1108,Z5727,Z1108,Z1108⟩,⟨Z2233,Z7796,Z2233,Z2233⟩,Z3489⟩,⟨⟨Z574,Z5194,Z574,Z574⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6853,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2485,Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z802,(R Z5399 u48 48),Z802,Z802⟩,⟨Z1802,Z7195,Z1802,Z1802⟩,(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,⟨⟨Z295,Z4784,Z295,Z295⟩,⟨(R u28 Z978 28),Z5582,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2019 71),Z7564,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u62 (R (R (R Z3194 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z473,Z5019,Z473,Z473⟩,⟨(R u7 Z1149 7),(R Z5771 u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2278,Z3546⟩,⟨⟨Z602,(R (R Z5252 u36 36) u100 100),Z602,Z602⟩,⟨Z1487,Z6898,Z1487,Z1487⟩,(R (R Z2582 u54 54) u58 58),Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4360,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u89 (R u65 Z854 65) 89),(R (R Z5446 u36 36) u100 100),(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨Z1898,Z7263,Z1898,Z1898⟩,Z2857⟩,⟨⟨(R u71 Z324 71),(R (R Z4843 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1002,(R (R Z5670 u36 36) u100 100),Z1002,Z1002⟩,⟨(R Z2078 u100 100),Z7701,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3337⟩,⟨⟨Z499,Z5079,Z499,Z499⟩,⟨(R u121 (R u89 Z1268 89) 121),(R Z5817 u48 48),(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,(R Z2318 u61 61),Z3615⟩,⟨⟨Z647,Z5301,Z647,Z647⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6942,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,Z2632,Z3854⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4496 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z906,(R Z5474 u48 48),Z906,Z906⟩,⟨Z1925,Z7366,Z1925,Z1925⟩,(R u128 Z2909 128)⟩,⟨⟨(R u71 Z361 71),Z4934,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1049,(R (R Z5695 u36 36) u100 100),Z1049,Z1049⟩,⟨Z2177,Z7774,Z2177,Z2177⟩,Z3390⟩,⟨⟨Z543,(R (R (R Z5131 u36 36) u48 48) u100 100),Z543,Z543⟩,⟨(R u28 Z1347 28),(R Z5850 u48 48),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u63 Z2413 63),Z3690⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5338,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1659,Z7031,Z1659,Z1659⟩,Z2671,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),Z5377,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1759 u100 100),Z7145,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2713 u100 100)⟩,⟨⟨Z267,Z4688,Z267,Z267⟩,⟨(R Z966 u87 87),(R (R Z5526 u36 36) u100 100),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1990 7),Z7467,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),(R (R Z4992 u36 36) u100 100),(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5733 u48 48),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2240 u123 123),Z7826,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3501⟩,⟨⟨Z581,(R Z5201 u48 48),Z581,Z581⟩,⟨(R u28 Z1410 28),Z6885,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u128 Z2497 128),Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4268 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z809 u96 96),Z5406,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1813 u100 100),Z7227,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2771 u113 113) u125 125)⟩,⟨⟨(R u7 Z304 7),Z4791,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z982,(R (R Z5657 u36 36) u100 100),Z982,Z982⟩,⟨Z2024,Z7602,Z2024,Z2024⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z479,(R Z5040 u48 48),Z479,Z479⟩,⟨(R u32 Z1200 32),Z5780,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R Z2289 u100 100),Z3563⟩,⟨⟨Z620,(R Z5261 u48 48),Z620,Z620⟩,⟨(R u62 Z1509 62),Z6909,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4408,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z887,(R (R Z5450 u36 36) u100 100),Z887,Z887⟩,⟨Z1903,Z7269,Z1903,Z1903⟩,(R (R Z2875 u87 87) u127 127)⟩,⟨⟨(R u71 Z331 71),Z4857,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1009,(R (R Z5677 u36 36) u100 100),Z1009,Z1009⟩,⟨(R u57 Z2086 57),Z7708,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355⟩,⟨⟨Z517,Z5086,Z517,Z517⟩,⟨(R u121 (R u89 Z1276 89) 121),(R Z5821 u48 48),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,(R (R (R Z2342 u105 105) u110 110) u125 125),Z3642⟩,⟨⟨Z652,(R (R Z5315 u36 36) u100 100),Z652,Z652⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z6983,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,Z2645,Z3861⟩⟩,⟨⟨⟨Z188,(R (R Z4506 u36 36) u100 100),Z188,Z188⟩,⟨Z911,(R Z5481 u48 48),Z911,Z911⟩,⟨(R Z1949 u54 54),Z7392,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u128 Z2913 128)⟩,⟨⟨(R u71 Z365 71),Z4942,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1070 u87 87),(R (R Z5700 u36 36) u100 100),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z7779,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3425⟩,⟨⟨Z547,(R (R Z5136 u36 36) u100 100),Z547,Z547⟩,⟨(R u89 Z1378 89),Z5864,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2429,Z3708⟩,⟨⟨(R u7 Z713 7),(R (R Z5355 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),Z7060,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2681,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3979,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z722 7),(R (R Z5360 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z7077,Z1712,Z1712⟩,(R Z2691 u36 36)⟩,⟨⟨Z194,(R Z4562 u48 48),Z194,Z194⟩,⟨Z924,(R Z5491 u48 48),Z924,Z924⟩,⟨(R (R Z1971 u110 110) u118 118),Z7440,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u128 Z2924 128)⟩,⟨⟨(R u71 Z370 71),Z4950,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1076,Z5712,Z1076,Z1076⟩,⟨Z2198,Z7788,Z2198,Z2198⟩,Z3443⟩,⟨⟨Z555,(R Z5165 u48 48),Z555,Z555⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6784,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2440,Z3733⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4176,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z780 u48 48),Z5387,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1765,Z7166,Z1765,Z1765⟩,Z2735⟩,⟨⟨Z288,Z4743,Z288,Z288⟩,⟨Z971,Z5537,Z971,Z971⟩,⟨(R u7 Z1997 7),Z7482,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u28 Z3080 28)⟩,⟨⟨Z456,(R (R Z4998 u36 36) u100 100),Z456,Z456⟩,⟨(R u7 Z1137 7),(R Z5754 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2252,Z7852,Z2252,Z2252⟩,Z3519⟩,⟨⟨(R Z593 u92 92),(R (R Z5223 u36 36) u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1450,Z6890,Z1450,Z1450⟩,(R u57 Z2509 57),Z3793⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4306,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R (R Z5419 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z7244,Z1871,Z1871⟩,(R u63 Z2830 63)⟩,⟨⟨(R u7 Z315 7),(R Z4806 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z987 28),(R (R Z5663 u36 36) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2055 u36 36) u48 48),Z7636,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z484,(R (R Z5061 u36 36) u100 100),Z484,Z484⟩,⟨Z1227,Z5794,Z1227,Z1227⟩,(R Z2294 u100 100),Z3575⟩,⟨⟨Z629,(R Z5278 u48 48),Z629,Z629⟩,⟨(R u62 Z1518 62),Z6923,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2613,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4485 u36 36) u48 48) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,(R Z5457 u48 48),Z897,Z897⟩,⟨Z1914,Z7298,Z1914,Z1914⟩,Z2885⟩,⟨⟨(R u7 Z338 7),Z4906,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1020 u92 92),(R (R (R Z5687 u36 36) u48 48) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2147,Z7723,Z2147,Z2147⟩,Z3376⟩,⟨⟨Z525,(R Z5095 u48 48),Z525,Z525⟩,⟨Z1288,(R Z5840 u48 48),Z1288,Z1288⟩,(R u62 Z2354 62),Z3651⟩,⟨⟨Z680,Z5322,Z680,Z680⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6991,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R Z2661 u113 113) u123 123),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4056,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z736 71),(R Z5366 u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,Z7120,Z1743,Z1743⟩,Z2696⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4624 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z941,Z5504,Z941,Z941⟩,⟨(R (R Z1975 u110 110) u118 118),Z7456,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z392 1),Z4956,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1098 u54 54),Z5722,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2220,Z7793,Z2220,Z2220⟩,Z3469⟩,⟨⟨(R u28 Z565 28),(R Z5176 u48 48),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6816,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R Z2451 u127 127),Z3753⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4184,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z795,Z5395,Z795,Z795⟩,⟨(R Z1789 u36 36),Z7191,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z292,(R Z4761 u48 48),Z292,Z292⟩,⟨(R u28 Z975 28),Z5549,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2013 71),Z7498,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u128 Z3114 128)⟩,⟨⟨Z469,Z5010,Z469,Z469⟩,⟨(R u7 Z1145 7),Z5766,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2271,Z3531⟩,⟨⟨(R Z597 u92 92),(R (R Z5248 u36 36) u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1471 u61 61),Z6895,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2563,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4324 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u89 (R u65 Z845 65) 89),(R (R Z5443 u36 36) u100 100),(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨Z1894,Z7259,Z1894,Z1894⟩,Z2848⟩,⟨⟨(R u71 Z319 71),(R (R Z4839 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z997,(R (R Z5667 u36 36) u100 100),Z997,Z997⟩,⟨Z2071,Z7672,Z2071,Z2071⟩,Z3322⟩,⟨⟨Z490,(R (R Z5076 u36 36) u100 100),Z490,Z490⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5800 u48 48),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,Z2304,Z3595⟩,⟨⟨Z641,(R Z5294 u48 48),Z641,Z641⟩,⟨(R u32 Z1555 32),Z6938,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2621,Z3837⟩⟩,⟨⟨⟨Z162,(R (R Z4492 u36 36) u100 100),Z162,Z162⟩,⟨Z903,Z5468,Z903,Z903⟩,⟨Z1922,Z7332,Z1922,Z1922⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4922,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1032,(R (R (R Z5691 u36 36) u48 48) u100 100),Z1032,Z1032⟩,⟨(R Z2160 u58 58),Z7769,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3385⟩,⟨⟨Z538,(R (R Z5127 u36 36) u100 100),Z538,Z538⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5845 u48 48),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u62 Z2367 62),Z3670⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5329,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z7017,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,Z2666,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4124,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z745 71),Z5373,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,Z7141,Z1756,Z1756⟩,Z2703⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4664 u48 48),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z952,(R (R Z5523 u36 36) u100 100),Z952,Z952⟩,⟨(R u7 Z1984 7),Z7463,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4967 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,Z5728,Z1114,Z1114⟩,⟨(R (R Z2236 u105 105) u123 123),Z7802,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3495⟩,⟨⟨Z576,(R (R Z5196 u36 36) u100 100),Z576,Z576⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6855,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R u128 Z2486 128),Z3775⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z805 u96 96),(R Z5400 u48 48),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1803,Z7197,Z1803,Z1803⟩,(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,⟨⟨Z296,(R (R Z4787 u36 36) u100 100),Z296,Z296⟩,⟨(R u28 Z979 28),(R (R Z5653 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2021 71),Z7586,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 Z3228 63)⟩,⟨⟨Z476,Z5027,Z476,Z476⟩,⟨Z1182,(R Z5772 u48 48),Z1182,Z1182⟩,Z2281,Z3547⟩,⟨⟨Z605,(R (R Z5253 u36 36) u100 100),Z605,Z605⟩,⟨(R (R Z1497 u94 94) u125 125),Z6899,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2585 u54 54) u58 58),Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4362,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,(R (R (R Z5447 u36 36) u48 48) u100 100),Z864,Z864⟩,⟨Z1899,Z7264,Z1899,Z1899⟩,Z2863⟩,⟨⟨(R u71 Z326 71),(R (R Z4846 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1003,(R (R Z5672 u36 36) u100 100),Z1003,Z1003⟩,⟨(R Z2079 u100 100),Z7702,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3351⟩,⟨⟨Z503,(R Z5081 u48 48),Z503,Z503⟩,⟨(R u121 (R u89 Z1270 89) 121),(R Z5818 u48 48),(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,(R Z2320 u61 61),Z3620⟩,⟨⟨Z649,Z5303,Z649,Z649⟩,⟨(R u63 Z1566 63),Z6945,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2633,Z3858⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4500 u36 36) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z908,Z5476,Z908,Z908⟩,⟨Z1928,Z7367,Z1928,Z1928⟩,Z2910⟩,⟨⟨(R u71 Z362 71),Z4938,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1054,(R (R Z5696 u36 36) u100 100),Z1054,Z1054⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z7775,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,Z3410⟩,⟨⟨Z544,(R (R Z5132 u36 36) u100 100),Z544,Z544⟩,⟨(R u28 Z1349 28),Z5855,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u63 Z2420 63),Z3691⟩,⟨⟨Z705,(R (R Z5352 u36 36) u100 100),Z705,Z705⟩,⟨(R u1 Z1663 1),Z7035,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2675,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z751 71),Z5379,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1760 u100 100),Z7149,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2717 u100 100)⟩,⟨⟨Z268,Z4716,Z268,Z268⟩,⟨Z967,(R (R Z5528 u36 36) u100 100),Z967,Z967⟩,⟨(R u7 Z1992 7),Z7469,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u89 (R u65 Z430 65) 89),(R (R Z4993 u36 36) u100 100),(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5734 u48 48),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2241 u105 105) u123 123),Z7829,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3503⟩,⟨⟨Z583,Z5206,Z583,Z583⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6886,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2498,Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4280,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z810 u96 96),Z5409,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1814 u100 100),Z7239,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2825⟩,⟨⟨(R u7 Z305 7),(R Z4792 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z983,(R (R Z5658 u36 36) u100 100),Z983,Z983⟩,⟨Z2030,Z7603,Z2030,Z2030⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z480,Z5042,Z480,Z480⟩,⟨Z1205,Z5781,Z1205,Z1205⟩,(R Z2290 u100 100),Z3564⟩,⟨⟨Z621,(R Z5270 u48 48),Z621,Z621⟩,⟨(R u62 Z1510 62),Z6910,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R (R Z2608 u113 113) u118 118) u122 122),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4416,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z888,(R (R Z5451 u36 36) u100 100),Z888,Z888⟩,⟨Z1905,Z7271,Z1905,Z1905⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4860,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1012,(R (R Z5678 u36 36) u100 100),Z1012,Z1012⟩,⟨(R u57 Z2089 57),Z7711,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3357⟩,⟨⟨Z518,Z5088,Z518,Z518⟩,⟨(R u121 (R u89 Z1277 89) 121),Z5825,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,(R (R (R Z2344 u105 105) u110 110) u125 125),Z3644⟩,⟨⟨Z653,Z5316,Z653,Z653⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z6984,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,Z2646,Z3862⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4508 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z913,Z5486,Z913,Z913⟩,⟨Z1951,Z7396,Z1951,Z1951⟩,Z2914⟩,⟨⟨(R u71 Z366 71),Z4944,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1072 u87 87),(R (R Z5702 u36 36) u100 100),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7780,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3427⟩,⟨⟨Z551,Z5146,Z551,Z551⟩,⟨(R u89 Z1379 89),Z5866,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2431,Z3710⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5356 u36 36) u48 48) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z7071,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2684,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3986,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z723 7),(R (R Z5361 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z7081,Z1729,Z1729⟩,(R Z2692 u36 36)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4584,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R Z5492 u48 48),Z935,Z935⟩,⟨(R Z1972 u110 110),Z7443,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z2927 u118 118)⟩,⟨⟨Z386,Z4952,Z386,Z386⟩,⟨Z1077,Z5714,Z1077,Z1077⟩,⟨Z2200,Z7790,Z2200,Z2200⟩,Z3445⟩,⟨⟨(R u28 Z556 28),Z5170,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1397 28),Z6793,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R Z2448 u127 127),Z3735⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4177,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z785,(R Z5390 u48 48),Z785,Z785⟩,⟨Z1779,Z7170,Z1779,Z1779⟩,Z2738⟩,⟨⟨Z289,Z4749,Z289,Z289⟩,⟨(R u28 Z972 28),Z5538,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2007 71),Z7485,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u28 Z3081 28)⟩,⟨⟨Z459,(R (R Z4999 u36 36) u100 100),Z459,Z459⟩,⟨(R u7 Z1139 7),(R Z5761 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2258,Z3521⟩,⟨⟨Z594,Z5224,Z594,Z594⟩,⟨Z1461,Z6892,Z1461,Z1461⟩,(R u57 Z2512 57),Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4308,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z827 1),Z5421,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1874,Z7247,Z1874,Z1874⟩,(R u63 Z2834 63)⟩,⟨⟨(R u7 Z316 7),Z4811,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z988 28),(R (R Z5664 u36 36) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2058,Z7637,Z2058,Z2058⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,⟨⟨Z485,(R Z5066 u48 48),Z485,Z485⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5796 u48 48),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2295,Z3589⟩,⟨⟨Z631,(R Z5285 u48 48),Z631,Z631⟩,⟨(R u62 Z1519 62),Z6924,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2616,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4486 u36 36) u48 48) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z5458,Z899,Z899⟩,⟨Z1919,Z7299,Z1919,Z1919⟩,Z2888⟩,⟨⟨(R u7 Z339 7),(R Z4914 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1021 u92 92),(R (R (R Z5688 u36 36) u48 48) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2154,Z7726,Z2154,Z2154⟩,Z3378⟩,⟨⟨Z526,Z5099,Z526,Z526⟩,⟨(R u28 Z1302 28),(R Z5841 u48 48),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u62 Z2356 62),Z3661⟩,⟨⟨Z683,Z5324,Z683,Z683⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7006,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R Z2663 u113 113) u123 123),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4076 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z739 71),Z5368,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,Z7121,Z1744,Z1744⟩,Z2697⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4644,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z942,Z5506,Z942,Z942⟩,⟨(R (R Z1976 u110 110) u118 118),Z7457,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z398 1),Z4958,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1102 u54 54),Z5723,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2222,Z7794,Z2222,Z2222⟩,Z3470⟩,⟨⟨(R u28 Z566 28),Z5181,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6837,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R Z2452 u127 127),Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4196,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z797,(R Z5397 u48 48),Z797,Z797⟩,⟨(R Z1790 u36 36),Z7193,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z293,Z4762,Z293,Z293⟩,⟨Z976,(R Z5566 u48 48),Z976,Z976⟩,⟨(R u71 Z2016 71),Z7536,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3121 u92 92) u122 122) u123 123)⟩,⟨⟨Z470,Z5013,Z470,Z470⟩,⟨(R u7 Z1146 7),(R Z5769 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2272,Z3534⟩,⟨⟨(R Z598 u92 92),(R (R Z5249 u36 36) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u89 Z1484 89),Z6896,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2576,Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),(R (R Z5444 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z7260,Z1895,Z1895⟩,Z2852⟩,⟨⟨(R u71 Z320 71),(R (R Z4840 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z999,(R (R Z5668 u36 36) u100 100),Z999,Z999⟩,⟨Z2076,Z7682,Z2076,Z2076⟩,Z3326⟩,⟨⟨Z491,Z5077,Z491,Z491⟩,⟨(R (R Z1233 u87 87) u96 96),Z5809,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,Z2310,Z3596⟩,⟨⟨Z644,(R Z5295 u48 48),Z644,Z644⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6939,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2623,Z3839⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4494 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z904,Z5470,Z904,Z904⟩,⟨Z1923,Z7334,Z1923,Z1923⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4923,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1044,(R (R Z5693 u36 36) u100 100),Z1044,Z1044⟩,⟨(R Z2161 u58 58),Z7772,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3386⟩,⟨⟨Z540,(R (R Z5128 u36 36) u100 100),Z540,Z540⟩,⟨Z1341,(R Z5847 u48 48),Z1341,Z1341⟩,(R u62 Z2368 62),Z3677⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5330,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7021,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2667,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4126,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z746 71),Z5374,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z7142,Z1757,Z1757⟩,Z2705⟩,⟨⟨Z247,(R Z4666 u48 48),Z247,Z247⟩,⟨Z958,(R (R Z5524 u36 36) u100 100),Z958,Z958⟩,⟨(R u7 Z1986 7),Z7464,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4970,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R Z1123 u94 94),Z5729,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2238 u105 105) u123 123),Z7811,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3498⟩,⟨⟨Z577,Z5197,Z577,Z577⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6882,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2487,Z3776⟩⟩,⟨⟨⟨Z35,Z4254,Z35,Z35⟩,⟨(R Z807 u96 96),(R Z5401 u48 48),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1805,Z7212,Z1805,Z1805⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z297,Z4788,Z297,Z297⟩,⟨Z980,(R (R Z5655 u36 36) u100 100),Z980,Z980⟩,⟨(R u71 Z2022 71),Z7599,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 Z3231 63)⟩,⟨⟨Z477,(R Z5029 u48 48),Z477,Z477⟩,⟨(R u32 Z1193 32),Z5776,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2284,Z3550⟩,⟨⟨Z609,(R (R Z5256 u36 36) u100 100),Z609,Z609⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6900,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R (R Z2586 u54 54) u58 58),Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4376 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,(R (R Z5448 u36 36) u100 100),Z882,Z882⟩,⟨Z1900,Z7265,Z1900,Z1900⟩,(R (R Z2873 u87 87) u127 127)⟩,⟨⟨(R u71 Z327 71),(R (R Z4847 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1006,(R (R (R Z5673 u36 36) u48 48) u100 100),Z1006,Z1006⟩,⟨(R Z2081 u100 100),Z7704,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3352⟩,⟨⟨Z514,Z5082,Z514,Z514⟩,⟨(R u121 (R u89 Z1271 89) 121),(R Z5819 u48 48),(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,(R Z2321 u61 61),Z3632⟩,⟨⟨Z650,Z5305,Z650,Z650⟩,⟨Z1591,Z6971,Z1591,Z1591⟩,Z2634,Z3859⟩⟩,⟨⟨⟨Z181,(R (R Z4501 u36 36) u100 100),Z181,Z181⟩,⟨Z909,Z5478,Z909,Z909⟩,⟨Z1931,Z7369,Z1931,Z1931⟩,Z2911⟩,⟨⟨(R u71 Z363 71),(R (R Z4940 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1056,(R (R Z5698 u36 36) u100 100),Z1056,Z1056⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z7777,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,Z3417⟩,⟨⟨Z545,(R (R Z5134 u36 36) u100 100),Z545,Z545⟩,⟨Z1358,Z5858,Z1358,Z1358⟩,(R Z2423 u48 48),Z3696⟩,⟨⟨(R u7 Z707 7),(R (R Z5353 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z7042,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2677,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4144 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z754,Z5380,Z754,Z754⟩,⟨(R Z1761 u100 100),Z7153,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2718 u100 100)⟩,⟨⟨Z269,Z4723,Z269,Z269⟩,⟨(R Z968 u87 87),(R (R Z5529 u36 36) u100 100),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u7 Z1993 7),Z7470,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z440,(R (R Z4994 u36 36) u100 100),Z440,Z440⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5735 u48 48),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2242,Z7831,Z2242,Z2242⟩,Z3505⟩,⟨⟨Z585,(R (R Z5210 u36 36) u100 100),Z585,Z585⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6887,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u128 Z2499 128),Z3783⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4286 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,Z5410,Z811,Z811⟩,⟨(R Z1815 u100 100),Z7240,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2826⟩,⟨⟨(R u7 Z306 7),Z4793,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z984 28),(R (R Z5659 u36 36) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z2052 u36 36) u48 48),Z7604,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z481,Z5045,Z481,Z481⟩,⟨Z1220,Z5783,Z1220,Z1220⟩,Z2291,Z3566⟩,⟨⟨Z625,Z5272,Z625,Z625⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6912,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R (R Z2610 u113 113) u122 122),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4472 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z891,(R (R Z5452 u36 36) u100 100),Z891,Z891⟩,⟨Z1908,Z7277,Z1908,Z1908⟩,(R (R Z2877 u87 87) u127 127)⟩,⟨⟨Z334,(R Z4887 u48 48),Z334,Z334⟩,⟨Z1015,(R (R (R Z5680 u36 36) u48 48) u100 100),Z1015,Z1015⟩,⟨(R u57 Z2095 57),Z7713,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3359⟩,⟨⟨Z519,(R (R Z5090 u36 36) u100 100),Z519,Z519⟩,⟨(R u121 (R u89 Z1279 89) 121),Z5826,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,(R (R Z2345 u110 110) u125 125),Z3645⟩,⟨⟨Z654,Z5317,Z654,Z654⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z6985,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,Z2649,Z3863⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4526 u48 48),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z914,(R Z5488 u48 48),Z914,Z914⟩,⟨Z1954,Z7435,Z1954,Z1954⟩,(R u128 Z2921 128)⟩,⟨⟨(R u71 Z367 71),(R Z4945 u48 48),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1073 u87 87),(R (R Z5703 u36 36) u100 100),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2189,Z7781,Z2189,Z2189⟩,Z3428⟩,⟨⟨(R u28 Z552 28),Z5155,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u89 Z1381 89),Z5869,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z2432,Z3713⟩,⟨⟨(R u7 Z716 7),(R (R Z5357 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z7073,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2687 u36 36),Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31626 ok31626)
