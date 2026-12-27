import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1153055660864929980) (lf 792714901499183124) (lf 90117)) (node (lf 1008894837821505680) (lf 954857684640038923) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369543875) (lf 9150611967044938924060) (lf 15369543875) (lf 15369543875)) (node (lf 17114587295) (lf 136353804124246) (lf 17114587295) (lf 17114587295))) (node (node (lf 80999653353768227677749252) (lf 3326241) (lf 7969930276531855818784) (lf 80999653353768227677749252)) (node (lf 3288670217) (lf 1035944471588290644) (lf 3288670217) (lf 3288670217)) (node (lf 51132458639373) (lf 123156845821996) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563847118798918) (lf 8855473099850629562452) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161191059) (lf 3440973) (lf 1071975465952673854) (lf 14161191059)) (node (lf 4228243495) (lf 1053942375476805656) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 7822338320538517733428) (lf 5839151123) (lf 5839151123)) (node (lf 69826438324327) (lf 720652914447876108) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10537361555) (lf 3252619) (lf 10537361555) (lf 10537361555)) (node (lf 8120606745) (lf 8486276978811053899804) (lf 8120606745) (lf 8120606745)) (node (lf 66526426865689) (lf 8634103147273783115830) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007267) (lf 747672311913824264) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1204359) (lf 17249018097) (lf 7305631311597431685142) (lf 1204359)) (node (lf 55528894275619) (lf 1026919680147488820) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687948871) (lf 102265856147496) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025179345) (lf 139653412798566) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 139275) (lf 3440941) (lf 972874282441244708) (lf 139275)) (node (lf 90068884532267569981440010) (lf 1144039658738401380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8412670155297269645356) (lf 1695823) (lf 1695823)) (node (lf 62129454243941) (lf 9150611998930776129622) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136348821) (lf 3408215) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 16643981336) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726248130400632900) (lf 9150548929844295155764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735759) (lf 1103490770289606676) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85837127663781805736280076) (lf 3359103) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12617998490) (lf 6863008536317934354460) (lf 12617998490) (lf 12617998490)) (node (lf 14832722075) (lf 9371864826031473524794) (lf 14832722075) (lf 14832722075)) (node (lf 8523817079) (lf 7305577262904345001996) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 1071939182068744214) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 13690830859) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335815) (lf 8412670153098246389800) (lf 14564335815) (lf 14564335815)) (node (lf 15772459235) (lf 8412724216084984234060) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433735) (lf 3227961) (lf 792724800862027814) (lf 1433735)) (node (lf 26941055131685) (lf 774711497837576216) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 9150638997438796218412) (lf 14966972619) (lf 14966972619)) (node (lf 13355992209000575549482) (lf 9150666047623862812768) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 100615985488019) (lf 3424613) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 1008923970718318616) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 9372062981116543303732) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913489) (lf 87969185120288) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8117414155484147122316) (lf 100064618266648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 851282596235411612) (lf 116558702215196) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 6241755165) (lf 9371954898024021098554) (lf 6241755165) (lf 6241755165)) (node (lf 17114783927) (lf 720652910354235404) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1122313) (lf 3227927) (lf 747685503234785312) (lf 1122313)) (node (lf 26940786663461) (lf 16107044875) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175328513094792527882) (lf 7822230229749414133804) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 107598678058756990325784612) (lf 8412679184486756958292) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9731940489) (lf 3178821) (lf 7674755355251759988778) (lf 9731940489)) (node (lf 130303739125901) (lf 837768490630152216) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206733) (lf 8412553066105004310580) (lf 15101206733) (lf 15101206733)) (node (lf 16175177963) (lf 9372063010803357253738) (lf 16175177963) (lf 16175177963))) (node (node (lf 5972893719) (lf 3539307) (lf 5972893719) (lf 5972893719)) (node (lf 3691307031) (lf 1144040757645852696) (lf 3691307031) (lf 3691307031)) (node (lf 135804116066455) (lf 8486421108292781178934) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153054011731607728) (lf 666607514057605128) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10671579287) (lf 1008892087498440732) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 8412670146501176623132) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393488019486) (lf 128656551526476) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1007675) (lf 792710507210866700) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 286727) (lf 14093884496544902529086) (lf 7453250299084138692628) (lf 286727)) (node (lf 123156108116112) (lf 1035922479140667399) (lf 123156108116112) (lf 123156108116112)) (node (lf 15369609413) (lf 9150638988642703196188) (lf 15369609413) (lf 15369609413)) (node (lf 1843297) (lf 128657893703776) (lf 1843297) (lf 1843297))) (node (node (lf 86321394720901) (lf 3211559) (lf 999887085186564128) (lf 86321394720901)) (node (lf 97318121824393) (lf 1117009264881107028) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249052440094493409292) (lf 131952938975276) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 131407143526567) (lf 9150639019429028773972) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 945840594210685075) (lf 3178833) (lf 1071964470836527172) (lf 945840594210685075)) (node (lf 11879702695) (lf 954865381221548056) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 8633995059783214399540) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567834702) (lf 1103490769752735756) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12550627475) (lf 3449251) (lf 12550627475) (lf 12550627475)) (node (lf 1405189058061467672) (lf 6715425576528734748700) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 14564384981) (lf 9371999931821271629878) (lf 14564384981) (lf 14564384981)) (node (lf 1859795) (lf 7969786148149640167432) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597587) (lf 3162371) (lf 720658410730946582) (lf 1597587)) (node (lf 29140078338053) (lf 1144013270459334708) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736550504854511622) (lf 116559507521576) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123709622460577) (lf 136355548954736) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 253963) (lf 3178801) (lf 108856349278244) (lf 253963)) (node (lf 102815948431523) (lf 1080992560946429963) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 9371900847131911159852) (lf 7449747535) (lf 7449747535)) (node (lf 62129454243881) (lf 9150666042126304673878) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 954862087519248530) (lf 3211615) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132503030833321) (lf 1008918473160097816) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400518164) (lf 9371954894725486215220) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131407411994799) (lf 1103503964429336596) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88521223397517) (lf 3473791) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124085) (lf 8264961085922410414108) (lf 4094124085) (lf 4094124085)) (node (lf 14161633435) (lf 8634031091878768312378) (lf 14161633435) (lf 14161633435)) (node (lf 8523800679) (lf 8191020978444014092300) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 909811792090529818) (lf 13221601413)) (node (lf 100617059377319) (lf 14362001419) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027366537) (lf 9371909852132142661672) (lf 14027366537) (lf 14027366537)) (node (lf 15504007363) (lf 9150593979034708475980) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695919) (lf 3391803) (lf 8191246172719034187814) (lf 1695919)) (node (lf 24741897609229) (lf 1008898681950502936) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 100067638165556) (lf 16040845519) (lf 16040845519)) (node (lf 131407546245323) (lf 9150621013826612281444) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 963857191810515078) (lf 3408231) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074917) (lf 1117010363385823256) (lf 4094074917) (lf 4094074917)) (node (lf 52232641372183) (lf 112162400469046) (lf 52232641372183) (lf 52232641372183)) (node (lf 1657386792662138960) (lf 87969185464352) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2214846487) (lf 123151744958471) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070832541726) (lf 126454307012636) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1810589) (lf 8634112156672061128762) (lf 1810589) (lf 1810589)) (node (lf 9372063017957162926262) (lf 972854491231846412) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 9740061028098481635332) (lf 3162395) (lf 765699904562872352) (lf 9740061028098481635332)) (node (lf 3288670247) (lf 17046757502) (lf 3288670247) (lf 3288670247)) (node (lf 129206375243971) (lf 100067101294636) (lf 129206375243971) (lf 129206375243971)) (node (lf 134156258156770) (lf 9371909876321398472788) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 10805715081) (lf 3211591) (lf 1071953475720249392) (lf 10805715081)) (node (lf 1062946280693907596) (lf 1008905279020367896) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085556881) (lf 9150422829054728552500) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177957) (lf 1103464381204840456) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972893717) (lf 3309935) (lf 5972893717) (lf 5972893717)) (node (lf 16510279846) (lf 92369446043676) (lf 16510279846) (lf 16510279846)) (node (lf 9076770979996205891734) (lf 7896161326730020814902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958515) (lf 7969669054559328321544) (lf 958515) (lf 958515))) (node (node (lf 1318945) (lf 1053928081825431563) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 9150539909450900865052) (lf 15235375299) (lf 15235375299)) (node (lf 15101321431) (lf 123159530176596) (lf 15101321431) (lf 15101321431)) (node (lf 761917) (lf 76972793774092) (lf 761917) (lf 761917))))) (node (node (node (node (lf 286739) (lf 1153061708850118878) (lf 8191327227616722354196) (lf 286739)) (node (lf 2886000675) (lf 1144008871808172039) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 94569274638376) (lf 15369543813) (lf 15369543813)) (node (lf 53332690018337) (lf 126459138850916) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112710479093893) (lf 3326247) (lf 972868784883023908) (lf 112710479093893)) (node (lf 11342758024) (lf 1035951068658057312) (lf 11342758024) (lf 11342758024)) (node (lf 112713566560397) (lf 8265060173910305767468) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407143297191) (lf 9372062998708729348180) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46731190542357) (lf 3342673) (lf 972891875701358672) (lf 46731190542357)) (node (lf 16040452263) (lf 13690830872) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 8265096207105371308084) (lf 1728707) (lf 1728707)) (node (lf 110621361574202983892762670) (lf 720657312091734036) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 18143888236557) (lf 3219847) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399003) (lf 7822230220953321111580) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885015) (lf 117660227125306) (lf 16711885015) (lf 16711885015)) (node (lf 958565) (lf 5682263784414951669772) (lf 958565) (lf 958565)))) (node (node (node (lf 872488965) (lf 3293443) (lf 8191102048734865047574) (lf 872488965)) (node (lf 1368103) (lf 954863185621057590) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 126455112319016) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005126304) (lf 8412670172889455689804) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 647199) (lf 3309873) (lf 130849266188324) (lf 647199)) (node (lf 129204361715875) (lf 10469212184) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989319) (lf 9150593961442522431532) (lf 6375989319) (lf 6375989319)) (node (lf 66527500738601) (lf 9150612004428334268512) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328744) (lf 963886874261880856) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311307415701) (lf 9371972909123995729972) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773452463) (lf 720658412006014998) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521223348365) (lf 98965106622475) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094074909) (lf 7822257242551085383708) (lf 4094074909) (lf 4094074909)) (node (lf 120960373571738) (lf 8265105217603160948794) (lf 120960373571738) (lf 120960373571738)) (node (lf 7986798647) (lf 6125012663782550487052) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 73735) (lf 3162383) (lf 7305676349792728727578) (lf 73735)) (node (lf 127005875298467) (lf 15301927012) (lf 127005875298467) (lf 127005875298467)) (node (lf 972891882010476680) (lf 9150611973642008690728) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 8634112179769926238370) (lf 9150611993433217990732) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2214731789) (lf 3522875) (lf 792726997066711082) (lf 2214731789)) (node (lf 33538124849165) (lf 1080956277062172696) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716465226540220432) (lf 8412535051706494795828) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 131407411962027) (lf 9150666049822886068324) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 18143619768341) (lf 3228009) (lf 18143619768341) (lf 18143619768341)) (node (lf 16376103093) (lf 1080987063388209176) (lf 16376103093) (lf 16376103093)) (node (lf 122610110881991) (lf 125356540198966) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107185) (lf 134705073340478) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4228112411) (lf 128649974185995) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 139648446742556) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 9371999934020294885434) (lf 14832804045) (lf 14832804045)) (node (lf 141303956299993) (lf 7453250294686092181516) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 756683911430455428) (lf 3440925) (lf 792721502327144480) (lf 756683911430455428)) (node (lf 7046766631) (lf 1026932871938015243) (lf 7046766631) (lf 7046766631)) (node (lf 1053955576194228418) (lf 8633895976193365557292) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1892455) (lf 8855446078252865290324) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 3342663) (lf 1071964470836232254) (lf 14027071633)) (node (lf 1433647) (lf 1116991671687872536) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 117659824472116) (lf 16174948497) (lf 16174948497)) (node (lf 15906676909) (lf 1103503963624030216) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893705) (lf 3441009) (lf 5972893705) (lf 5972893705)) (node (lf 3691421737) (lf 8412471988117571960860) (lf 3691421737) (lf 3691421737)) (node (lf 53332287348821) (lf 8634031089679745056822) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007715) (lf 7969714090555602108424) (lf 1007715) (lf 1007715))) (node (node (lf 53328528777233) (lf 11275395112) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 9150548916650155622428) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862871) (lf 131955623329876) (lf 140202833862871) (lf 140202833862871)) (node (lf 2105565) (lf 8191327223218675843084) (lf 2105565) (lf 2105565))))) (node (node (node (node (lf 1106053) (lf 140204243271902) (lf 8191048005539336503318) (lf 1106053)) (node (lf 15235113123) (lf 12080021515) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 8412526037910170271784) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517712) (lf 139653278580836) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918820095555379332) (lf 3260715) (lf 999892582073188388) (lf 918820095555379332)) (node (lf 58827026571307) (lf 1053967664244621323) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707800064226900869260) (lf 9150503889449974857772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071983720075411622) (lf 9150593984532266614870) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 117108525670547) (lf 3473749) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215841098488869093392) (lf 15301640216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995625029) (lf 8855392017465150701620) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192090799) (lf 1103473178103300116) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143888187405) (lf 3441021) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665770) (lf 8633886960198017777692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570708) (lf 128655343566906) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2007269) (lf 6272559594774731063308) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 936831191234363414) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 12483354682) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 139649252048936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040483) (lf 9150539935839179931724) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302673) (lf 3473717) (lf 122052770775076) (lf 1302673)) (node (lf 1053944579064430763) (lf 1035913683047514136) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027448519) (lf 9150611975841031946284) (lf 14027448519) (lf 14027448519)) (node (lf 13282196226605860044840) (lf 9371981940512506298464) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 84023517438318590189256710) (lf 3490145) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961228892078224) (lf 1053958868151468056) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9003002017000365523092) (lf 9150639001836842729524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372026984762365821102) (lf 1103496267982045206) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6936696433977169445004) (lf 125353386082315) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 8855274910680699322396) (lf 12685107357) (lf 12685107357)) (node (lf 6510321741) (lf 8486511182484352008250) (lf 6510321741) (lf 6510321741)) (node (lf 16712130775) (lf 7969687071156861091852) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1122439) (lf 3293455) (lf 765699900402073632) (lf 1122439)) (node (lf 8486322021408760414342) (lf 15704580202) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118761216049288) (lf 9371999924124690235432) (lf 118761216049288) (lf 118761216049288)) (node (lf 55531981545509) (lf 9150639015030982262860) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5435957257) (lf 3309887) (lf 882798990016888874) (lf 5435957257)) (node (lf 11068316686594672459788) (lf 918828887084204056) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 123709085573325) (lf 9371765743541136310324) (lf 123709085573325) (lf 123709085573325)) (node (lf 1071986469458690218) (lf 9150666050922397696102) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214797335) (lf 3391851) (lf 2214797335) (lf 2214797335)) (node (lf 4228309043) (lf 1117018059967332376) (lf 4228309043) (lf 4228309043)) (node (lf 118211661586583) (lf 136351656640566) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011731837136) (lf 5460866824533992112136) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6375858207) (lf 819740903148535836) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 8486421093999130017820) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001999) (lf 117661435084876) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905708437720) (lf 765688909446594572) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 614411) (lf 3178785) (lf 972865486348337184) (lf 614411)) (node (lf 57727649128485) (lf 1117004865827602443) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132458688581) (lf 9371783753541599313964) (lf 51132458688581) (lf 51132458688581)) (node (lf 65427989127239) (lf 8634103163766457532500) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1543675923) (lf 3260747) (lf 999913472794427454) (lf 1543675923)) (node (lf 7449485359) (lf 954863182198259736) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 128654940913716) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929895) (lf 666609718919331852) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10404098780955983101962) (lf 3391859) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8120623145) (lf 7527046286976412385308) (lf 8120623145) (lf 8120623145)) (node (lf 53332287348761) (lf 9150548930943806783542) (lf 53332287348761) (lf 53332287348761)) (node (lf 811059) (lf 74773770305544) (lf 811059) (lf 811059))) (node (node (lf 10625756950164884619280) (lf 819749693805658123) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11953940565910645915652) (lf 8634085118581622439964) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 14967038159) (lf 125358687682646) (lf 14967038159) (lf 14967038159)) (node (lf 2007229) (lf 720657308400746516) (lf 2007229) (lf 2007229)))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 909808493555646484) (lf 155653)) (node (lf 123156108132508) (lf 963864884028997643) (lf 123156108132508) (lf 123156108132508)) (node (lf 117111747289283) (lf 8634112140179386712092) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699579599) (lf 139652339056726) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 81000833945388945089052676) (lf 3195173) (lf 936836690403262496) (lf 81000833945388945089052676)) (node (lf 7046832169) (lf 1053958870097805396) (lf 7046832169) (lf 7046832169)) (node (lf 12249052440094493458500) (lf 125355869110316) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 108203214782563847118798886) (lf 9150621005030519259220) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403111059) (lf 3457357) (lf 122052770775102) (lf 10403111059)) (node (lf 7449468967) (lf 1116992771199516696) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 8265060178308352278580) (lf 14430150867) (lf 14430150867)) (node (lf 61030076833839) (lf 1103473177566429196) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12550643867) (lf 3375481) (lf 12550643867) (lf 12550643867)) (node (lf 8120508441) (lf 8633850931400998748188) (lf 8120508441) (lf 8120508441)) (node (lf 66526963769369) (lf 9150611981338590085174) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007251) (lf 7453250292487068925960) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335431) (lf 17249018081) (lf 7674566193072293806102) (lf 1335431)) (node (lf 29140078370853) (lf 1053941277911760948) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664488512300269574) (lf 8633913988392851816488) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025179297) (lf 131957099724906) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 253969) (lf 3457325) (lf 96764002959396) (lf 253969)) (node (lf 96218878664867) (lf 1144039658134208523) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 8486457131592242069548) (lf 5436465227) (lf 5436465227)) (node (lf 66527500755045) (lf 9150621006130030886998) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136283269) (lf 3424599) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030849709) (lf 17046683672) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632852) (lf 8412724202890844700724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735727) (lf 1103496267847827476) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85837127663780156267462668) (lf 3383707) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103366643761306) (lf 100066027552796) (lf 103366643761306) (lf 103366643761306)) (node (lf 14967005387) (lf 7896161328929044070458) (lf 14967005387) (lf 14967005387)) (node (lf 8121147495) (lf 7453151215494289850380) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 972859989864153110) (lf 10000343173)) (node (lf 96218610196643) (lf 14228185172) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027382921) (lf 9150539916047970631720) (lf 14027382921) (lf 14027382921)) (node (lf 15369789635) (lf 8486511192379956658252) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695879) (lf 3277113) (lf 882796790993633318) (lf 1695879)) (node (lf 33538393350187) (lf 837761893560287256) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040714443) (lf 9371999926323713490988) (lf 16040714443) (lf 16040714443)) (node (lf 13355992209000575352874) (lf 9372026976508780085344) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 118209782145171) (lf 3457381) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187621) (lf 1026938369496236056) (lf 3557187621) (lf 3557187621)) (node (lf 52232775720983) (lf 102266795671606) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913457) (lf 1103496268653133856) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8117414157133615890572) (lf 196615) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823216705591) (lf 117658213859356) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 8486529196882861523002) (lf 1843421) (lf 1843421)) (node (lf 16577781975) (lf 7969714092754625363980) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 79790579942186610048679940) (lf 3277079) (lf 7453232291282698944544) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 16643981319) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 8486313016404165951532) (lf 13893214411) (lf 13893214411)) (node (lf 13134604253569890156580) (lf 8486466160781729382484) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10805715085) (lf 3195205) (lf 8191264189316566958122) (lf 10805715085)) (node (lf 130304007577741) (lf 12080021528) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948557) (lf 8486340042399976734772) (lf 16174948557) (lf 16174948557)) (node (lf 15906726117) (lf 9372063014101892137072) (lf 15906726117) (lf 15906726117))) (node (node (lf 18143619751945) (lf 3162479) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 1117021358502264856) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 8633995060882726027318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153054011597390000) (lf 666607515802435592) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14966579355) (lf 1026906486007955484) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 8486457122796149047324) (lf 14161600707) (lf 14161600707)) (node (lf 12913288357932668928030) (lf 136353133035596) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 1007709) (lf 8781442889593360089100) (lf 1007709) (lf 1007709))))) (node (node (node (node (lf 155659) (lf 14093884496544902398014) (lf 972858889278570516) (lf 155659)) (node (lf 1335331) (lf 1053936877918584843) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 9371999917527620468764) (lf 13758931077) (lf 13758931077)) (node (lf 53332690051161) (lf 131956428636256) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 112710479126669) (lf 3227943) (lf 792724797103849508) (lf 112710479126669)) (node (lf 96768366002312) (lf 1035945571099918422) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912724082885) (lf 136350985551916) (lf 114912724082885) (lf 114912724082885)) (node (lf 127008828350631) (lf 9371999948313946046548) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 3211601) (lf 8191291226307494019142) (lf 1220629)) (node (lf 16040468655) (lf 1053944574500093976) (lf 16040468655) (lf 16040468655)) (node (lf 1761491) (lf 9150503893848021368884) (lf 1761491) (lf 1761491)) (node (lf 110620845065368920025317422) (lf 1103496267310956556) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 837756402579759250) (lf 3473785) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 6862999529118679597084) (lf 1531963) (lf 1531963)) (node (lf 136903762043093) (lf 9150666024534118629430) (lf 136903762043093) (lf 136903762043093)) (node (lf 135256306630866) (lf 972852292208803848) (lf 135256306630866) (lf 135256306630866)))) (node (node (node (lf 1597603) (lf 3187075) (lf 747680004066017302) (lf 1597603)) (node (lf 55528894341157) (lf 12214255623) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 117659019165736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9445746397716005191888) (lf 139654083887216) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 385035) (lf 3211569) (lf 111055640969252) (lf 385035)) (node (lf 129204227498147) (lf 1117021358502264843) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 8634040091381441675308) (lf 5302214727) (lf 5302214727)) (node (lf 66527500754985) (lf 9372062999808240975958) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 954862087049461892) (lf 3244383) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030833297) (lf 1026932871938015256) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530437) (lf 8486529193584326639668) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485263) (lf 999880489391865876) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 86322065875085) (lf 3506559) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124077) (lf 8412535038512355262492) (lf 4094124077) (lf 4094124077)) (node (lf 122060556353738) (lf 8855392020763685584954) (lf 122060556353738) (lf 122060556353738)) (node (lf 8523800663) (lf 666609717644263436) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 13221666949) (lf 3178765) (lf 84669374955546) (lf 13221666949)) (node (lf 127005338443943) (lf 15033171975) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564237449) (lf 8412724196293774934056) (lf 14564237449) (lf 14564237449)) (node (lf 15504007331) (lf 9371954907919625748556) (lf 15504007331) (lf 15504007331))) (node (node (lf 927837191354318982) (lf 3440955) (lf 8191291208715307974694) (lf 927837191354318982)) (node (lf 33538124898317) (lf 1026913080728420376) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712209) (lf 7527091336166825705524) (lf 1712209) (lf 1712209)) (node (lf 131407546245291) (lf 9371981942711529554020) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 963870385950048390) (lf 3424615) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074901) (lf 1144031961552699416) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215151174) (lf 116560447045686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657386792662138928) (lf 111058929401892) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 4228128799) (lf 123151744958475) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 128653330300956) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305045) (lf 9150620990736868098106) (lf 15101305045) (lf 15101305045)) (node (lf 2039929) (lf 76972793561100) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9740061028098951421958) (lf 3195163) (lf 7305703374689027883040) (lf 9740061028098951421958)) (node (lf 26940786663433) (lf 17046683659) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772262603) (lf 7527091331768779194412) (lf 15772262603) (lf 15772262603)) (node (lf 134155788370116) (lf 8412724220483030745172) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 11879456905) (lf 3227975) (lf 891820483057057854) (lf 11879456905)) (node (lf 8707709976289488486540) (lf 1026919677798285336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178579089) (lf 9371783757939645825076) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177933) (lf 1103473177297993736) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214797321) (lf 3342703) (lf 2214797321) (lf 2214797321)) (node (lf 16510279830) (lf 7527028272577902870556) (lf 16510279830) (lf 16510279830)) (node (lf 9076798002144061472918) (lf 8265096208204882935862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007735) (lf 8191029983444245594120) (lf 1007735) (lf 1007735))) (node (node (lf 53328528793629) (lf 1080949679992307723) (lf 53328528793629) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 9371900838335818137628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321423) (lf 125358553464916) (lf 15101321423) (lf 15101321423)) (node (lf 1711434936395464764) (lf 909804097522712588) (lf 1711434936395464764) (lf 1711434936395464764))))) (node (node (node (node (lf 548883) (lf 140754603131118) (lf 972858890352525332) (lf 548883)) (node (lf 3422904355) (lf 1144008871808172043) (lf 3422904355) (lf 3422904355)) (node (lf 125908377247941) (lf 8412490009113151242280) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 128658162139236) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552835717) (lf 3162411) (lf 91266444738596) (lf 112711552835717)) (node (lf 96768366002312) (lf 1053965467167572064) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912724033677) (lf 8412634126500250615852) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805189808295) (lf 8412724221582542372950) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46732801155093) (lf 3375445) (lf 999913473465630800) (lf 46732801155093)) (node (lf 1450033) (lf 14227767320) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 8412670159695316156468) (lf 1728659) (lf 1728659)) (node (lf 132507192090855) (lf 1103469879568367636) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 33537319477275) (lf 3375485) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576115755) (lf 8264952078723155656732) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 123157785346106) (lf 15101272277) (lf 15101272277)) (node (lf 958549) (lf 5903624713299868942348) (lf 958549) (lf 958549)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 747680008495218710) (lf 1409359877)) (node (lf 56627600613411) (lf 1035927978913873974) (lf 56627600613411) (lf 56627600613411)) (node (lf 15503909063) (lf 128654135607336) (lf 15503909063) (lf 15503909063)) (node (lf 9445746397715736690848) (lf 8486457149184428113996) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 647215) (lf 3326257) (lf 936856480001851428) (lf 647215)) (node (lf 129205167055019) (lf 954848888546885656) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 9371954890327439704108) (lf 7449731143) (lf 7449731143)) (node (lf 66528037642281) (lf 8634112177562782056544) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47830836387863) (lf 3375457) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855234388183685070992) (lf 1008922871206674456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9003002018649834406084) (lf 8634112153373526245428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372026984762366017742) (lf 82471224328214) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 121506840682645) (lf 116557292929035) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094009373) (lf 8264979100320919928860) (lf 4094009373) (lf 4094009373)) (node (lf 122059885199514) (lf 9150548933142830039098) (lf 122059885199514) (lf 122059885199514)) (node (lf 7986667575) (lf 6272586616372495335436) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 188423) (lf 3211535) (lf 7453250302382673575962) (lf 188423)) (node (lf 127005875364007) (lf 15301640203) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362498449544) (lf 8855473075661373751336) (lf 114362498449544) (lf 114362498449544)) (node (lf 1876069) (lf 9371972922318135263308) (lf 1876069) (lf 1876069))) (node (node (lf 5435957261) (lf 3162431) (lf 7969786166841337839658) (lf 5435957261)) (node (lf 11068316686594672508964) (lf 1116985074618007576) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12396716473473078771728) (lf 8486322028001467220020) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131407411765419) (lf 9372026978707803340900) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 13745439023113) (lf 3309929) (lf 13745439023113) (lf 13745439023113)) (node (lf 134153036538004) (lf 1117015860944044056) (lf 134153036538004) (lf 134153036538004)) (node (lf 122610110881943) (lf 126456051843126) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 130849736343614) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375596059) (lf 131948911722507) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 7822338307344378200092) (lf 5033730115) (lf 5033730115)) (node (lf 14832803997) (lf 9150666026733141884986) (lf 14832803997) (lf 14832803997)) (node (lf 1153058410315284696) (lf 7674611223571009454092) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 106507) (lf 3473693) (lf 882793492458749984) (lf 106507)) (node (lf 57727112241161) (lf 1053954470104891403) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9371765739143089799212) (lf 1679437) (lf 1679437)) (node (lf 57731273482311) (lf 9150593983432754987092) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14027202705) (lf 3162443) (lf 972886377069330494) (lf 14027202705)) (node (lf 3288719403) (lf 1144013269854748696) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 123157382692916) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906480301) (lf 74775045931016) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 3457393) (lf 1269787) (lf 1269787)) (node (lf 3691421721) (lf 9150341751067296202780) (lf 3691421721) (lf 3691421721)) (node (lf 66526426882133) (lf 9150539923744552026166) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007699) (lf 747672307484622856) (lf 1007699) (lf 1007699))) (node (node (lf 53328528744465) (lf 1026913080728420363) (lf 53328528744465) (lf 53328528744465)) (node (lf 55530505150469) (lf 9371909845535072895004) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025162911) (lf 136353669906516) (lf 123710025162911) (lf 123710025162911)) (node (lf 2105533) (lf 5903633724897170210836) (lf 2105533) (lf 2105533))))) (node (node (node (node (lf 1204357) (lf 17249067257) (lf 6125039690877872898070) (lf 1204357)) (node (lf 124256223805603) (lf 954862086109429812) (lf 124256223805603) (lf 124256223805603)) (node (lf 8412670172895966150788) (lf 100066832859176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517664) (lf 128658296356966) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 918828891648401540) (lf 3309867) (lf 93465468026916) (lf 918828891648401540)) (node (lf 58827831877675) (lf 1080989263955099748) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 9371864818334892130348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1108012517094375590) (lf 9371954913417183887446) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117110136283283) (lf 3490133) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795126824) (lf 15435874328) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 51133264076869) (lf 9150539922645040398388) (lf 51133264076869) (lf 51133264076869)) (node (lf 140203907735783) (lf 1103478675661520916) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 33537319477269) (lf 3473789) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 8855247889082935050268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967087307) (lf 131953878499386) (lf 14967087307) (lf 14967087307)) (node (lf 2007253) (lf 6493920523659648335884) (lf 2007253) (lf 2007253)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 972859988790198294) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 12482723851) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382981) (lf 7822338313941447966760) (lf 14027382981) (lf 14027382981)) (node (lf 7181475939) (lf 9371900864724097204300) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433745) (lf 3506485) (lf 130849266532388) (lf 1433745)) (node (lf 1053944578930204834) (lf 1053928081825431576) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14966989007) (lf 9371972904725949218860) (lf 14966989007) (lf 14966989007)) (node (lf 1925227) (lf 8855491120846208843872) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546404981246148614) (lf 3514795) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 1080980466318344216) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 9371999930721760002100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9372026984762097385646) (lf 1103473178908606496) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 8117288054694580748428) (lf 128651921014795) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685058221) (lf 9150422815860589019164) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 8634085135074296856634) (lf 6510321693) (lf 6510321693)) (node (lf 16712130743) (lf 8781343810401557757964) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1237127) (lf 3326223) (lf 909815090625413152) (lf 1237127)) (node (lf 8486322024707362447494) (lf 15704342539) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1663051) (lf 9150666016837537234984) (lf 1663051) (lf 1663051)) (node (lf 57731139018789) (lf 9371999943915899535436) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288604689) (lf 3326271) (lf 972870983906476074) (lf 3288604689)) (node (lf 103915728511147) (lf 954857684640038936) (lf 103915728511147) (lf 103915728511147)) (node (lf 132505178595533) (lf 102266661453876) (lf 132505178595533) (lf 132505178595533)) (node (lf 1071986469458493610) (lf 9372026979807314968678) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 48930482233367) (lf 3441003) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691405335) (lf 1053968763756265496) (lf 3691405335) (lf 3691405335)) (node (lf 135804653068487) (lf 139650191573046) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153054011731837104) (lf 6272523563778688778248) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805829787) (lf 10470088732) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 8633995046589074866204) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701911) (lf 123158993305676) (lf 69825498701911) (lf 69825498701911)) (node (lf 140754200461528) (lf 792710504392294412) (lf 140754200461528) (lf 140754200461528)))) (node (node (node (lf 1155085) (lf 3244321) (lf 999887084515213344) (lf 1155085)) (node (lf 2751766537) (lf 1008922873824018516) (lf 2751766537) (lf 2751766537)) (node (lf 42336231399437) (lf 112161729380396) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273252903) (lf 9150611997831264501844) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 3342667) (lf 114356189265982) (lf 1812127763)) (node (lf 3154468903) (lf 963870381587218456) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 131953475846196) (lf 5704933443) (lf 5704933443)) (node (lf 69826572574827) (lf 1103464381473275916) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10404224882845128286218) (lf 3424627) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8120623129) (lf 7822194192156302082076) (lf 8120623129) (lf 8120623129)) (node (lf 66526426882073) (lf 9371909859828724056118) (lf 66526426882073) (lf 66526426882073)) (node (lf 679987) (lf 7453232278088559411208) (lf 679987) (lf 679987))) (node (node (lf 123705863954589) (lf 837764092583575563) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940565911115702276) (lf 8855446047466539712540) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17114587351) (lf 126458199326806) (lf 17114587351) (lf 17114587351)) (node (lf 1941725) (lf 7969714097152671875092) (lf 1941725) (lf 1941725)))))) (node (node (node (node (node (lf 286725) (lf 69826438225983) (lf 81370840072212) (lf 286725)) (node (lf 1008894837821505680) (lf 1008900880973791243) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311491) (lf 9150620974244193681436) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699579551) (lf 125359358771296) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 81000834017446539126980612) (lf 3227941) (lf 8191327234213792120864) (lf 81000834017446539126980612)) (node (lf 57727649128457) (lf 1053958868151468043) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249052440094493458444) (lf 126455380754476) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 108203214755541699262988326) (lf 9371981933915436531796) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161207443) (lf 3490125) (lf 130849266532414) (lf 14161207443)) (node (lf 7449600047) (lf 1144014369366392856) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 8412634130898297126964) (lf 1745107) (lf 1745107)) (node (lf 69826438324303) (lf 134699570151436) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671579283) (lf 3408249) (lf 10671579283) (lf 10671579283)) (node (lf 1405152774043533336) (lf 9150359765465805717532) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 12691900407449987498008) (lf 9150620988537844842550) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2023651) (lf 792708305369038856) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597575) (lf 17248952545) (lf 7969714098252183502870) (lf 1597575)) (node (lf 55528357437477) (lf 1080962875676033076) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736546106338197510) (lf 9150422822457658785832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123710025113761) (lf 136355146301546) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385041) (lf 3506477) (lf 1071953475719790628) (lf 385041)) (node (lf 102816082665643) (lf 1053968765702455398) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 8634031084182186917932) (lf 5436465223) (lf 5436465223)) (node (lf 57731273498665) (lf 9371981935014948159574) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 810733704834072708) (lf 3490135) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849705) (lf 954875276826345496) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974708232082422267924) (lf 8486511179185817124916) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203773485287) (lf 936830094608564244) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85837127663781805736230924) (lf 3408255) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12550750362) (lf 7527091322972686172188) (lf 12550750362) (lf 12550750362)) (node (lf 14967005339) (lf 8265096210403906191418) (lf 14967005339) (lf 14967005339)) (node (lf 8121147479) (lf 7674512144379207122956) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221568645) (lf 3260681) (lf 7969714100451206758426) (lf 13221568645)) (node (lf 100616656707747) (lf 14227767307) (lf 100616656707747) (lf 100616656707747)) (node (lf 14564253833) (lf 8412679160297501147176) (lf 14564253833) (lf 14564253833)) (node (lf 15369789603) (lf 8634085144969901506636) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433759) (lf 3309881) (lf 909818389160509478) (lf 1433759)) (node (lf 26941055131661) (lf 11274616856) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 9150666019036560490540) (lf 14966972615) (lf 14966972615)) (node (lf 13355992207350703931434) (lf 9372063005305799114848) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 118209782210711) (lf 3506533) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187605) (lf 1035945568885194776) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 8633913996089433210934) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856716849) (lf 1103500666699710496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302559) (lf 1105944) (lf 1302559) (lf 1302559)) (node (lf 69823216705583) (lf 123155772080156) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810645) (lf 9150611983537613340730) (lf 1810645) (lf 1810645)) (node (lf 16577781943) (lf 765688905285795852) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9739988966106397196292) (lf 3293463) (lf 7453250305681208459296) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 16644104312) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 8633886968994110799916) (lf 129206509478091) (lf 129206509478091)) (node (lf 13134604255219358924836) (lf 8634040113371674230868) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 11879456909) (lf 3227973) (lf 909820590197129258) (lf 11879456909)) (node (lf 846773498580123788) (lf 954862082686615576) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027432081) (lf 8633913994989921583156) (lf 14027432081) (lf 14027432081)) (node (lf 15906726093) (lf 1103458883646619656) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214797333) (lf 3260783) (lf 2214797333) (lf 2214797333)) (node (lf 135801968320663) (lf 1117024657037197336) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 9150503894947532996662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974965) (lf 5903633718300100444168) (lf 974965) (lf 974965))) (node (node (lf 14966579351) (lf 1026906483658555403) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 8634031075386093895708) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424395685918) (lf 139651667968076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1007677) (lf 882782497342472204) (lf 1007677) (lf 1007677))))) (node (node (node (node (lf 286731) (lf 141304358953199) (lf 7674755343157132083220) (lf 286731)) (node (lf 2617548835) (lf 1080958476085461003) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 9150666010240467468316) (lf 15369674949) (lf 15369674949)) (node (lf 53332690051153) (lf 136354475212896) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 112711552868493) (lf 3260711) (lf 91263626166308) (lf 112711552868493)) (node (lf 11812544678) (lf 1144031961552699403) (lf 11812544678) (lf 11812544678)) (node (lf 121510062301387) (lf 139649520484396) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805726941383) (lf 9150666041026793046100) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 46732801122323) (lf 3244369) (lf 999907975907491910) (lf 46732801122323)) (node (lf 11745452199) (lf 1116994970222805016) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 9371864822732938641460) (lf 14430134467) (lf 14430134467)) (node (lf 110621361578709332567638062) (lf 1103503963892465676) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (node (lf 34638710399027) (lf 98966515908636) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272279) (lf 112162668904506) (lf 15101272279) (lf 15101272279)) (node (lf 2007157) (lf 74773770518536) (lf 2007157) (lf 2007157)))) (node (node (node (lf 873787397950718084) (lf 3195139) (lf 82467533127702) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 12214919222) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503777987) (lf 123156577386536) (lf 15503777987) (lf 15503777987)) (node (lf 8302034753247350751392) (lf 139654620758136) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 647179) (lf 3244337) (lf 118753161887780) (lf 647179)) (node (lf 129205167038635) (lf 1144042957273284714) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 9150548925446248644652) (lf 6375989323) (lf 6375989323)) (node (lf 66528037642341) (lf 8634103170363527299168) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7822230220957683957892) (lf 3277151) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030800529) (lf 1080976068271767576) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311307530389) (lf 8634103146174271488052) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773485231) (lf 1103512760522489876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 103914386186389) (lf 3539327) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124061) (lf 9371765730346996776988) (lf 4094124061) (lf 4094124061)) (node (lf 122060556353690) (lf 9150539925943575281722) (lf 122060556353690) (lf 122060556353690)) (node (lf 8523800631) (lf 8781316788803793485836) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 882786900221427845) (lf 3195149) (lf 7453232287984164061210) (lf 882786900221427845)) (node (lf 127005875314855) (lf 15033491552) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564335753) (lf 8486529186987256873000) (lf 14564335753) (lf 14564335753)) (node (lf 15772442819) (lf 8486529206778466173004) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187857) (lf 3473723) (lf 999890383721447462) (lf 1187857)) (node (lf 33538393350181) (lf 1035920280117379096) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192781) (lf 7822239241346715402292) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900137643) (lf 9150639028225121796196) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 963870386419851398) (lf 3457383) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3557072917) (lf 1026943867054456856) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 117659958689846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792661942320) (lf 1103496269055787046) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 6375612447) (lf 125351036649483) (lf 6375612447) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 131951865233436) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305037) (lf 9371981919621785370682) (lf 15101305037) (lf 15101305037)) (node (lf 8121032793) (lf 7453232280287582666764) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 11342520453) (lf 3277083) (lf 7969786161343779700768) (lf 11342520453)) (node (lf 57727649128487) (lf 1008918473160097799) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 7822239236948668891180) (lf 15772278987) (lf 15772278987)) (node (lf 1099008066820260036) (lf 8486511196778003169364) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14026940553) (lf 3260743) (lf 972885277557686334) (lf 14026940553)) (node (lf 1062952877763674252) (lf 1035926877187244056) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16175079633) (lf 112162266251316) (lf 16175079633) (lf 16175079633)) (node (lf 16175177901) (lf 134699301715976) (lf 16175177901) (lf 16175177901))) (node (node (lf 48930482233353) (lf 3375473) (lf 48930482233353) (lf 48930482233353)) (node (lf 135252212498582) (lf 7822176177757792567324) (lf 135252212498582) (lf 135252212498582)) (node (lf 9076798001593970114710) (lf 8412670160794827784246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974947) (lf 6272586614173472079880) (lf 974947) (lf 974947))) (node (node (lf 53328528793625) (lf 1116978478555529244) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 8486466129995403804700) (lf 1613893) (lf 1613893)) (node (lf 17114603743) (lf 126458065109076) (lf 17114603743) (lf 17114603743)) (node (lf 2105589) (lf 8781559983183671934988) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 548899) (lf 140754603131102) (lf 1071938082557460500) (lf 548899)) (node (lf 11476983971) (lf 819754097288069172) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 8855211866882985787432) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332555735073) (lf 131956697071716) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 112711552966797) (lf 3195179) (lf 909820588183601188) (lf 112711552966797)) (node (lf 11812544648) (lf 1053965465221333003) (lf 11812544648) (lf 11812544648)) (node (lf 8707854109071898132676) (lf 8486421102795223040044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108016365720846534) (lf 8634085150467459645526) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46732801187861) (lf 3391829) (lf 999917871512141912) (lf 46732801187861)) (node (lf 62125695688745) (lf 14362001432) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 8486457135990288580660) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 720657312494387220) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 51129505521691) (lf 3391869) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576115739) (lf 8412526031313100505116) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885013) (lf 125356808634426) (lf 16711885013) (lf 16711885013)) (node (lf 958517) (lf 666609713080860684) (lf 958517) (lf 958517)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 792716001950433302) (lf 2483101701)) (node (lf 56628540153895) (lf 1080963973643681803) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023044291) (lf 131952670539816) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746396616225063072) (lf 8634031101774372962380) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 81605370723245044590002182) (lf 3391797) (lf 1071964470836232228) (lf 81605370723245044590002182)) (node (lf 837765199746654370) (lf 1008892084880637976) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449862223) (lf 8486529189186280128556) (lf 7449862223) (lf 7449862223)) (node (lf 13282160193960349040680) (lf 8855473106447699329120) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 47832447000599) (lf 3408225) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026328720) (lf 1026937269984591896) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834406036) (lf 8855473082258443518004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762366017710) (lf 134700241240086) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 103914654638221) (lf 117656804573195) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107381) (lf 8412553052910864777244) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 9371909862027747311674) (lf 1810525) (lf 1810525)) (node (lf 17114800375) (lf 7305604284502109274124) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 319495) (lf 3244303) (lf 972862187813453850) (lf 319495)) (node (lf 6715398561535624495238) (lf 15436144742) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118760544960648) (lf 9150620980841263448104) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731139264581) (lf 9150621000632472748108) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 2214731785) (lf 3244351) (lf 792726999885283370) (lf 2214731785)) (node (lf 11068316686594672508940) (lf 810742494416699416) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12396716473473078755344) (lf 8633895980591412068404) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 129207851638955) (lf 9372063007504822370404) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1677910037) (lf 3342697) (lf 1677910037) (lf 1677910037)) (node (lf 16376045716) (lf 1144037459110920216) (lf 16376045716) (lf 16376045716)) (node (lf 119311441649815) (lf 128655075131446) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057660081) (lf 1103503968992739416) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4228112407) (lf 774704900767711243) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 8265060165114212745244) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 9372062984415078187066) (lf 14832738461) (lf 14832738461)) (node (lf 140754200477940) (lf 7969759128750899150860) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 221195) (lf 3490077) (lf 891800691847708704) (lf 221195)) (node (lf 3288670245) (lf 1080976068271767559) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921925) (lf 102266124582956) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029942616135) (lf 9371954912317672259668) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7674638256168252833928) (lf 3195211) (lf 972888576092618814) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 12214255640) (lf 3288719399) (lf 3288719399)) (node (lf 8855446076609906966672) (lf 125356405981236) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8855504637150434525356) (lf 666609718516678668) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 32437673631771) (lf 3482023) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623157) (lf 6715389547731715719196) (lf 8120623157) (lf 8120623157)) (node (lf 48934106603545) (lf 9371900852629469298742) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007667) (lf 909801896485879816) (lf 1007667) (lf 1007667))) (node (node (lf 10625473221738958618640) (lf 1080956277062172679) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11953868503918561476612) (lf 8412724189696705167388) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140202833862863) (lf 139652204838996) (lf 140202833862863) (lf 140202833862863)) (node (lf 2007277) (lf 675621312126959636) (lf 2007277) (lf 2007277))))) (node (node (node (node (lf 1335429) (lf 17249067249) (lf 6493974572352735019030) (lf 1335429)) (node (lf 29139809902627) (lf 963869285364187188) (lf 29139809902627) (lf 29139809902627)) (node (lf 1630279) (lf 7896026211044618059816) (lf 1630279) (lf 1630279)) (node (lf 12986944728738332016672) (lf 131956831289446) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 918828892453732493) (lf 3375405) (lf 96761184387108) (lf 918828892453732493)) (node (lf 90067113590792198824411146) (lf 1080989262411497483) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 7896161321232462676012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1108016365720617126) (lf 8634103164865969160278) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516339626117) (lf 3539285) (lf 99516339626117) (lf 99516339626117)) (node (lf 91882494582086001678942224) (lf 15704342552) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 9371900851529957670964) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058063) (lf 134700107022356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 33537050976269) (lf 3506557) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178115550791936065562) (lf 9150395794262824747036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967087259) (lf 136351925076026) (lf 14967087259) (lf 14967087259)) (node (lf 2007221) (lf 666609714825691148) (lf 2007221) (lf 2007221)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 999881586957074454) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1026922976333217803) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564253893) (lf 8265060171711282511912) (lf 14564253893) (lf 14564253893)) (node (lf 7181492323) (lf 8412679180088710447180) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695889) (lf 3522869) (lf 7453277330577507614758) (lf 1695889)) (node (lf 1053944579064422562) (lf 1116978477548142616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040730831) (lf 9150620983040286703660) (lf 16040730831) (lf 16040730831)) (node (lf 61030076604459) (lf 9150639026026098540640) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546408279848181766) (lf 3375461) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959857203) (lf 1117009263874179096) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 9150666023434607001652) (lf 1761367) (lf 1761367)) (node (lf 9372022478413690945710) (lf 87968782467104) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8117414157133615939732) (lf 92361661284363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058205) (lf 9371783744745506291740) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 8855446063959214129210) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 720652908609404940) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1368199) (lf 3162391) (lf 972865486348124192) (lf 1368199)) (node (lf 8486322024707295297670) (lf 16107044871) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 98967589650476) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13134604255219359170628) (lf 9372062994310682837068) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 5436088337) (lf 3350935) (lf 93465468190762) (lf 5436088337)) (node (lf 97318390292621) (lf 1008900880973791256) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206735) (lf 7822257255745224917044) (lf 15101206735) (lf 15101206735)) (node (lf 1062978719843958954) (lf 9372063008604333998182) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1677910025) (lf 3457387) (lf 1677910025) (lf 1677910025)) (node (lf 4228309031) (lf 1080990361923141656) (lf 4228309031) (lf 4228309031)) (node (lf 122609976533143) (lf 7822338321638029361206) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919390896) (lf 5534689829625983565832) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805829783) (lf 10469212171) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 9150503880653881835548) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701855) (lf 125358016593996) (lf 69825498701855) (lf 69825498701855)) (node (lf 1040507) (lf 7453277316283856453644) (lf 1040507) (lf 1040507)))) (node (node (node (lf 42333143932933) (lf 3277089) (lf 87967910051872) (lf 42333143932933)) (node (lf 7046766629) (lf 1008922871206674443) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 116559775957036) (lf 51132727140421) (lf 51132727140421)) (node (lf 61029808365639) (lf 9371972926716181774420) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10134659219) (lf 3375437) (lf 999917870841004094) (lf 10134659219)) (node (lf 4228243499) (lf 1008906378532012056) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 136351522422836) (lf 5704933395) (lf 5704933395)) (node (lf 69826572574823) (lf 720652914045222924) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10404224882845061103626) (lf 3473779) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 3557105689) (lf 7895981168451274506268) (lf 3557105689) (lf 3557105689)) (node (lf 66526963769429) (lf 8634085132875273601078) (lf 66526963769429) (lf 66526963769429)) (node (lf 111830139851395718072385586) (lf 7969741112153366380552) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123705863938193) (lf 11543085067) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758931139) (lf 9150593952646429409308) (lf 13758931139) (lf 13758931139)) (node (lf 14967038111) (lf 128657222615126) (lf 14967038111) (lf 14967038111)) (node (lf 1941693) (lf 720657311219318804) (lf 1941693) (lf 1941693)))))) (node (node (node (node (node (lf 548869) (lf 14093884496544902529118) (lf 7453232284685629177876) (lf 548869)) (node (lf 123156108132496) (lf 1026915279751708683) (lf 123156108132496) (lf 123156108132496)) (node (lf 14295867589) (lf 9371981903129110954012) (lf 14295867589) (lf 14295867589)) (node (lf 9371954918370892693662) (lf 126458870415456) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 81000834017453136196747268) (lf 3162407) (lf 972865487422292000) (lf 81000834017453136196747268)) (node (lf 7046766601) (lf 1080980466318344203) (lf 7046766601) (lf 7046766601)) (node (lf 12249052438445024641036) (lf 128654404042796) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131407143526599) (lf 8855491114249139077204) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3539277) (lf 999906876395864132) (lf 14161240211)) (node (lf 11879702699) (lf 12482723864) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 8486421107193269551156) (lf 14295916739) (lf 14295916739)) (node (lf 69826438324271) (lf 76974068842508) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12550660251) (lf 3424633) (lf 12550660251) (lf 12550660251)) (node (lf 1405189058061565992) (lf 9371720694350722990108) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 123709622509781) (lf 9371981917422762115126) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023635) (lf 7453277314084833198088) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335443) (lf 1157564758855909600) (lf 8191075027137100775446) (lf 1335443)) (node (lf 55528894308389) (lf 1116991672695062580) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736550504384708614) (lf 112161460944936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709890961569) (lf 139653681234026) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 647185) (lf 3522861) (lf 107756703432740) (lf 647185)) (node (lf 129204361732267) (lf 1080992562489983082) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 9150539918246993887276) (lf 6376005711) (lf 6376005711)) (node (lf 66528037642343) (lf 9150639020528540401750) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 954848892909928580) (lf 3342681) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97318390276241) (lf 963882476215304216) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726246480931749908) (lf 8634085131775761973300) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 131407411994831) (lf 972858891627593748) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 88521223397525) (lf 3441023) (lf 88521223397525) (lf 88521223397525)) (node (lf 1548349) (lf 7822239228152575868956) (lf 1548349) (lf 1548349)) (node (lf 14966939803) (lf 8486457139288823463994) (lf 14966939803) (lf 14966939803)) (node (lf 8121147447) (lf 7969660049559096819724) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10000375941) (lf 3293449) (lf 765696601867190298) (lf 10000375941)) (node (lf 127004935774371) (lf 14362402902) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564335813) (lf 9150548923247225389096) (lf 14564335813) (lf 14564335813)) (node (lf 15772475619) (lf 8855446073854818779212) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695903) (lf 3359035) (lf 91266444935206) (lf 1695903)) (node (lf 33538124898341) (lf 963862685005709336) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714439) (lf 9372062976718496792620) (lf 16040714439) (lf 16040714439)) (node (lf 109412288176132714901618730) (lf 8855473108646722584676) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 819742003734659206) (lf 3359079) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33538661834789) (lf 1080981565829988376) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232641470535) (lf 9371783759039157452854) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129454063665) (lf 1103503965234642976) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214846491) (lf 196619) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 125354795368476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810637) (lf 9371972912422530613306) (lf 1810637) (lf 1810637)) (node (lf 16577650871) (lf 909804095509135372) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9740061023700435124228) (lf 3326231) (lf 7969759139746015428640) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 16643981323) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980291) (lf 9150395803058917769260) (lf 13758980291) (lf 13758980291)) (node (lf 1099008066820260036) (lf 9150548947436481200212) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14026940557) (lf 3162439) (lf 972874283515314224) (lf 14026940557)) (node (lf 1062952877965025450) (lf 963869282075574296) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 132506252353741) (lf 8855274923874838855732) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906726061) (lf 1103463281693196296) (lf 15906726061) (lf 15906726061))) (node (node (lf 1677893641) (lf 3285391) (lf 1677893641) (lf 1677893641)) (node (lf 12282282134) (lf 1144050653250650136) (lf 12282282134) (lf 12282282134)) (node (lf 9076798002144061571222) (lf 9371864823832450269238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958547) (lf 675614715057192968) (lf 958547) (lf 958547))) (node (node (lf 999887088878043286) (lf 1053928083772227612) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14161633475) (lf 8855392004271011168284) (lf 14161633475) (lf 14161633475)) (node (lf 12913288357382309134366) (lf 117661971955796) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 958557) (lf 972854491232059404) (lf 958557) (lf 958557))))) (node (node (node (node (lf 548875) (lf 140204310388959) (lf 7969930269934786052116) (lf 548875)) (node (lf 2885984291) (lf 1116987273641295883) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 9372062967922403770396) (lf 14295801989) (lf 14295801989)) (node (lf 53332690018385) (lf 139653010145376) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95118293049477) (lf 3309863) (lf 909818389160312868) (lf 95118293049477)) (node (lf 96768366002312) (lf 1026943867054456843) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912724082829) (lf 7822338316140471222316) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726941351) (lf 9372026969911710318676) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 29139004497941) (lf 3293521) (lf 8781650087062056714310) (lf 29139004497941)) (node (lf 16040452267) (lf 1144016568389681176) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 7896161325630509187124) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332299202606) (lf 1103512759985618956) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18143888236565) (lf 3187075) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638710399019) (lf 7527082315773431414812) (lf 34638710399019) (lf 34638710399019)) (node (lf 136904298930391) (lf 116560715481146) (lf 136904298930391) (lf 136904298930391)) (node (lf 991349) (lf 5534689831825006821388) (lf 991349) (lf 991349)))) (node (node (node (lf 1089541) (lf 3252619) (lf 82470351699990) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 12214255627) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430101703) (lf 125355600674856) (lf 14430101703) (lf 14430101703)) (node (lf 9445746397716005191840) (lf 8265096220299510841420) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 385055) (lf 3260721) (lf 6979829796) (lf 385055)) (node (lf 102816082649251) (lf 1117024657037197323) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 8634085127377715462188) (lf 7449731147) (lf 7449731147)) (node (lf 62129454227497) (lf 8855464099248444571744) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 954862087519248516) (lf 3293535) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 797232803100295312) (lf 1144026463994478616) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 117112149942421) (lf 9150611980239078457396) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452495) (lf 1103469879702585366) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 103914386186381) (lf 85770966892555) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094074925) (lf 102265050841116) (lf 4094074925) (lf 4094074925)) (node (lf 122060556288154) (lf 9371900854828492554298) (lf 122060556288154) (lf 122060556288154)) (node (lf 7986798679) (lf 675616914080448524) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1105927) (lf 3244301) (lf 6494019610548032061466) (lf 1105927)) (node (lf 100617059360931) (lf 15033171979) (lf 100617059360931) (lf 100617059360931)) (node (lf 118761216065732) (lf 8855464068462118993960) (lf 118761216065732) (lf 118761216065732)) (node (lf 15772442787) (lf 8634103159368411021388) (lf 15772442787) (lf 15772442787))) (node (node (lf 1140957193) (lf 3506491) (lf 8781650069469870669862) (lf 1140957193)) (node (lf 26941055082509) (lf 1053934678895296536) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502292496) (lf 8264961099116549947444) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407411962059) (lf 9371999957110039068772) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7896026205551422750854) (lf 3178857) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93091568025196665124454420) (lf 1035951066443415576) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 123157516910646) (lf 119311441748119) (lf 119311441748119)) (node (lf 1657386792259289136) (lf 134704133701694) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2080595991) (lf 126452897726488) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 136349911810076) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 9150639005135377612858) (lf 15101304989) (lf 15101304989)) (node (lf 13872496543863466164312) (lf 7231889365801174908940) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11342585993) (lf 3375389) (lf 8191147090228696973344) (lf 11342585993)) (node (lf 2751782921) (lf 1008918473160097803) (lf 2751782921) (lf 2751782921)) (node (lf 15772246211) (lf 8412535047308448284716) (lf 15772246211) (lf 15772246211)) (node (lf 134156258156740) (lf 8634085149367948017748) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 11879587985) (lf 3293511) (lf 107759119401022) (lf 11879587985)) (node (lf 1062952877965025420) (lf 1053941275965161496) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15101206673) (lf 116560312827956) (lf 15101206673) (lf 15101206673)) (node (lf 15906676941) (lf 1103490769484300296) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972959257) (lf 3408241) (lf 5972959257) (lf 5972959257)) (node (lf 135252212498582) (lf 8264898035527627112476) (lf 135252212498582) (lf 135252212498582)) (node (lf 1777753) (lf 8486457137089800208438) (lf 1777753) (lf 1777753)) (node (lf 974931) (lf 720650711330979848) (lf 974931) (lf 974931))) (node (node (lf 53328528777241) (lf 774711497837576203) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 8634040082585348653084) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321375) (lf 128657088397396) (lf 15101321375) (lf 15101321375)) (node (lf 2105581) (lf 7969930265536739541004) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140754603065566) (lf 693636810148102166) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 12080701492) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 98967321215016) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332287299617) (lf 136354743648356) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 774704907479523460) (lf 3244331) (lf 972870983906312228) (lf 774704907479523460)) (node (lf 1400875) (lf 1117015860944044043) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 8633995055385167888428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108016365720846502) (lf 8855446079352376918102) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 99516339626131) (lf 3424597) (lf 1071978764487688286) (lf 99516339626131)) (node (lf 62125695672361) (lf 15033171992) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972369477) (lf 8634031088580233429044) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192090831) (lf 134700106809364) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 15944730714125) (lf 3416479) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 8486313007608072929308) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 126456320278586) (lf 16711950553) (lf 16711950553)) (node (lf 2040053) (lf 6124985642184786214924) (lf 2040053) (lf 2040053)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 882787994900611094) (lf 4630585349)) (node (lf 56628540203047) (lf 12482723847) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 136350717116456) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859683) (lf 8855392030659290234956) (lf 1859683) (lf 1859683))) (node (node (lf 1187975) (lf 3424565) (lf 1071971067906097188) (lf 1187975)) (node (lf 1053937981860438178) (lf 1026906483658555416) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14027448523) (lf 8634103141776224976940) (lf 14027448523) (lf 14027448523)) (node (lf 13282196222757368004648) (lf 9150621011627589025888) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 84022336846697872777953286) (lf 3440993) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080961229026295952) (lf 1035944469373550616) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9002984002601856041108) (lf 9371981916323250487348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8855513644349823500462) (lf 82471626981398) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 103914386137229) (lf 123154362793995) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107373) (lf 8633913981795782049820) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 8412724206189379584058) (lf 6510321749) (lf 6510321749)) (node (lf 16712130791) (lf 7453178237092054122508) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 581639) (lf 3260687) (lf 999883785980330010) (lf 581639)) (node (lf 8486285992611741450374) (lf 15435874315) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118761216065672) (lf 9150638995239772962856) (lf 118761216065672) (lf 118761216065672)) (node (lf 57731139264549) (lf 9371981929517390020684) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 3288473609) (lf 3277119) (lf 8781442906086034505770) (lf 3288473609)) (node (lf 11068316684945203691532) (lf 11543085080) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027448525) (lf 8855256909476329340980) (lf 14027448525) (lf 14027448525)) (node (lf 1071986469458690250) (lf 9150639029324633423974) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 18143619768329) (lf 3359083) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 1080989262411497496) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 131953610063926) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419117745) (lf 118755511042136) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6375596055) (lf 810733703893778460) (lf 6375596055) (lf 6375596055)) (node (lf 5570650179) (lf 8412634117704157593628) (lf 5570650179) (lf 5570650179)) (node (lf 1826911) (lf 116561923440716) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284696) (lf 8191120057635816423436) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 352267) (lf 3522845) (lf 936836688792502304) (lf 352267)) (node (lf 26940786647049) (lf 1080976068271767563) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140427) (lf 9150422824656682041388) (lf 51132727140427) (lf 51132727140427)) (node (lf 61029942616103) (lf 8486529211176512684116) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1204243) (lf 3244363) (lf 972891874627551294) (lf 1204243)) (node (lf 4228259887) (lf 918834384642424856) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 126455917625396) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1103463281961631756) (lf 1957999) (lf 1957999))) (node (node (lf 32437539397651) (lf 3359091) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691323417) (lf 94568469331996) (lf 3691323417) (lf 3691323417)) (node (lf 66526963769431) (lf 8486466144289054965814) (lf 66526963769431) (lf 66526963769431)) (node (lf 811091) (lf 972852292208590856) (lf 811091) (lf 811091))) (node (node (lf 87046200935750735069642768) (lf 1080956277062172683) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940561512599404548) (lf 8486511165991677591580) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140202833862815) (lf 123159664394326) (lf 140202833862815) (lf 140202833862815)) (node (lf 2007261) (lf 7969687075554907602964) (lf 2007261) (lf 2007261))))) (node (node (node (node (lf 1597573) (lf 17249067233) (lf 720658407912374294) (lf 1597573)) (node (lf 29140078338083) (lf 1008905281637974068) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687883331) (lf 9150404808059149271080) (lf 56630687883331) (lf 56630687883331)) (node (lf 12986944727638820388896) (lf 136354877866086) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 918828892453707908) (lf 3391789) (lf 909823886718533668) (lf 918828892453707908)) (node (lf 90068884478223274941366282) (lf 1117018059967332363) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 8265096202707324796972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9076870067985174806694) (lf 8855464093750886432854) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525670533) (lf 3359063) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124826914795094032) (lf 16107044888) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51132995510293) (lf 8634040095779488186420) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192058031) (lf 1103489670777962516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85837127663781805736280084) (lf 3539325) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12617998506) (lf 9371756723147742019612) (lf 12617998506) (lf 12617998506)) (node (lf 14832787659) (lf 139650460008506) (lf 14832787659) (lf 14832787659)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 82470351912982) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 1080966172666970123) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13356277897) (lf 8265096200508301541416) (lf 13356277897) (lf 13356277897)) (node (lf 15504023779) (lf 8855401037858544992332) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302663) (lf 3178809) (lf 7969786164642314584102) (lf 1302663)) (node (lf 1417261) (lf 1144000075715018776) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 9371981911925203976236) (lf 13893198023) (lf 13893198023)) (node (lf 13355992209000575549514) (lf 9371999954911015813216) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 84023517546408279781031942) (lf 3391845) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 1144030862041055256) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721043) (lf 9372026952319524274228) (lf 52232775721043) (lf 52232775721043)) (node (lf 1974385) (lf 134700912328736) (lf 1974385) (lf 1974385))) (node (node (lf 8117414157133615939724) (lf 94560952975371) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 112160655638556) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 9150593969139103825978) (lf 6241820701) (lf 6241820701)) (node (lf 17114783959) (lf 6272613637970259607564) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1630343) (lf 3211543) (lf 87967909838880) (lf 1630343)) (node (lf 1384489) (lf 16107233392) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 7527082324569524437036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13134604255219359170596) (lf 8265105231896812109908) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 5436219409) (lf 3547567) (lf 1071950177185021994) (lf 5436219409)) (node (lf 103915460059277) (lf 1116987273641295896) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948559) (lf 8264979113515059462196) (lf 16174948559) (lf 16174948559)) (node (lf 1071985919098699946) (lf 9150666053121420951658) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 48929945346057) (lf 3506539) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309015) (lf 1117019159478976536) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068439) (lf 8265060179407863906358) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445818464107209818288) (lf 5903624711100845686792) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14966595743) (lf 954848891969896476) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 8265096193911231774748) (lf 15235326147) (lf 15235326147)) (node (lf 69825364418591) (lf 126457528238156) (lf 69825364418591) (lf 69825364418591)) (node (lf 1007723) (lf 7969786150348663422988) (lf 1007723) (lf 1007723)))) (node (node (node (lf 42334217805837) (lf 3293473) (lf 1071944679626883104) (lf 42334217805837)) (node (lf 57727112224777) (lf 1026937272333533268) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 117659287601196) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808136231) (lf 8634112170965712289876) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 3391821) (lf 118754235842622) (lf 10403094675)) (node (lf 7449468971) (lf 1026920777309929496) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 139650057355316) (lf 5839151171) (lf 5839151171)) (node (lf 69826572574799) (lf 1103469879031496716) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671595675) (lf 3506547) (lf 10671595675) (lf 10671595675)) (node (lf 8120606761) (lf 8412490002516081475612) (lf 8120606761) (lf 8120606761)) (node (lf 53332287332377) (lf 8486529194683838267446) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023669) (lf 8191102041038283653128) (lf 2023669) (lf 2023669))) (node (node (lf 88521290514576) (lf 918828887084204043) (lf 88521290514576) (lf 88521290514576)) (node (lf 14295802051) (lf 8634103132980131954716) (lf 14295802051) (lf 14295802051)) (node (lf 17114587343) (lf 131955757547606) (lf 17114587343) (lf 17114587343)) (node (lf 1810621) (lf 8781370836397368541204) (lf 1810621) (lf 1810621)))))))
set_option maxRecDepth 524288 in
private def p41149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18d242ac0eb0195214602880b500a2214442a898f130220fc430806324f604da93fc74509a149f62768762a4f7097c1ab8254a4f3239c41f483380a201e441991e2a4ef039c04b5275a42a07e2939c3d5248d46de8db80b4a4e30bec8d2526f8b8244da936c8e911eb264447a526b860e032a934c35d0481499e02880b510a2263c41f8067000a48f2932c32b0195498e02480988bcf20142f351cb816a472c09c526180ba0c2406551fb89ce1d8a035c06b23f607e292dc1d100ea496a92fc0ef0c6949761b1888ea4b703ec1b191f6a4b3139406551e3894601448f1525780a2109292ac0b510a2263c48484d0a4a713ac0655251861e0af2927c4410acd0196028800700c9216e42d80b4a49b20141e6524b8092025a924c05102ae04e2923c6bd08c14916309856a905f0144417521782ae485a921c85101694906028806aa47f02d4428898f107e019a91ed1a7047548ee0ae888e92f3265c4bc877ca4730e5c1e35237908622b28cfd19f00d548d60ab80d504d60bd4447523380a20192918c051006e01928ecc61309a546ce05c80c5100a1c3c39f8336911f01448e48931111e08e4008800523654726028884710ca47628dbd1c9047d235e40283ca90a7259c46b482d816a46dc0fc4017802e02d4429882ca45f0c2c39e522d80b607942a9814891cb260447248f191ba23c2425c84b016915ae05a84d30ad62142915c30b0eb148a6072832ea44f47ec0fa522380a2033c911522581720cba911c08100ca210c427522181f604da14ec3970539487e03b829ca43b0c24197521b85de0bb418382bca4332694464c9971191485e02880d5039207d409b9215a39e21ea909c6171c112bbe08a8dee9577085418682bc9137226c5778d1702222e6244dc89b021e044c5f2489b9672045455d48319136005c4988830a4231fac4c289971329483e05c80bf23a920ee41d891aa41b473c44b49879312261a42cc8590169482e492893b135524564cb8914a41309241b4480b8f56176c405439b867e0f0c1cd51c381c6470a038c0e900e1481e25e80ca906b038441a5205817225ca901c7630e71480605a88531129224e4c78892a3ff084433f8240a3fb260444551fb90f6210e4c08842a3f3055c0fa51f780a602d48e5813e918f268c463462981e218a410351f5912a475c18e484d932221328f9d1a1063947c6454831ea26f1df43f5913712ed47be40589a18fd644dc4d051eda24224f28d6c77d235a24f28f2c991112947268e4888aa38b01548f2484b90a2263c42548878092026a41ac041012d20ce47880b5106a216a415c887111e20ac419883f11de4712475c855016920be05a885110aa20ac417883f11d647168e28066a3d702d4212885523d3260447551e7911e24c447751e5842208ea8f1c3d5084947861ea85490855477e0298031019e47760ae91bea3b7014c06b828102ba02d44288855105620bc41f886123b3018c0018136a3af264445551d5808601c28e9c4b7019547468e580b4a38f471c05a51cf930221828e6c0db2345472e43091c9930221528e3c85722c204da458c833116147160038424a38706c44b9485d931e21728e0c053006a03540ab91bf80c6467e05a919f107d21b64b3886ca35f46bc44351bd839e04da8ddc98f110d46e602c807090d7264443548e7931e239a429c99110a546de8cf8878a36b03f40a3486390c6259c44651b3826e018c8d8c85d235f263c41f51ad934625da01ec34d007a08b28d5c833111d46a64d28959932e25628d3c88f016a20cc42c51a5842208e28d1c319234302d4454919f931e21424b9c047012d20e641c8972a2471e84404883da2461f3a41bc9a1134e20f441b896d12961d2c1348682a33b15cc63f519b899612528ccc81d0e36204a3ebc79b080e1744299458b8f36162c3eb5197842e1e2a41dc83b131946562dd81ef0c35464e1f6849ea3231e848ab48b5932e22d21a9c79d06a5463e3cb88210fa5463630d879309f224dc48b8522a3171eb44055189922a265c49a51578fba202a45bc7eb22ae22da8c3c4cb0eb125ee4bd877c90e321c448bc989122d46163cb87b70fa9460e077832ea3031e5c3e9491f9346247a8bfd17b0f1545f64c488b6a2f7009c0148650a2f3086418782b6a2ef1ecc2bc81350a9945d618682b690530fd400b88e1131e20a28b9c6e50b8e11ac24a51718fba201c3a489a1134625b28b7c61922db261c4c489368ccf1e6433387fb0a6545ae40d87d4a2d315742ab81088fb7208c3ed5167910e263c4545165876e0e8a469c98f11a5080605e80c70401458e476916192ce218a8afc3b506a14576061802ca2b71e4433291598fd625048abc989133145563ac87630616132406551538b9a126a8a8c7850f12159a8a7c7b70fb1453607e81268413173424f4203841202e4101514b99160edc6ce51498b2e1f6a8a3c7970fb545163cb87b50fad450e0778334a283239c2b5c98f121115962b587870ac944fe3ce866ea27b10ec2b2513b8baa0efc40051398baa200289bc9a3132544d618782b8a267085415a5131930a24fe4cb893ea25f1fac4518975133544b63c186f32257173440051298d224472893c101020e06f2892c4dd09de032a891c9832243268c4d0511f8a0e1424016511d842a0c3412e511b8b72120a88ccc2b0aee30b23e7c78f0f9d) (q (ReplayFast.packedGroup 6 0x23641e35335806e1094999d27924654cc60208098a65f0c2c3a984bd0e6d4cb608181baa65717e4994c50b0b554c9e0f0810303154c96379849ca647191c39c470b8e8219d4385463386be04da316c6330fe218b2990c1cb244d4c7e0ea8363026d4c7628585c30bd216aa98dc0ff03b6069c0c553198f9a1ae298bc18b020e16aa8fac2c1041e47d2986c81f2619495e17d8211072e0d8c92b53158cb63faa989c543027d4ace32792b2a6231a1c346878aa61f174c400530d8b1a17c4315530b81de07fa984c3e507c61e2a983c8f108454c161de8350a40301dc17e839724014c0e2e68494a35f46bc11d522186c648844318238a60348d411d52ff806a01a292bd25705414bf63908810a5f7131421c48b7916e0d3a97cc7bf103e17c440a52f783ca051a97ac6e50db94bce00d91b8a5e3190433652ef86160cba94ac35d24e11d5e02d92948eab1d5c3aa8800a5db1bac40052eb8ba22002974c351025d4b9e2c485030fad4b961e88422a5c71c5c06552e181fa053a96fc83912f94b7611d92db802a109296cc357047d4b5e37086dca5ab230c44652d39276216c41f88f100ce001c21143f98476222444888e311e225541fc84270ae61ada968c549027d4b3e1ec8438a59b14f43388438a4af495c44b52cb8cf64b261e88424a58f12e421c42e98dce0b9a172c2e90ffa0b92962c4e30ec547d617991f5053d06d60da8096a587456433152c187be0f743c552bf80c646c48de51459036451295ec821228d22161168885112d4a7e074804323714a164cd92739272186292dc625040d495e8fe9270a493055c8de52478292490e3e38368a47b08fc91ad1e70849488e3e68388a3ff226442983c6a3df210c033485180ba21428d9c4b5236501ae028806a810b01cc04251e180aa48f28dbc055236d477e3ee91ee906712ac419482b80ae20aa8e0c1c92381476603991dea3ab015494f429d80ee0a728c5c4a723b1452617b831ea24701e4923511b80f249ca2f3c4b50bcd268e180925a933f015c8ff499d895a47824cbc0732445265602f928493230724924498f839248d24c4c4a524ad0e6e3f0839a93031f74891497b8fba462a4bbc7972291019e028806680c70144031406980a201a2363c7df0d8d1b0e3ef86c28d8b1f7c36246c18fbe1b0235fc7df0d7d19863c886608cc71e44331423980aa08e2043c073010d0a7e03b829e82f301d40bc417d80ea05f2213c057084d109602b8424810301cc040445f80f2117a211c057084510ae02b842a8853015c214417b80ea05ea11ec0550479090602a82408477015411d423f80aa08fa09fc053027d04e602981388277014c09d413d80a604f209bc053026d117603c845c810701cc0414975899a446a1a7c795069d14963c985248a531e4c29445278f26149a291c7930a450a8603b82a088c301e423048078fba201a1ccc7e107310e763f0839c8a431e4c29048098fba2022332c7910cc919763c8865c8cbf1e4432f47d38f2e1f4a4b5c05b23a925a64c4897a929726244a549239312248a4a0c9891281258e4cb899491ff265c47f489f932e227a4a8c98112a123064c088c0910b2604442493b931e490a479c98f12c5237e4c788f291a3237c46848bd91be22f2453c8df114d21de46f8876927324ec49c49259276249248dc93b1235241649d890490eb24ec43a495d92ea25724a6c9751299240e4ba8902928725d44a14967934625da4abc9a312ad251e4d1894691bb23744b5495591ba2552493c8dd124d244646e8910926324c44b449539262254a462c931118924b64b3892c9187259c461487d92ce21f2471c99111c5220e4c888828fd7267c3f5499b933a1faa4cac9950fd5264e4c987ea9333266c3f5497f93321faa3bec97f0ef925f64be877c92ef25dc3be522781aa014491352bb872e074417e83c6a4e3015493851bd81f6014c8de52b981c201048dc480b8fba202a038c05900e1162e3dc858aa2d71e5c8b547db8f2e1f6a8a7c797229d19a63cc866886ab1e741aa512980ba44a212ac05d04a9097602e825c84b3017412c425780ba095a12dc05d04b514d63cd8534828f016c0a3414d80b605320a7c05b029d052e02d814a8293016c0a4466f8f3219ba335c7990cd519b63cc866c8a771e6c29d45378f3614da299c79b0a6514e63cd853886a31e741a847d58f2e1f523ecc7970fb1463e3db918ea2bf1e748af511d80ba447295bc81f1001489e9138062a56b07748dac05b236901ae30b806aa567193401648a392ea228a0ddc05b03ba051a0dcc1bb0ffe06e2958c3bb0de60b9a3e9c5910f721f4a957c2f7255b036c18c51d786ba469244ad1d71129485690a81f4a5571bcc24a522183a201541b192208873017c21c523984d648e2954d1cf11a94a9e30392a58a1616c2951c7152477207440b48d99262236291cc0d724754696180805503a248e444591a4a5430d84447529f860207441cb91a5079a222e445898111a923ee46e88faa53b138c24a4869931e21a294dc02908354a6607f802ca52f336c1c08b06a52b0774065529389924982948c4330ad14a3e0758289251b0c2419b5201a4020a82945c16f03f14a2613091a2a4d30154934528784c2215e06f91a2816b215c05a528581e64a0e25c80caa50303cc425c4bb019502164258084a4f7131c065486189da) (ReplayFast.packedGroup 6 0x3d82a78c7b522d553be31f869aa9db247c49954eb82264fa2117c20d11d223bc44191ab12a608bc11e83750d6d53a614494e7a372007412a4065908a23b40328422a9cb1b4c36a8694a67b072c99e54e384d20c7aa70c6890f15537e17a91e0a543057495054dd905608eaa6dc7890435536615e82b729af0edc1d054d5841a534e181823aa3df47bc48643f5894611d422e83f511ca23da97ec81d25f9534639386470d29533e3e08812a99b0a0c18f524d83b20c1492641cf839e03ec09f54cb81c606a404b54c98a1a531e1f4878aa98b02dc1ed804b0059530e17d82408ebb1d743f78760829f04142ac814ea98306ac09754bf83aa04faa5ec5c708c64caa0d6c1ad025d52eea5b878aa9731634315940f224952de26186cf26cb0fa423845f18be2207c2c3862b0a064d942b154b5a6de5272a59c99912ba1afa59ac45b0d7d2adea598b35156e044c5f04b35821e045459a54b395d62e540888d1293af52cc4eb811313bd52ce088810f143552c602d80caa95f261449f865ca95b18ec31e8e4ca91701fc1d9948aa9571c6ca54c7bd1021529e3d187cea94b140ca51c7c70f154b1e22a92c708b152862ca87d6a93f18ec32e549d8b9e18c2a4dc6bf2352201aa4cc7a10f9d4f8e2db93e2a92f11ac24e54958c7e19b2a49c905128952463e38562a78b1bec31d93c50d7d523e37c863d0d7d0bae1df86f3012a0baaa46c401082200b2a45c1a510e2149a94dc01b25355226024809ea90f13dc89b548586261d2aa41c031010946be8d78066a9030d7c846547f9226247c2a6547d8f6218f489b51998f7a4662a3dc5b70f260cfc1e19430a8f3089433254778c721e4489b5475826a409c0b58f6aa8e7502430d5471a7764fa2a37c5972301163e2c793b8a8db4484404477d8efa51ae48d8520a8d31ba440054678baa126aa32c31305a9518e37b88089173250c45c52918f864a42a30c5cb0b0e4e82a2fcfe9059242baa2ec7eb10ee068a7edc2c905823f6aa2dc63b0cbd516627c85750a45515e28285b0a8ab266441c8748a8a70a6c1ce86c128a32574466544f9332250c32e544d853618f4a24544b92ba1b029a0c4ab268151269bc86c0a88f268440454318fc20eaca1854458fc250c282ad05520f206447f3483b9076148aa21c969134d51069c2897ea87f4eec290543d8f1e1f3c4c2893f12c61dc432f4197832e3f0aa1dc30d042a095aa1cd231286f46c409b54358eda1ddc2a554338fba1c044b189a5283550c614d8993118e0e62a17c7ed285b08643c5542b8c0e02e427a54298c46181aa13c0f309e9509633f8428a84711c4a10c5c727b1507e18081d911d50f8e2ac83e30871507630785e4a8371ea4404541981de077c065541780524ff488f8126a81f016ca0754158a164e229a4c5cf0b0e140c9a454138c76198aa08c74b1072262a999d3330845057e7d3815f1f1d503e02f8564a81b03c40718fa4a2c712948b18428a3eb1af48fa540b8d220972a04c9391335501e06c84a32395501635e870ca80703e407d8f90a397014c8e55401841e0b2490f53ff903e20429fec64927f71f143c553f985e60c6444a921ea7ef12cc33a8424a7eb1d1418f51d18392474409e53f3877a0d4a9f8c6c106730a5c1cf42e385c6039404d4331867202ec19850df85361bec86f53ef8baa02540e153ed8b9220028c6c7e90ae246329f5c6390cbd4fa627c85710a454f9e341894712794f8e27c93e2a7cb24e44d552dfa5be1d2a9f1c5711016148c48b89a6a7c31ac43e753df8b9614ca9eec7bb27b720843ea53d98a1616b2097c0ff031504a6097801b02514f5e37d8808a7ab14cc9e9c7890cd94f4628287d6a79f25749cb53cd8a0a14ca9e5c6e110014f2607384f4a78f1e1c8c053c58cba4f0e4a0895aa783208440053bf8dd21d8a9c7d38f090d4ef6073809aa777246c4cd53b98f7246029dbc5c50a0a14d29dac46b26394ece2e893b1880e14e29d7c915127e19743bb8520a73b0fb49ce53ad8a0a14e2361c99312ae1b0a9d5c7c70ad94ea63e3836aa74f03bc31581df22a921864128860a74b245c29053a39332257436253a18a0614d29cfc95711394e762709172a737164c2995399882619b29cbc6fb0d854e562e3846b0b554e4e2e49388a72321d44cd538f92ae23f29c6c9150bb624d430c538b87da14ca9c4c1830b59199e2068666a70f1ff43f98758a70b245c29153838812127a9c0c8e312154dfe1f6865ca6fb047c29c537b8c8a190c016537992ae264a9bbc5050b554dd603c80770d8549961919264a6e70edc40053718e46032a9b7c1fd03f6032a9b6c8a311994dae08a81a2a6d3229c16b53678b2618aa9b2c43b0a654d8e1ce88c710dd4d8615686d8a6bf264c19e88c70739484690887cea6bb0ab41cf535b867a0e729acc07900e64d3a9abc07900ee4d2a9aac12106a54d4e3e79351930e256a9a7c4cd09094d3625d84f301954d2e31d86c4a693048429a53478f7e20629a2c05511de47a48d588eb001a08ea9a1c7fd0ffe125282bc5c70b6140f6341894d12f90f361cb83cca03340640e7903ca033406480b81d720ad40660ea81d103b2406281ec1d303a240f29a0c3d5267f10948b1d27900cd212e0ef80f1109526760298549133a458c09f533d85ee0f1a99dc03701ae0a1403353398c8e1b5a99bc2f710b2))) (q (ReplayFast.packedGroup 6 0x1b9c5208aab120e229c4fcc07300ee2a8c4fe46c98d961b8c3738a4115561cfc45084730fde01cc03b8a49099a4d644838903114e284c3648811154627e29b4ca410ffa1fec0c185af07461b3452d4a4f875e27f24e6ca4f07e22732365ca4114b51b26365807900e601dc364872b21c24f247e84aa385ae294e1158a5294271e544cc87dd142529f63ca87e1075226624fdc3a9075e27ea509c07300ee284c53e8aa295570ec41d789e90dce275254fc3b1075e275253ec22b05ad27362cb8a9f070227324e8caab07022742524c8a10ff601e40398077152a1b9c3718a05151e0ebc11582d7114a241424383ed07e229f4282853326d22a5c1c089ca9483228403c80731482551c4fe86f12a9a257c4829359090e12142658a492aa1293e3fd87ef2a9e293a524c8a12a8e29044fe86f12a9a257c482935912ba26a42eb8a6b0df6201c52787ab0bd22922aa6c07900ee4d5c9cb8aa2aa8f228452095470de227f24fcc7b50f82283c1ba89f8aa8f228403c807300ee551c362895f120a4d64243848509965534aa8ca532aa2293aaa9c1832a2155461f887fb0fde553e3158593148955362f68a4eaa8f18ec52955458f2a4de29b4c597151e0fc42ca8a7c94831f7c3ca807900ee0ebc361807900e601dc89782d50e8a280e4cc89030909228645086ef14812286529807300ee228450189ff0dd61b945548a0d14ef4d5c11583af14e74da44b049ff940601cc03b8a7713fe1b8411583af14e629e616b939f26ad280e37686f314ed22864508a030de62902450c79500e601dc11583af05ae229caa2807700e608ac1d782d7113a255c9ab88a112821fbc32f86a10d5a295c8c28aab0dca29e2501c7950fde27fc3728a0b0fbe4d5c31d895b12ba250448b8a03141e1ab4aa34a03aa9228043e98a03137e552e0899458aa931414a50554793320d2432f55458ee21faaaa1c5890a6555062c9850527bd54fe1da839eaa7b1a9411293eaaa770c2412d41b581c606d2a9cc93b001e108aa9bc6410dc619a2a9ac157219554ce8d892328067058c0199320aa630ed41d0552f87a2109aa6ec4c3061e1b4c39b50cfa19e5372a96c20d04c608e2a61c211298554ae3df850b0bf6158aa94c5fb27b1549e1d48ae2aa4b207c40a55239b1e0eb45e04db5875a2f0a5f9cbf3075a36d26e1c6ad0d4e370a822c3f12825065e1d883b318cd063e0c78197208954862e58534aa3f1ebc3d287ab1db92cb65ab8b2d07e22ceaa8ec0f301de18b2a8dc7c50c7e1a52a8cc11527c5545e74183f11ca9545630b84d2a42b02cc058823910c604f2068c15901f606440689214aa2708341808238a6630384998514d80864532a88c5050b59543e0f1812eaa1b1e2c960950b8c9600b241ec7a1107a201aa84c3d308ea1172a83c6d3284545d610a9174aa0b0c041ae91b6aa0750b43c586d5057954060b580d500c553fe01f865b07ed48560e492150c6553f61dd83508c9b1b9432684690dad53ee19786ed066d4cfe07781ff040e0cbc19b85cf077e209499f47358e6a37a42b98e0c8e6b15c42bb8df28e671ccc0648734a7cf0ab417348ab8c724fac37e93e68ad70bdc06f87470ad500f613a803d11560c62a69c5750af215ec73954098cfe534a99ac20d26693f36a04861e9f7301cc03c8fcc831f06640c78fb8a9f3075c2a48138a9ef171c24d54f58ba64e82a79c7890a7153b61b1898ea8eb1bf434053ef80be016c3c487850ad94ee610891e0a38b0bec8e248ab910622aa99fc6ed10014cd613094dea647056c0e481f8a2ef060c1d0516b91da47a48b088eb001604e288bc63f0cd1443e3c487850ad140063ce9000a21b23d4444510b8c721972865c30124b91a7634e87850d3140a60e48f8ea043217409b501b8f42201a7c4c46b0dad3dae3798095093d030e0618025105529561ea845c938b08ac332482b8dd61b84238461d9f1216444e28a5502ba295405f80b7138a081c7c4856f0c3a132c02f8059219620ac0b1859508a6290c1f68a470f6613e4a3f85249057036402f805d00b640a4810901b04e6129433d882b219e3dac11d50cf802a001499f4f6b8602407a52ac0bf0186016c02c90cf14aa3daa867c9c5219604d452350cba2ee28b252aca5522d6181a864c6e90cd940c601b923307ee238c4204ff389f214827c4c61d0996017c02c84569eff0f4499a4f6584c209947c44f5f818602fc02f805b1efe181a52ac0c3017e1ee47af461d8c3a1f6430e8f650f6a1edc8a38821219229527b2c0c3017e017c02d8f651036181c3dc8f7f8a1615a27b2c0c3017e46049dc8f5f8f6a181a7aec1611ec92a460ac8f5c95173d940aa8f5e950305ac0b3815d1fe528ce1208863027d187651989c50b2a02fca7880c30b22181c7bf856f00be017402c917726461874865910b0ea60a4c4f882351459187605f80c30c0e016c02c861c9467271405f94f10186164430385950ade016c02c90c922ee4c8c30eca3315222a04545947509f207a430e4f7f80ba016c02c8f7f02ba40c2864c0c30182017c02e86710e76442c86690c90cea433a885d10b221a19dc887510b8cf619fc88b50cb80be0174889910b0cf6432a991c0c30182017c02e87b70faa1a6c34e8821264545de02e805b0f760db289cc3bf27dd187630e9005a9da45da800c3bd22713d868009005050a) (q (ReplayFast.packedGroup 6 0x26a019c08900661b8436486e3153a2864039807900ee1b9c50683af04560b5c45387951e961faa044c0330d9a1b8436486e3153a2864450807300f201dc3738a0d075e08ac16b88a5120a121c1f88a870d7601d404485a7208d022603c8073114201dc50683af05ae229448284850996227446389d1147e21d43a88a49140e01d4039807713d60684309909880671b2450c88a108e61e5417187df00660284130808900e601e445086f1153a3f1c9ab895f120a4c54243426180e600cc03c80a114323f1c37486ed13f9028650c86c905c61f7c45084730f2a1b2c050808883ef11c428280c387b614e2050ca190d921b2c01988a108e601cc03b86e9014202f434c847107b60f847e281f709e201bc22940a18dd2286436482610d9600cc45084730ff61fbc03980770142058c06184b704473f1403980771fa601d47d98fd7069a3e640d38fbf0c62184c502822b151d030e019807700e601d43fd8a19114211cc13086c90d9602840b18fb301861ba417187ef00f211c4503817f07b627ec0658fcf1f8a088c26584851fb223f432d88c713a228f2111c1f7064a1f7c3ca807900ee1d8437b86c282c701d40399175015a032426184bf056e0ae410c81830b5a3ec47dd8fb50f0e283a056c47100560f9c9c482ba8143286436486cb153e286436482e30fbe22843ca807900e6058c05084cb1405028650c80330d92098436586e9044601cc03b8fd7114211cc7e980ad003e11c40508f5b00863f141a68f98815b00cc0398077143201d47d98fc5069a3e6407f81248143028400080ad00cd088e039807704463f12056c0a1015a01cc03b88491222134c8c5860904023efa37ac01d003e0b8615b80c908e1058e50c86c90d9645d417188a108e60b84064830f08e20f840b142e1a2ea228423982b7005611c426184bf02c71f7c03c80770d3a295caa2816284cb1fbc40b41f78446296a0b1c63d0d8902a633f90ce80672864364826105c61f7c45084730f2a282c17080330113283437a83af140100ce01980e70ff61fbc071863101c2039405d82e305c22284239807900e601dc37480a90112058c87190e120ca184c5028a77151d06a69ab822b14e5058e1719175149e0992054c0a1000201e403b809f003a0adc87190951f064384832822323de462a019c2e305c2228423987fb013a00cc50686f5075e27e446689d1148228fa019c8a108e602743fd86e9006629044fd403388e6026c0238041013a06343ef879501420004054807500f201cc03b803321c6414c84a8f83201206a4111906502c6018c422887d03ee184c501403388e6026c0238041003a02748ba82b7060e00cc11189f28067063403a80792092427c7ba9003211e42ac0d4826b0066416a520c1830b5d0b86450807900e601dc37886ed05c22a7484a935712be2414243865b21c9282e50c86c9114211cc50580bd01ce038423883db07c2114a505c8a108e61b2c443809b003e010423884b7097e114a503c7fd13df060c1d14223844e088c50346cb8dda2982171c8a10ff601e4039807715521b2c37483af05c5274e4df9553013d274603a807726b526fe02393ac8ea31fec3f793668d3302ec05e82b7005611c2130c6c9143222843fd807900e601dc4df826115521b2c37482e3953208ac16b88a5120a121c1f683f1150a1414299859513a1098650c86c9137e0b8c130807700f242540398fd10f2a22844e984730ea2027c02386988ea301e403b807520a601cc7e881ab0d330d34804426185c628643648a0b0dd21e544df89d300f201cc8ba826101760adc00e8265065a03947f58fb91f8e099c52d42658dd201e4039826513fa3f1a132c6e9114211cc03a807901c2027c13281ab13dd098650c87950d9226fc4e9917505c6282c520826100ea01cc03c8fb703c645d47dc8751060e3fac7f682b70cee008c10c8a5724d6131434c426180e601e47e380751f6e078c7dc86e91fba098452d8feb051e01645298fed0eba19dc52b84430d39294e264830f019527f652989fc948345d437488a108e601d403c809d013600740208047056e0c1c4f78265a09a412413289f3851e296a4f7c18d00f201cc03b81a91482099414789f313de29e452dc9f3045627ba132c2651eea09ac84f426584c209947c34a41a11e431480390bd20c63dec13b803285c728643648795114226fc4e987df08e61ff4050800f000202b403a807900e601dc26084710056007c1f085a714263ecc823905101360b8c070904f1eda09dc033883f11ce109431e93a294270e8415d4a0f8cfe1a7c52b4a0b8f2a22844df89d30fbe11cc37a8a01933227e603c807300ee240c4ae84870d8a0fb431b866a93a71f7c37886ed153a4de49ab49bf875e1b2c45087fb00f201cc4e98a0d0dd2281c9ab895f120a121c1f683f11402141429989bf0b2a0e0450749d391421fec03c80730de21bb454e935712be241424383ed07e22a1c282853313a616541c08aae8d972aa43768a0a8d93286436586c8939b133430c46cb94821b2c450879514b61b9c37189f9114a228c4829359149217b453587dd13311b2e52786e714b51b2650c86c926d21b2c1d48a3a8d971b249b48a4100ea01dc52d8a3b0dce1b8c19e89f926da0e72364c8a10ff61fbc03c80730d961b8c36486091426121c24284cb139a18aa509c6cb0dc6) (ReplayFast.packedGroup 6 0x14c180808481f308142d485c708c6119c14b82bf076e062415488010efe205407c8fbb005a13944ecc40b093d21ce7948f230c263c4a16fcf0b1e1a184c77f40f98f321dfc3cb845b08e6006402d805d00be04b41b7856d01f2132c24582df1462017c02e8059009e1e5c43989d7022a27b41ba89d893af3ca478e8f1f1e323c8477381d900760c0425880cf010921ce02e805b1e0a3bdc77d8f03022a0d8c4ec42df943628845148d211446287431d86c50bb649cc4af40f980be017402d8059009e1e5c239849f07da0b7c07c815313ae21cc08a8a3195120dd4518487380ba016c02c88cd13b23bb477583631dd1054e7948f231e3a3c6477384a701a60764180948281f33c147728ef71e123c2c7868efb1e0607640a980d9096203e42a4830123950b7e3cc8797143628846908a23143a18ec36284f905bb4e944ad42058b5205cc2e3846308ce0a5c22d807b05ba124424782df012602341028f170fda2a4c7dd9327177619b431b87850c7e540c187830d10320dbc5c98ccf19be21cc6f44cdf8f2a3db2439c3b126d621cc437895d118e1b1c9ad8db90e023702667cdbb1cdd2e4e66f8b931a4e34946948ccf075a1c041cd94510d8d2eee69187951e361e546dd8bbb1edb3ec45d94d2399be348c5c98d3d1eda349a792c7911f053c5e0b9829708b60afc400878d0f322a4c7dd8f251e2e3c6e5d88f2b1b493c5e0b98a930f1a0a5c7bd8f17022a3cac5d94f179eea0314178830f061a04bc7968f191e2e3ca47918f1d1e3612d402a81d9250d3dd615e80cb004e08540e281db025a3c647898f171e523c8c78e8f1b00aa0c0406e84a7251136ee5fc8dbb07623dd2792ccdf1a462e4c69e8f251a4d3eee152818701952a4e5498a1f13c229ec5ddc7df1ed508161028bbb0cde3eea666cb9119ba345c68a8d1d199a0eb43d4870107860e6c90c88089f770a5c22d8fb30f2a2ec47dccdef1f6f1f7c7c18dea9f6b36ac7da4bb187520ec45d84dab8fbe1e544c98f2b12ae36bc9cb8daa955f2abc30786171e8d3ed63ca8fb11b513ece6898b9119ba345c69e8f6d8f223c9631d83ad27452eee0c482a9148600b2102c66f040911467fd900f0c264042102c79300f605cc14b845b08a23db40c480ff030a08147924ba197760dd45d04bb98fbe3cac4c98bb9177a255c9cb4fb187523caa7b6c79302e60a5c22d812d1eda062c0ed8f259ef63c947958bb7176a3e1e3ef8f838c764e8a795c7e126bd3c9608a8f6b1e563c943098f149edb05cc152818701963db452c4f7b87520ec45d74f75822a0cf49b181a29edb1f7c4ed8f6b8f260ec408a945c9eb738947aac3751aa93d2e37e85db10793386187873888a31e4c16e85a9052e116c228802703120af469e830f0eba338469d8cf89a832e6c9cb8b9e9a772e3467f8cdb19f60eb454c4ce1a68e20643de87c1150d1f4636287790c760e74670445185be0b742288d3b0fda35043ae8a17005a50b441387b90fa21edc21c844e9e8b33841d68b949a834d1c40c87bd0f82285c01682a9150d34f63f087df19c934862be85711a4134ee400875f102e1e5c14b845b142e00b41548a9f953e2a3e67e8cf5151e1ab467d4aaf9e8a184c7aa4a9f8f2615f45548a9e88a30b7c16e8450901b076c1024451861e2abc3f6880d0e721cf44108a17005a50b43e1859908a12e7667e8a8f0d62305a406c80d285e285c0164af18fbe1b0a557c8010efe20549014aab99ca0eb45cc4aa9973a0eb46744aa38fba1f7c69d4a9f9a8234f469c8a9d8fba2a669bc9396951f33f467c8cf519fe526431d93510d892a1e3c98cf9171a336c6788cf719921f7c1d6833f09f251f2542c57d0afe2bc2228c7ed061e1144016942d101a1cf4346844e88a3016402f845094f316fca454a7783a24802035c0d900d529ce261950694e305ac99048ab8d4222aa530c7a928e9019606c806494b70bdca714a4f84de4a82524c2f729990fd61e983f494830eaca294a3f81be4fd251ec055283d284e25d942a941f129ca0e4a0d81b2458a4cec1d713390f3617e83cc8e1712cc3854a0b86024882502c2f5247120ce06c883294071b9c9f34a018b6e53aa4ffc30929d127f60e9817c93f7171ca4b49f98f3652924f9c1d7262527ae259942493d3077ca14463383aa18ca4f2c82524f9275637592c4853b0bf414e49d181ba462a4dfc0db2291267e2579122932f12ac88d45e783b2179a4bbc2ff133d23360188996914b172c9cd48a18b92290244ec5c52aa5221e25195088ec317547b5475183ba05222f8c7bf0be11b3635093ea8d970c44a0546c98b6e4fa234cc5c92829163e411897685c70ea44e842619046163a111c81d295506a6368917883430c348994163813201244df403380661fa450c87fb0fde01d403980770dda1b8437586e904c217040d4816303423ecc1718471096e169c11142e383421bb437086eb143200cc3f486e904c217040d481630b7201cc03b83db1f9e3f1423e8fd31fb2196c2768a8e82c71ff43fd808902c6130423885a70056284a0d4c07300ee27a44ea81a913c9098637486eb0e7e27fc53841a18dda1b8437581a1017a12dc25f88870136010422941a188e2007c1ed83e101364ef4070845281431bb437086eb0112028405e8a070139028637686e10dd602242388a07003e027a044c6990dea)))) (q (q (ReplayFast.packedGroup 6 0xa5c22d83b710021e343cc804f1a2239ac5ef8a511cdd013e01c846308e60afc043848b14fe05cc00c804f00b2017402f8a1f13c22a4c05f811513ad021e1548189007208142e3846708e60afc24f8087081600b20a9c05323a1021e0b98019009e016402e8a1f13c22a4c05f811502a500e610285a902e60a5c22d80391462122c4f3932715761f44043839d1762138ca4a8aa929ba1b1c5578dab0ed12e4e33d883c8ed33a1c7448e8b1cfe399435385771e951b1e5d8817310363ed21cecb911a2e33741d686c71a32525468a863d291e2aac4b0876911a20e72363c81d0cda1e1431f836f1999021e3e889e7157628c424585a9052e116c36384e3292a53740438aaf104d2aa65548bba810f1e4c993881b1ef619b431b878517760dbc0438aab8fbe4e8a043cdfd179604546cc8e27010e3552363c7d113ce2aec9938a31091605cc14b845b1a7a138ca4a94dd19f22aac3638aaf90322aa63c2866c8d8f1b1c5cd8aa90afa2e4c1d68b9f172e35043d08aae972733ac7778ce2955f1a9c9a946c78f261b1c4cc895d272e523c69b46c79a7e339c69a87010c7a1b1c4b088d107360d9c66b4aab8f2633523e8c9e7146216a422d8173052e138c5578abb264e05cc14b87d115563dec3ef879302e60a5c7c38bb5022a3394795897f1332371448b895d0afa2e4c2914ce5852e206c6904aab95562fce1d483b1176d2aae3c98aaa97171f744b1898529312aae0b98b8a8fa31e4c2658d3d155633543e88aa90afa2e6c7a2863b0d5a1b144ad8959130e25bc3e794990e921e7c3d286f7177620645f94b9b97360eb467347d18fd62664468895d0fa1335640d8d3a955734f43c98ce515561fac468839d067e0d9c66a4efb9f763bc607982ee93cf279c518848b0cdd3bbe35393971dd74d44a5349e79462118c14b845b13ce277c53f4ee5a786197a6b8cbcf06fe2da2694ce2506fe30ca690cf870fbe386454c8e1495430ec45e549e79462118c14b845b09ca279c7dd4a9b8fbe3e1c4cc8aa1279e2a6a4f3c79313cd29fe2728fba9463171c22d849f14fe28c42048173052e2abea918aaf150d28c653f85c7093e10245184cdf930a1f3a5c9c7770d8928c62d48173052e116c7728f7b14622e4c66f88270f8234825dacf2b1769337e40d87b919bd2e4e7bd879307da0a5c4108eeb1f0e34a45c98d711ddb07bc58c4eeb9ef61e4c1f68d29172635c4774c1ef163928c63f9942f14620af2772c45b1dca3b9e66d83ad17193b9614b879319f236ee7c38cf49b731ab49e24d298f2615f42bf8b591f0e2d8a53fc5c7093e119c14b8189055229fc2e3849f081234a26b8c1150a5221c40cf4d298f260aa40c485c7093e119c14b845b081600b44f3c87301f1278e4f18f8713cd349e67783b117812a1e6898d1715071e447c34a7f88b61024205802d13bf286c54189df14fe1e54528c3b11f0d21ce50b83b113b503e65288f8714b100e607c88cd123a00e45438872955f1e547958d8e90e7122c23185a902e6171c233829708b6138c5dc8ce110e61dfc40083a71f6a33ba439cbb915764c9c0b9829708b6548c5578cef06de21ca557c66f155d2a1e07c88cd123a2a1c01c4d259c2e333e1ba8d5097273dec7958bae953f0c3c3ad4a878916118c2d481730b8e119c14b845b09c62a1c5dc8ccf0efe1e1440083a70cda2a7c5c987c71a431e4c7958d9d06ea350a667cbb9150e19bc9938bbb02e60a5c22d8ccf19bf3dec5c94ccf9a422a3a5ddd24f0ad92ee640b88150f7a5372543c79708a2200467083a70cde11440b9829708b62abc3dc87bb0f6e2a1c5c9c79317161f7c5dc8f2b133604546c8891b0d912e2e7958d98955f1e5ca1682bd061a1e2c32891811513110434e491d803a006c15e80c50315233605d80b9057a009c0c54039840a171c24f8409007121ce6d5884f9d120dd46b844518f6a205205fc0ff0259021e1e193e2810b13e481e403988c608142e3849f01f205cc14b845b08e600e41d382db010e02fc04289d51f6906662bb8b30817f118c0b98467074e203404385a9052e116c04289d5017e1e545dc80d39e562eda05fcce10ff20e9c1f6932702e60a5c08a80d3033202fc01380ff057a0c3422840bf822a0e9c1f6932702e60a5c0c5812d017e00b410a845188a215bc294891d10ee067c0f785990f8e2c841ba8af488a31e54228857d0afe15c442785651e5636ca427c43f051e2b4c5ac82271ec10666993942d057a0314186812f0f1619440cc843d0d3906662b384510afa15c470040d3852e116c0b983ed022a451c2b78529123224744ae8877033e07bc58f8b23272e2c72043c29708b634f40438d131e4a345a043cd3d052e116c3c989991326257446387d119f1021640b88150f7a2754a6e4039a64e05cc14b845b057e20043cb877f102a034c0438bb11f6a1d8c18382bd0046009c10a80cb025a0dbc0e281db05be21cc01c8085033204365f48375174d021e99382bf05de0c1c15e8023004e0854065812d03b60b7c43980390226045408688cd010e213c8e78a89155e10f42258eef1de253e47744a899e9a3d3c98f8f3881a720043bf8815057e034c518c30705dd034e3bf9327057a008c0138215019604b41b781c503b621cc16f8039010a06645cf8b8b17120f0c7a786131ea102167a18f471e7e3cbc79d80d3094e) (q (ReplayFast.packedGroup 6 0x14142d68019123a289e78d80ff2761006623184670a0a060c0c48ef100323c6a07cca2701f13c6e2e884071e35289e3c78795144d3c6e09285389de3062415483b70ba23eec016808d082a3bc424f4f198752363a78bc3a91b353c4e014801f02553c2e1bf8c389e130ea46cf4f0387022c4a77fc3751a953bee1c08b229ddf0e0458f4ee789f225a2743c38116393a0620487609cff14340164e65849a1a726e1cf7b1dcd37063e185629b7b1ee42b14dbb8f8220626dcc2630d0536de2938dab923625126b8c3e907b619b254fc307153d086610c86689a831f141b44d3f89861d62675cceb19f934f608a8bca9a771a9ca534d358f121e142b14d2388125252690c6fd0d4e2602675c3b1179d33965558ce512fd339e2b785730ac6347a672c777270933763ca8f87178d335e31f8ba099ab4e440d24ccd9236149a5f9c6390d42513a5ddd3bb0a4d2ee64b78748976b18f45554bb38f521bf44034abf957e3a1a5d8c0f3066d2e863db869497370ec45e64abf8dfa39fa557c3b117a12ab61808a4e95531bec3808eb4954f1bec3808e80954b04540898abe953b1bec3808d3495371e547c383b11ae12a66287878a95271ed497e4a1fa5fa207450f4a8f8a1e050c9d54a7f822a044c5584a5f89c6127a52ccd271f71294606f925494631e5c9e04a299a4e2a1a512c8250c61287e3bf880080731da401c49e3886654aa467cdc31b3523362be85288ed3171c04a82db0ed20efc0e085ad0a260bbc18382bd003a04aa3b4c2db08c606040bf8095077e0bbc011830724d60af4077801d025644e2060c3a926b5008e01180c105790d6e062820685b7060ca6b403980720b6c1ad47358df23a121adc5c70b5a1e24a6b829708b6548c39a8def0ed20d6a39ac29708b61da47d942db8072535c2e385ad0f121e0c9ec845b0e6a233c46682db0ed20a5c7bd89e285b719a47bd8793052e116c16d88251f0e3dec50dc7df0f2637e45e38e05022a51c216dc5c710020b6c4ea48cd9dce0a5c22d86691199233ea6b85c70b5a1e1c14b845b119e3dec3c98af10dee2062467d4d71dce116c2e385ad0f120a5c3b488cd8f2636ea39ac03929ae171c2d687890f0e13dc9ec8cf90e6a287c5f98abb119a1e4c50d88231bfa389c33488ce9447246c4c69498919b20944664a1f99f2171c3c18801074e1e4c6cc8dfd0fc2266c48d954b1639286e55d88cc93c30af4060802c919b36647048bcb1bfa389c46685710bb604543d583c30a463554489836f123e277e098854c8e6b33e43c487872a4a205440e881b0ed23dec3c98d991c4637f47098e250e6a1f843d289630d5a337a4ebc6fb1301233e7118e131c4a15cc3568b8a919b2f2c6fe95191c4d16a61d88bcf073b0dd45d1435b8f2a3eda102c79501a70454a20404f92ba26a44044039852e116c0b98039009e209440f8823017e4c9c06987951ef608141ad8a9d1e56367a1add327157638a41ba83671aad081655d8e2506ea0d9c6aa40d39546116c14b8a1a817f013c411881f104a1fcc2e3846308ce116c05f80d3076221cc5e88bcb179a2f3c7dd84e9011a278424f8bc707da36e2069c0bf05520624231804f103e20942e3846708b6034c3ca829714d2296454e8a5e817f013c411881f104a1fcc2318467052e116c05f88731f7602344f082ef2a3a15bc54740bf855206242e3846308ce0a5c22d80bf01a73eec01684e9011a276205fca23144e28a4512878f1539013e0278205123a02fc2e3845b052e05cc9938abb08c60e74466835b19c2034c40083a70b52233c4ef878508b6275c4f149df8f2a0a5c4ef49e38f2a3482467c5c708b60a5c0b993271576118c1ce88cd06b633840698801074e2f2c6f781730b8e04546cc935b119e21d40cf81e909c218c24ebc66d0916275a4efc45b0f1618dc55540d38efe0dbc3cb80d307520ec45d040d38f321e540698f87176a277c4f181151b55277e3ca8f2b1b8d034e3ca80d313be278c08a8f2b1b51278e7948f1d100a3cb24efc7951e563742102c04f0b8e118c14b845b076e20043bf8815143e33844ef83b70b8e08124efc799003221cc4ef80bf13c5287e2e383b709ce18c450f8a21811a0caa50fc18703fd278e02e87810efe017c34f87990f2a2a6c4f18aa7155a2a9408a86fd1e59013e2e38463052e116c02788cd1a7a0d6c1ce8a1b943633e250ec78f0f26346a50dccef0f2634ea50ac6fd2835275e318878d83b607fa1cec8cd09ce18c40ed818b004e008415e926b061e1d7a1adc5c708c6205c5dc830f09ce0af4318802306b3076c065404f8b52171c231829708b60edc400877f102a013c102cfbb09d2023431880ef05dd013e55187990efe1e5c3c6805b00ba017c5108a23144e286c514836f0ada18ec3d08a15143a1b1427c895b12d20d6c1ac8f34807305cc22d82050072013c3e89327157633cc1ce8e0d06ea0d9c6a7439d873a206c41089d68fa31fcc23184670fa229344f0c2a90312171c77d802d082e127a195c32b05dd1f4614b845b19e63824363c6c7010f0ec45e2404f807205cc2e3845b009e021c3cc8801074e0b6c67987d1258a275e3ca82971c123cac3ef8dc1153236f23e8c8150f0a1da6204866c810f116c04346c79c0a1e547c34087852e05cc6918087073b0ea41d88bb2810f38243ca8f871e5636da027c0390b8e) (ReplayFast.packedGroup 6 0x20845f746c78fd601fc43b81a4833b00e41708219052e116c0ce879313ba0ec43638c871c4e378470989b984561f7403f912f05ad1b1e08a83b1031a1e4c22d87df1f0e1b1c6418ddd0b8601fc4dc8e9510e1277662e8cf919ea0ecc7c348718ade1e4c22d85ad27b20f9c4388471104a3caa4edc79313b506760c686090afa06741d889dd1a790b86013802905c1276e6328d2d1a120fc403f899b120a121a10cc6f51ae211c410c915c807300e405f4769944237a201cc03905b6276c3b48a218b762f023b4c9db0ed200e42da83b71442118c53d8825225a16b45218fba94f7118c53d8fbb29ad276e01c85bf0b6e1da42da83b71442118c16d8bc5104a44b42d689db1f752f565ea8e2f17a616e45ef4e2f8b7617047174bd58b7a16dc2df8bd48ed31da401c8f479e763d0a7a2cbe90b8238e27a1cdd70b822f0279fce350b822f9279dc5bd0b7e2efa77fcdf31dfe33ba79cc22705ce0ca461b4f35844e0b9c1948c389e5f16841d14f2d8d46529a795c4b70c553ca6126869a9e4b52446784d299a5233e2787c3ed0cdd3c361bf838115893c163808cf69d2b05cc7b54dc181ce026269ec381163100e601c80be9a0f1974898949899cf246c2944ce58f4a380a66ec3751ab52a568229493090d29ae6828d0705bb1c0403940d387d2194201cc0d300721da453582dd1bde445c535829715292fbe25b8d3e952b349c22d8a950f2a116c5da8dec952b28745da8d1494d7208452cc66907d252dc23884b70eb10b7616e8e2500720b7467c8a59065234a252cc769076e0dfc50d8c32948b0ca450dc29526620bba439cbcf07022ac216ec45b00720a5c069879914361da443982dd26e521ce15487f1137621ca514c8250b864dca50dc793155618dc334487390e6279ea46866e9377144c0c485ac854b15bc2b982a517dd16a625b8470854b142c6e040d3852e00e43b483b708b6034c40e8223136a279c15285a904460a944dd8a831436389245dc8bb117a246c3f587730a4d286e5418f549377088c15289bb1c250a965148cfd054a278467a8cf726961a8c4ad8941293e0fc467642a58f260a945418cf893cf20743cb87b5146220442cf94ba936b1f0440a42a59a5a2ed469540d3852e00e43b4845b054a1e5452c82a5052e00e43b483b708b6034c4f083b1178e2efc9a583f112b6257c4a08905208a121c113807b05de0ca45b440d381a6142c1528795052e00e44d7876908b626d454189dd0ade158c3bf87b929ae05cc2d09373104a389c3ee89e707e21fac4cd8877120a120c50d8c090afa2fe250dc1152426067a4f3ce590afa39124eeca831bc20fc469e87950a52246c4cd87dd1c4d26d6069850b054a0a5c01c89af0ed2116c4da856f0ac61dfc3dc87c329ae16849b9882513763b342be8eac93771e545da8e1093731f7c67249b59c261e543ef8aab13361ddc48d8523022a3372069c2a50f2a0a5c01c876908b629641528795052e00e43b4845b01a61f944f083b1155e2f1c5e18bbf0f5618ec9a584f912b625a44a083472089034e15280390ed20edc22d80d31462170c4da856f257926d63ca8297136a2a0c4dc81151bfa389c70487dd28e126e65f78c0b17b613e43ee89b8936f0ca43b149b59436384a069c2a50f2a0a5c01c876908b6034c54189b5136e3b846048e591d4e1f7408a83f109f22eea4dbc56f10e220942e184ed0c5526d654187951bfa2f2c71384f9022a1f74a2040f9a77614a2069c2a5052e00e43b4845b136a20942e194d701a615bc317862b01e212dc07c8fba81a7384c3ef87951bf22f1c27c80d2936b384c3ca82970fbe337408a8df928e23812152c3b7054a28c416ec5a129ad0a9622d80390ed20a5c51482a5135e33f44da88250b864dcc3c1877f0f02535c0c394b9136e27846768cf519e20fc49a584f90ae60b724dbc793154626dc6968d1f1a12339c27c89b987e250fa4dbc7931f0e2bc469886f70e021a5469549b588b600e43b4829719fa28a40cec79319da33d46798b8d19f20fc49a5857d1f0e256c4af8917120a14a40ce848693671f0c34a49b18bb651ca4d7c3e1097e11c2438c57d0ae63a547c38e928fa3113c02284568ed30edc2e481830b5a0e8c3c1851307ce0aa49b98471104a02f4063915d011e081c0df449189861cf2247c6f700e50cae93282e685c71f7c31d82dfa2b2197a01cc039017f0edc1cf40738fbe18eca5940398ed200e405f8a19148a3dec4ee807500e64dac43788c705c628ea05fc2df017e535a16fc2a9076e00e403a807308ce171ca6b818905be1e6440087d10922024c336802d27de26c44db89b3135e26d408a83b1034621c436442dfa9ae171c23183b7007201cc14b845b05be123c3e893730efe3c34782881513723eec1958ce11e1e201453547d18fa2535a16fd4d70312171c231846705520edc01c829708b626e40168fbb01260bbc07782df10021f464f387d085bf01cc16f8a950d8e33ca4dcc9b9137621cc5414f238f7e1e2a790c381162d3c7ea4793511a753c7631b866c9e374f9430c40c3805a04940614eed9dda2f1a550d16d0f9d289e299853507b64a624f0caa119f110562e8841526f924764ad8941293d0a8e98d862e8047174451340198a0a17442d6801908c6119c48e818102fe008c2e884070ec214e4272811f01960a8c4f0491d8ba2))) (q (ReplayFast.packedGroup 6 0xb62510c9af1c6638e45d08a2126c9358e4d7845b1942329c651807310421edc37b87591ac61a5268dc7df18c234046898d1b076601fc3c880731042266c37b8905230e12124f7c9ef1b7b31f4601c7df0f1e0ec44cd89050fd6229c6eb807f090a132c6f5822b00e60b6437b8c0298db0dd46364cc78fbe0ec44cd89050fd6229c71d8ca91cfa01fc11580731987121416c86f71957132c601c3130eb927be3c787df18c2340468e8d13076601fc039899b0dee1c044828d15090e12141f684cb0eba1a742298309051203ac19741978112120c0cb89ef17950a961f882a518121e4c4cd897f1236250433187770c721484601856f231d0a963ee8793133625fc8ad891b12821a8c3318c030eee0a9429049ef807202242418197171a27bc88b87df0f26116c5bb83af133225745e88bef95e22f224f7c0390112120c0cb8b8d08b6120c4f78bd38fbe0ebc5df88bb178d27be2418b7691770fc43c9899b12fe3e1c4828941090e0b248224483877227ba0cbc0890072065c24188bb1ae211c471387dd190e2fbc6b38de102e62a7e03f8f6a917700e40cb8483135e116c5e9811507621e4c4d7845b18e22a7c03f87751d9e3b343ee88211336241448d8487090a0fb426587d3089e3a742b784f90a451dd63c9822b07e222ec243834f12061dd44cc4a9f9c9e396454f87970f7628842388c9787ce531a638c793192e32dc6618cc107e21f744cd891b0a52149c2b784f709f236f46554bd387621e4c4838de100fe389c3ee899b120a121c1f88e1293b71ffc9ec4907822a0ec43c98c97196e330c1f887dd13360dd448d8c710a52149c2b7857309ee524465544838f26116c5518c6507662f4c4ed4197811226bc01c8197090635c423884b709862dec88b83b10fbe1e4c22d89071c9a26644ae8e2f198e2bc465e4e4d8fbe397472a8bdf933225745784907896e130c88b83b10fbe1e4c483899912ba2f7c717c07f1ed605cc3ac8d678fe60e8a5efc45b1bca2bc46ef490787621f7c3c9845b191a26644ae8af106ea130c634951b1909120e0cb80890072120a438c1150762121c4808907122e21dc293936b09ee05cc2d6448397be120c6b387930fbe0ec44cd891b120a1fac43b811508b638bc438807f033a3dac24281a502e6132c0f485ad0c6213dc1f3852308e2185c5108eb090e31e4c3ef899912ba266c48d87eb117a26bc22d887115e239341158073069e1bdc3bd833b0eb2148c25b856f08e2451c1f48e551aca1f1434a4e4d9ca2461472648718fbe1fac45e8e5d1ca621c473cc7bb0fa938be3f98821074605cc7b5807f1bc5359e1d88c6f0f261f7c4cc895d08b6359c0ce8cbb19722bc48c28cb4833b1e4c0ce4d678fbe26644ae89af08b6324c64d8c9900e62bc437b8c9517421d646b1c3e90b5131be4108c8a97bf120c5ef4c6b8f2631aa5efc45b17be0ec408a87930fbe1fac45e899b12363294482887708b631bc6ee807f1ed612140d28173099607a42d693d90c6213dc2918cb38ae615f47494ca58f2608ac171834f0ef61f342914c6f8fe60e7a5efc3b1022a2f7c6528cb298d731bc0ce8c6a99670ec43c98c7b190606761f8819c994b1e4c3ef83b112fe25044cd891b022a20946528c7b19063204822865b119932963c98b8b0afa32025efc7df0f2632ec64d83f11336067448d8825119a32ca0cbc039032e1f7c3c98c5d07662f4e4cd890508b633b403f8f0f090d2bc631e87010d7d065e044819709071ffc797419d8fbe266c03989050dee461c2414197833a00e40cb845b15e233d20cbc3a71462065a578c7df0f26266c03989050dee2bc41f88487090601fc2658c6716f720843ac4af19a1a342c5358a87904246124dcc0f3065d2586a31875884331e4c10c8f86833b00e40ce488589da1d62240c79318be34341d98a6b00e61bdc34a419d88b606741c58cf519da0864170c3b318b908661f8863b0fbe1e4c4cd897f00e624144a082ff090e411432e807f00fa083ca0086b1110906763c989dc811300e422d829705c208640ce89b9150e02243618be50fd22dec5e98be104564d2c4ad89611282229ca09848105ad2a1e3f4818d0b8238bc79f8c8f1a0238c49a5822b12c2229c169831313c91e0e2d68783100126e60ce8f3b0d870ee48bb419d80720b8410c819d0d8602246f7829708b637ac54183af18f9022601c82e10dea02245ef8b908d87067401c82e104320a5c5438795076226e43ca9175052e26bc22d86c2950f116c01c829705c208640ce8a86937332947458e35137239e2361c7df07622a0c5da86c31cee1bdc34e4a8798c20ecc5434a9f992e396c6b1822b14f71f7419d88b690e3326c6b3822b06760d3a34fcc650766276a0cec79300720b8410c808922ea0a5c4d7845b14f606744388e250d3e33f2438c19d00721e4c17082190dea02248ba8297135e116c74a8a9f190e389c6f08bcb1c260ebc3ee85c90772060c0e083f1133621c40858ce6953f1e4c34fc69f074e0ebc63d8c83153e2dda34fcf8715562bc45e386370c7a1bdc2e481830d3e384274acb8d17bf17241dc81830256070254fc3f1269617240c181c112b616b4085891709ee149a34fc69f0f0e16b20cec03914f60b8410c829708b606746f18e2519fa385c645863b07e24d2c11593c30cc529ee4108a2108e200ac54f82b69443) (q (ReplayFast.packedGroup 6 0x225c11389512631257e3c1845b00721fec2de848107e20b2c438807d07620454376803307162844418c3f10b7a1f7c3c9807313323e1c4cd82ff1286246c418478380721bb43758c7a890300e437686e9190511463ef879300661bb43f7845b08a218ec24083f10f062e045c387a915e2256c4a0865d0d462e1473c87d316ea2df419d8ee68f070fc42de86ed0ff60e2c22d8115076221c403e878307e216f43ef879300e626647c3899b0e0e1c044a1891b141220c682285270442500427d84fd10611e0e3768c8c89031e4c37586ed192a326c5bc87010b7e0ec403944518fbe1e4c37586e90dda324c65d8b7f196a16f41d88bde85971f7c01c86c30dd21fbc22d8d2508a212043c18a210b7a0fc445d82d126960b2c1638a9485a30fc42de895b12be2504482904505a2121a510c6eb19d91e0e3c191851a5d1e0e1bd8aea89031e0c2de84810fbe33623c1c7930dd61ba46868b8f0b7e0ecc53544818fbe1e4c37586e91a0a34c46958b950b7a2882228cd250fbe00e437586c30dd2116c2288481199633445c485bd19a5120669287df00721b0c22d8783090216f466ccb8d19a70ecc45d44818f8a1bac4d786e90dda116c5c785bf090252dc04447838dd233d2228cd2500721bac36186e908b61e0c6658cd119a633645c485bd07e211445784d25807229ee3768c5c9487176c40347838072116c37586e90fde33b467a8cff19ee0fc431d8af112b6250432e86a31cf233f2228c07f271d065e2de88ba81131f1437589af0dda1a5434e83e904a6093423880bd096e0cbc3ae40398112358c04485c7032e20747298d250f061144693923b0e461bdc231803908b637ac6f78c7d1486494c53d4e53830e16b43c3881494f718ec11586bf278629ea692ccef08a302246b184509947322c637c37518d1114604485c7032e20743c1803908a22f2c2e3923b0dee20743c189b508b62e343ef879304462f1c31d86bf12b625045bb8bc917460ebc11587b1067601cca09851912d111460cb803918de116c228881d136a3d6c3da87d488a348ec37b881d136a11441d885bf0f2601cc6924c6f99f20b842df8793103a116c63787b510221bdc0398cf498df20744da8cfd13df33241bd8ae2832f065c4f786c3178127be0448d63032e02242e3803918de33bc1d88c7d1bd608ac4f78dee85bb328416e8ca298df00e404481971bea394c1d88c6f0b7637a2637cc7d1bde171c22d87950fba26644a187eb114e1e542718deb045601cca0986f707da31bc3ae4e5399de065e0448d63032d394691587629c9b48bc3b14e2f8f8a0db26b3c50b2921358e204866e93df2094273845b0c7627ba68dc0c503fd34263c9943e919b1e4c466899a98df127c189807b05b1065e0cb8c6f0d862f2a637cc6f032e02242e380391a1220943c18bc71a3e2094273845b0c762ddc11589ef94f624f44ab89ef0d7d34266378197011200e43618d091a36347e1d78b769a37171c3c9845b1a362ddc1158d1f1a7316dc5e24d1f8fbe26644a184e314f5346e3c9845b0fe62f142db8d0b86723e1a684c6c3178d31be0cb86c317191e0e1dc81830f0529ee31d941307da127c3ac876300f61bdc18986bf273e0b62247c0e50eb9065e0448039032e123c08a83b10b7e1e4c7438c6f1c26321c1158d5514f6389a637cc6f1cf23892637c8211c49297e1be8ad6919b246caa5448f807202240cb83b10b7e1e4c22d88cd091e1f7c1d885bf0f26116c684899912ba385c70c8af1230a3842247cf87052e297c1d887930b7e123a52fc7df07621e4c2df897f1282171c6b38c6f02e608ac7b5941300f60fb452f4d099042385a466c45b007202240cb88cd076216fc3c9848f0072022469e8196919b20943ef8115076216fc3c985c71a7a3e1c4bf829722fa245c6b38ca502e63dac03d8c8109c6464c4664197832e33e2663c4e70c5532ae273875898d70cb419280ca93bb1f0c2198562832f065c4ee8cf498bf3c1467f49dd8b7e116c17089dc943f45d41b449dd8f26123e03986f7033b138c3ac41978b7e1e4c22d87f306722772044c089103a29640cb819d103a26d46a5837529e237ca0cec089103a29646778197807202242478197143e2f2c22d848f103a2f1c5bb8bbf075e16f40ce4a1f971a123e2e483b90906287c0564197811200e40cb848f18bd319624394930cc5317e08a83b10b7e116c6f08c871c261dd603f877492030fc403f8870891f00e40448197103a26d422d848f12012dee26589ef8dee1d62480c3b10b7e1e4c40e8901033a01cc37b88110f6a378a480d4f11c2d123e3ef8115076216fc3c9881d0fd6266c45e891b06ea31ac6528cce832f088c40e845b032e08662df8d0918ca34b469983f100fe18e424389011282245c32e86a31a7245143e9856f1fe6347a0cbc38b08b6065c17085bf0f26207410c819d19e908666858d0518be1ed41d9848f1021065e2df8c5d076633b410c8cf48113065c04489ef09063d0a4f7c4831e75065e0448483032e2f040cb8def032e00e422d87df13de35c423884b70986445c5bd8df519561e541d8899912ba2bc46f64cab8fbe318468a8a1d14430ecc5ef49ef832e00e422d89af13de346c3ca8a21198d2e868c28e7694431e541d8845b0fbe26644ae8af11ac6266c48287eb114e37ac11580730dee288403f84851956) (ReplayFast.packedGroup 6 0x88a438c2470c96086a111c009113a006443884910f1e14142e287df120e25fc4a08bc716ee08aca0982232715241e00c887108b600243ef85050b8a16b40b9889d092226ec4838223090314cc9db804b0249088e3c7897f130e14142e285ad030e26ec2b78f2d12be207411189b50901257e3c7897f130e15bc796858902923bec3d093e106ea0e0457a8b1b158a25461268e2e920f1e3c6ee8c830673266c03f8875120a0ce2438c871001222745c648718032002444e85050b8a16b443880238dd6101c01184e30a72011c24f487185c21e3c0b987df08b6266c43a8905018733b44388c5c804b241c238802b004a007c0614907817a12dc0ff8a2490e301fc19cc48703460cae1f6810b0a710b462dd8bce82c73bc4195401982c61bb40048019017d058e37680090b8a1e6c9b9881d14520edc282889d0fbe116c438879502c6213c7168e17179e18ec1d88aab12fe01cc14b917d12821c0479c8e1f28260ce41f68d590a720cec168484f909e2f742dc8bfc909f17042dd8e4886730edc2e285050f36213a0b1c87100121e6c3768a29113a058c4808009113a333c19c839c912f225c2dc85bb17ad058e3cd86ed145222740b189019176376c2e08bc4917716e42dd8bbe82c7116c44e83b70dda17143cd9373103a26bc45d8795145214144808163010e01cc5418701052e213c7034163913a1714376845b076e1e6c9b9881d135e22ec4808505120e25443ba8bc927fa11c405e816305de0bb41948297153525462b7857729222f0a483c89d12020ce61db845b07620ce454149018f2a17143cd83b70a0a1f7c22d8bc70762264c4ab8af11c221f149fe878b08e218dc05e8aab02c60a5c17648bb8f2a1bb46f28aaf17a238642e0807315061bdc14b8f3505c61a8c3588e211cca30e244bce410b822fd2438ccfd13de002444e879b0dda28a42e29373103a33fc4d783b70a0a116c67a8cf310e21dd467b93fd08e202f40b182ef05da0ca414b8b9c90e315bc2bb8f24909f4ff423880bd02c60bb2418d16f29311e0e19482ee8eeb2bc43518eea8e0f2bc48d482a48deb51ac4a2469f8456089c60842e185c22e32248c3b11a3d12061ba8d528747201c5bd861885bb0fc468442d182160d3a165cf0b1c590a9638087a9100d09961f893ae843309346a0410d875e04320cbc345226d043611582e2815b044457940399ca21242019c5cd198d002622d80390fde1fd437686e90dd6002401989b5014202b410c8197021a2e4210cc84f1a2d065e6778df31bae17046de4033801237bc361800900662f02096c6f70eb902262a48fa88067022401983b10fbe1e5401c86eb00121ba43f7845b025a086411581970dd6375a10cc3b10f2a1bac37486ed0fde116c6548c8f194e17048c282dc825b0ec43ef87951cfa38c473d85c11326255c5788ba0811300cc004803907621f7c3ca86eb0dd21bb422d812d011208ac6eb81978b8201fc4cc80731146240c66140898dda1ba4375812d07621e5422d8ca9191e170403982dd0dee0224636412d88b638c465085c1180500ce01c86ed0dd61b0c0048c61154634045c88d1d0766170403f86e91a261e4468b86eb1a0226bc22d899900e6240c37b8701090e121468a83ed09961d7434e808908a603ac4ff400980721bac37486ed0ff61fd43f7845b0012088c4da80a1015a00cc0968bcb1eaa39647668481198104b610c8b98806700e437686eb001202b43f787f5014200cc09682a5075e1bac374845b04ca30040cb8bdc84cb0ebc375845b05962efc0cbc7df032d02b63fd8a07015a130c13242cb8fde26d43748cce854b1bb464587ef136a1bb4637412d8dd61ba4376845b18ba1f7c67a8ced0b7a22ec1688b8d26960a5c50340a18f6a2a4c4088471296e0f9c3c540338b7e06343ef80390fde00244da82230f261bac37480a100661bb43fe87fb08b60a9408a83b11326266c4bf8957123645f4165812d295a2aac35f82970dee0e8c40881730f6a3dac6ee82c9194a0d3c19d8d6485970ec42df89b50f26320c03986f710221ed465142a58b7e1f7c37586e914f60ecc67a88bb19d9002601c86eb135e1ba4376845b0d8600241658c0b17fe2e645c18bdb0fba08ac1d785bd05490b2e37586e90dda1fec3f782ca890316fc48042cb8b7e1e4c1658481022a0ec434f822b0dea396c3ee8999133625fc4a1891b22fa0d3c3bc877b0cbe148c2b787cd228e396237ac3b1022a16fc3ba469f876204542df890718e112062df8aa30d3d0b2e2df87931c9e3b3c6968cb700fe1f7408a83b11ed626644cd8173120621d448d93d9090a069474e84cb03d21b245128eac801300e437486eb0d861bd424085bd0596002422d8bd28deb1204165800900721bb437586c3014200cc3fe87fb02590b5e4a988ee825b01fc08a85bd075e1f7c3c989bb08b626644cd8f6b1146240c43a8173090a06942d683a3038e03741f3829722ea1bd42388bb505aa0b5c09684a1266a3e5a240c0390d8612043758bbe89030b2c00480390dd61ba43fe845b1bba16fc1d787931a1501f63bd834e80131b0c004807c88a3339c4a2407d80721bb45bb400989021e0c1f885bd00721b0c16584510ce21fec019873f0716116c08a83b110e201f44af83f10b7a18ec3ef879300e626647c3899b10621c1c4a1891b0012487c822865d0a52))))) (q (q (q (ReplayFast.packedGroup 6 0x33447614ee58df61abc40391ed28b50b362668fcc858718ec3a582c3059a3b9477d4ccb8f72332a5bccb7919fd013e0278efb8c761b02778c3af19053bae2db8dea9dd31f7c8ac949e9dcf1eec3ec4eb99cb2113a756c9990c76512a74ec37715c53a5626b92589cfb017c93d4e778ba6060ca2b410d8f22043272cd309087139563c882e29ca70fb48644e4f837a06fc023812a9c9313e4a3f47b38f661532723c0bd0c0d36f6a1380f301920cd26c3c383162135c61bc8af49adf401430c4d65818e13d26b1c2972a7d34c622d919a9a5f160458b415182a2186a1d1c935134a0e8a696c599258d34ae286878a9a4b245c6864d2388b60fb424a4d0d9a1a148a68fc96d0e91345e08e83529a1b042c1a943a38f56176c1d14d0b8bb62eca680c0490381339e4a986b699b310443354cd38b7a391a668c6f91d71332e2c887d8998f20843e94cc38812125265dc5b90b6e340265bc963134a201a65ac7dd0fbe3b82657c4c108e132a62dc8dd6994b262c4a686829947175c30c4ca18e42137c3ac4c9b8866115a64ac63f0cd5324e3e284330d3531c63b78d0898df17ec34c49ed93da33f2636c7a70f4635ba632d2b52279318625d84630929302e1bf8c28980713043034bffa222421c309911497df1e843d387a31b0d2f7e31e86f90d812f6e34d869504961ce25e9c6fb10792ed65da90f90c2e41ea5dac6110c1e41da5d0d07921ee184c87e4b9d80f2501a5ccc7c113fd2e565ca837306fa306a5cacaf506e22b125c8c7a70f4a35325c7c5770b062c52071c1bd0382038c1034b89920a35641b98b20970f353c1b98b16970b1fbc4094b83873e06a43c54b8187b611c25bfc6fb20352df628185d32a852dee281954296f30ebc6464b758c7a1c049f84aeb8f8a093431f869695471fbc3ea4a9b8b2a1f6254ac6fd0d4e1d22549ce0d06ea353a541c40d073929ee3778d2294d71bbc9cc49bb8bb615dc41e489d8f721f62242c4cd00fe121243ac83508a520362ed919485a307bca3940a185f2468a012c7a3067100661d78c86801300242e28019104a14142d681871376227401286eb09ce28940ff80ef0ec50066004879b0b8a20344108a0914d6028444e801908b633e43ca89e10b8a14142d6817305a221d45e54a6b901a552400448758b761e5471387dd133621d4535810f163929ae2dd8ee9033d203600c8cf90032203440e89b51eb528263769372901b0064004889d13c2282452c880d1c4a0edc2e2850513762274535856f276e14cc02583db08e24574154839e94d72f2c70487950b76384c7138b8b06ea1a8c3588d551c360864619495f849a0da2406c0191c4a116c00480190a0a171444e85ad02e628244f0879505a220342c18b1c901b116c00480190a0a171444e85ad02e628244f0879513762964168818714d60f6ca448471017a12dc4068bcb0b8a14142d68187137616ec7098de1190e389c03f87dd12be3fbc7f886131f8529ae4f085331c4e1f745e585bb12be384a168cebf1c8a2fe465787dd05a129662068a458dd219ba514c3af1909058e1d7822b02c500660048019144f20842ca914694430c243ad4a1f8ef20d3a011c22b004527fe50f839e93db0ebc64549d38f8a192c3c54907808e039404b490586ea0e0457a4663a2621f3a19cc78f24210cae2298835093d0b462e0833882c725fc011d17d12820d3c19586628033002428285c50b5a061c4dd889d0032008c0b189d319fa24145e786e90f364dcc40e82230f2a116c1d882d0920b1e54374845b14b2124440e911705a3241470f4163804633f400485050b8a16b42318467004600641688a6502c50b46168845b0dd2104c44e84910f2a0e7470f890513fe1e149cc49058fbe2f7c71642d18a0a171444e85ad08c6119c374879b05a228a40b18a4d0b7627b2168c5050b8a104c29c86e9113a2414061c2d11c19008e00480c30046002428285c50b5a061c4dd889d120d2846322866882c71ba40c383b702c5282601180088187002406180238a0a171444e80230b5927fe40e8814920b139c51291c304110e76374949481871e3c00c86e9001222743ef845b01862e341ce8a59092220744c98bd112ae445c5f7439d8012227428285c5137616b40c38025178a2e344d786e90f36116c9b98223103a2f245e887070bb62f0c2c494910739030e00485050b8a22742d680190dd205cc22d80c3120a35c452c8471103a12dc261911707621e3c3ef89991146264c4ab899b10ea3bec5788ddf190a01fc3ae81a306260d3416c490587621ba42e2879b08b60edc9b98223103a1f7c3c7899312ae1ba477d8af106fe291461840c3801214142e2889d137616b40c380250f1e006437481730f36116c50b8cf301860e9c1708801103a33fc1118cf70e0e176c67885890a6610641cf82a9144d088e374911681871ba43ef879b08b6266c4c98875120a255c0619373103a33fc578911719ed006600485050b8a16b40c389bb113a088c00c802313a7009442740198012227428285c50b5a008c004889d04462f3c00485050b8a22744dd85ad030e00944ff863b0032088c67e845b1bc63834645807f045631941f689d304062c840f78fbc93ff385c111c0090a0a17142d6818713762274111802313fd281e3e1878a93ff14142e28907804a2402111c0090a0a17142d6889d0046) (q (ReplayFast.packedGroup 6 0x25644b8948f0d822a54256860f042640f429f83d70bc224a449788d911ea0f1c22e838f08ee258a109c393042647fe8ff921e994b18f437d87a11f7a1f3c1348ca4a347037c25391a2a6272574989535f926a269430c8741100d43862fd90e09d5b1e44756535b8fc207bc1d68fcca6b3016c1d0810300594d5e0ed80f123a54d560ed818aa4ff037c93f523f80a248fa9a9c47529fd4cde25892e4a66b0c3406552d189560f54211506f83ae4b42835c6d319c14076837906b0a924072999c6e70c8219a2998c6410db14c9638a875a94d31714a884a6581ae019a526c0cf2681291e4229232945b191c976461d945a2934532861d0f6a1ee453485db148d28b602e805b142e0dd41b38a2c846f08dc34149cd8b722732990c4f90a952e4e33f8b92a63715340ac861a92cf1f8419e8966907720ec3e75315903a533a989cefb052e0b9a984c9151fe54bbe1db935ca5db1b9c9b0503187a240c2962c4cb08a54ad634890c8a01f0eec1a94aaf955e33fa455c7a9115528fe17c8a3e879b07441e64a0586c228127efc6e11fbd3a4e40e8e929faf02548074f838b923f5a68bc5d11f0512461de8d1685c3124417052a18de219ba501c3b7140527ee37289faa1a7170c86950038b92400a94ec6f114214a661da8352a12f1f7484b52898b8a4f323a8c0fd0ea117c62e585f0a50f00aca0b51b3860a46ca117c27d045d471e02991c6a2d7072c99b449980a645aa24bc4990ff6125a91ac35d2a25292617b8859116229224c8c67f246a5022032c15700ca45844c8801300064cca93ec79112c549ee30c93e522ad48e640f85c3247149ce3d2857b0f9d49661dd8800a4ab03c4903525389da1d7a927c72126e1491e23185aaa4770c2ca0c52398bda18c2726ce4d0eb13c764bf89170a4634241a283ed1e3a44da917c0bb017a1ce2915c143221d10de21b871d1365482e192871f0eb9105e37484170cdd3d6e19287190eb90386045849a8137038404d4a93952633ca5c4c5c9241527be7ad8b8913dd489633492218f0a0daa909c24504353f463d08fd0a4231a3c3c5520ba01216c499581e30195480e3e2869a86b702ec1ad5201809604aa8f9c6451ce934ae3e38d2a9fe3547c7f8432385da0bbc19182bca0c744cc83151d18bb64a128e1cd712353306c8cec37b158935c61c18d7085a70a6c16950d38bd24f6284bc7e10fbe37427efc7130db139d637486689c97438c3ae4e3b9c7639d42de8e4a9fab1fcc3ad4fc99f92434c7ef82c921413f267e482c1059e3f527e4cfc9058a425a8cdcc7d0b6e32028c9c4bb0c0d463e2eb93d8995316dc65450038302400a8c5c3070571461e28594a2865f03241975179860e0c2c36c5177860e0ad28b7c1e1029145b60629224a2c7438c977432f817a0cba8aec1e10206051a8acc3db0059236e46e88daa29304e4005893a853f1af414f513da2ae25ec8474a1d8f2a28727e8d51f1fa144ce7868ae30706305a601cc030b6144c69238366a25b17242898181225a44be65785b0a25b172480485ad08e206048ae511b82fe16b288acd9f0536389a1bfccf106fe30aa605cc0b19dd43f61b690f9820a1e2a87bc6690c8619141a98117005943961de9354a1c702ec05e873ca1c3142c80450c98622095a862c31104b942f66ce83c31ab142ae6aa87011aa5317e62f8cf89c7716dc2dc8e3a9fbb3fb47ee42cb859633fa54cc7c71531427e2e9911f005a046429a5099812a519a84acb231c5a0e0467f508f8f52361283dcbef0f9d41963e4878aa0c733f461b837d1641416e6ac8c3706ee2c82829cd8f0786352a828c1452755413e080878a9f731e847dc504d817a031c10350498baa4e0a823c1df0c0d40461be8b22a01f175499250098b9216aa803c5c9146140160f2836694ef084453b50038a2616b27f8c7a31d493fb67f685731fda160458a4fef898a115a64ed19d193a15ec56d4fed9bce15ec5894feb994e32b42ba8ade9fbb37cc70085751641158e2b492f70ac53396a4c8ce50f9d241648289ee9faf060c2d84fd38f0e14ca00cc01919f13f463d48ea29f9f18ec35f49618f4226944b04fc78866163422a4f559eaa33e27e2c7c50d2d3efe3ee87df1d153d2e2c68f4a9f7b1beca0894989f77163443046998bd21a625dcc93f17713d863d58f61100d3ee63d587ad1af13ede3dd8823904651ba749c723102513a635086f90585136627484d901952d365a6857b1d252d0e2bb8b429f6b34f467a4b438b062d0a730ccb30aee3982667cccf19e9058e3c881629f671d1c8f94fb18f861e2c7c3c6492a153e0e375840725393dee32582470d35274e4e9802c9eeb0e0c58b4f6d9682397c2bd8b329ed715ec5aa4f61a4161532163c6fb058d3cd61128f3490af0bdc42b4f5b971233f27a8c58927413d3e3e2824d0c9210b434d4cdd99ba33fa7a6c33b0f5a25a20cec6eb03393d2e219844e9e87138c79fc6eb093d3cee6a882e386f62c62163c6ad05871e44161896313260b8c4b789570e960b0477d42c3858625bc49f895928b60b1c77d491d923a3bea79cc0df0e8a0be48f94f358d623c92797c2970dee1b02796c32d09e21d72792c7cf2262516a5a0c5810ae62d02686c9151a193c3e491854c9e1720749764f059b5641124b6d46d12d93b0e05a892d0bc133461bb8c2c95371eec54d4aa99552) (ReplayFast.packedGroup 6 0x50521f2c6910622131caa9843907ca4b5c39e881d2aa61a4418884c7087200ac12e873d0f82180440a5559875e0ea463a55278baa1252806d527160d11eeaac900d08f63e92aacc47f08ea3e8aaaacfc9031e2ddaaa9c6910622131caa987ef0dc2505439e55538d220c442639555103a554aaabc397054147be06c91ef26e555563488311098e5054aa9c73d0dba085caa8c25d2a9f05149d4554d82ae04f2aa3c4c7256a1a440158438aa8b07242a2813caa2b1294a8a45f58bea4bf2485c47526e61af422fc90b11ea117a9b9c47526e55016181827324cd424e42280689ee70bfca024b9f830e54c2494c71312512e5e009842295732ae484982871ee52ae613d827d1f012a9655c8be302262e5a056caa5015a2e7aa91d5231589550e2db85bb16d9548e61681ef16d12a4660b869f185d2a2e37091790e321d6a540ca8115222a2aa90c04b01fa04aaa83c5bf0b8238ca38dc63f0e361ef4a838694aa3f140c503551b881252ea9f8c40927e10b362dc82cc8c3f133430f4f1d89f23c720c8c4f90ae6148a0c7c18f032154662c98860a7a710349e988a4aa2310345bd550f81be495aa85c3ed16f5542640e819caa0f20741ce86e908761d62039c79100e544ee379913aaa071b8439e41778b261f5a0bac17502ee005aa7fc7f30fa953ce7ca865b1f3d53ae30385c30b6153a68f48424a9c70bb419a542f8f7a191ca1754cd8a1616caa63c78526c952ee377866c94631bb451854b98ba2104ca798a6aa9671f7c2e08962a77b00a4288905717fb4ef42d546638cc6527a5f4cbe90b6e2ff2a56c5bb0b6e2f82a55c49f09360fb422d93c4a94b0ab41db8a0301330bb40728098a92f0eec1735493876616ec4b1548b8ff61d62a41c3f1293d51f630981cd03f151d62c685e90c553ca611886828f03131c3ab477f8f021dfc2198f28a8e30ca44ea51ada35a197293cd27900d1238647388e08927124c931546f84ba0a2aa27c639289d180e30192fc96af1a9c5ab546d9cda160c59b4b4f8afa16045a753a7828e009c12e47f78e461d6a3fac7f70fda1fd49d3546ba4761d629d3c4ed13ca4e9c430546389e21d8a8d0c0df2341515e3d687dd07860eb4a235379a6f254ec3ad4b2995ba01fc594503d8df240f4a475453864e0bba989c31326254c3e3cd83bf261d512e827802ca887415ca1fd50f0b550b4e1d582d2a87b4ebc66f516585524592a17c7250d2950ae023809ea8531bc488b54258de219a2a0fc5d1082614caa0eca99005948ee264923aa82f11ac45054158f7e181440a541183c60e82699cc851c360a6c6cb4ce38b26106a631cc6319c60a6c699540ba79209dc91b48578f361714400409b8ba6215a020c0410135501ea3085cb0b0e50060258532a7fb0f0c19f8398a7f31bec36053f58f261e545724fdf8c8e3f7a9f8c6ef0cdd4fbe07f81010b594fa62e98538a7cf1a8437e87a922e14c0e2739302a7c71c4c99c523d86ba48f2751cea316be15d4741523d860208fa860c67b060248f221ac7c31ef610d4016508b9c42365c1e18d52815312cc0544ffb8396037442d4ff78e661cdc26488149da33b44141827d04e2422a768ced104c609d48604ed1a14609a48494ec9849a0a32763c5d10a75314e31580f10c5d313e3c985bf12c531363568ee883233e9c7fb81911ff526467cf8f971f4212cc10683d113211aa662686a918a2316c3508c54989b3b1c6298c4f0d4e3132629c6a30d5a314a763c6ab0d621acc76346a9a7c63b443548ec8a7c71a943578ed8a79300d49e453e1850a49029e7c03524653da60ac816b02de3da29e6d42d056948de91b8318a79309dc03153c18b2654825c0c4b717014ef60f1818aa77707940a64a9182ca2a429d8c8b1137d2a460f48a811521468617c91a1147d495e10782c127f1430e7ce8f8f1f223e5c92b8f98a153072493a8136a11b0bcc18f502b86ba40aa5dacbb50cf642a432d90ea976b423432d90c297432ed45d041bb8376006c03853ab842a0c3412a53a581fa483c0a3528d81d64a32071c0e303ba06f28b7c10322dd4e8e0748206a74312fc1f08438a73f19dca6a889112aa1ad2117c67b045e10929cdd345084a4e66007801523c14e5e2ed9391962a07bc5e1538f9c1e2c8c0f78bd0a7170fa42d885ad0cd60f6c6575389896a12a430c53318dc64cc2388c4b50e21221e3a488871f9d1a163518684a70b11ac82b53838b8617b42d6537d81fa052a9bcc31104b53cae2f58f2b0b554dce25184d0a6e316eca39536d8b9613b44129366a6d710fc14753698c7e4d961a887fd0cd110d632484350d354d8e27c85731446148a9b0c791287a1db43b582dea5ab45742b643e98f1216b42d883e9195d455ea219156a43f04849db4feb993a3faa8ffc79d27f90e1e1ae923525aa0e1a81ec4750e913296455835d07ad24ae2e8849e9253191c34b4857a23e14ca41bc4a703b2215a366c7ff0a69182e11883688a7f11bc2d543d7942a47b43664315a23a0a32119c3ad12c5084e31e86fb0f421f7c3c78379106e32949eb8b7f03b2084c3a5896f12e225644a5948f0d821a0434182fd0a8208cc1eb829b078e0c5446a43d785fa07641eb8963071e47fa1ebc541095a182c2f0892b062b47a496842138f421bec31e883727ae2dfc0ec8ca506f21f7c3c78317062a09a434189491296))) (q (ReplayFast.packedGroup 6 0x561e9168fa6a96307940a453818cf63eaa946c27f242b00d49a04ffb842a0b947d284a500ae3eac1178f93042a0b940758fa506123e6403b805d251a53ec39f82ed0fe645547d489d11f3a244417e8ffaa2e312a47d64ea39f2a304c673c01d23712e5e7cc8f951f360b941608b969827085c10a8f9901d63e6c17282c1087e3eac33594f3172f09e460945a181d646e216bc27502c216842cd82d68b4323b48b0813d084707547ce42d785ae3e5c0b085a11eb2035c9e4883f10ba04ec09e80130162108a2d0c1610b42129406f8423001e054c7c9856b1f55168602e81611f4a168405884b3096204f47d68fa910ca0c4446c88b1118a212c7ce8f93079626fc1c492230f4245c22d0d2e508923e7a16bc16105ea0d84106952d242a2234448916111e22e5c09d408987a212942c2822f0cb63e6c06f874705ae19ec7cb83110b42108c04484c31f464dcc9c09352811303a402c875701963e3c0ef80888b43196c01f83d111d2238c9a98fa311e221244778953124e3d642c2822f09863e6c3a385a10d69249e06c80668b4319d47d6867b1f2e0c4402e88f1109247a4252805701be4cec2d08f5901d2032c0e288eb0b370bdc7ce42d785ae1092117c5850ad63e9c2258f9f07a203a42528f9529e600fc13e822f1f2e0a248dc8355003a43243388c95084a306456588ef0702339a2c2c56b1f4e112c7cf83d11f5a1d042cd8f948ad715ac2c2459b84fa560a2c2c41d0ade132c227456b81d201642528057008a562c007801507aa3e8c2cd958709863a8c33d841f1f2e0c443ab80cb1f1e07140ef8fa91f3a183c2b58f9b2b1a219c3e68161124e1612751c0e900b21294214853d0a8a15047c78fa903ba01c48b794b12476097c7c883111f363e740e88f9701be537a2cdc0452b160f547d1856f094a10747d6870b0cea3e6c3e69591085214f42a285411f1e3ea40ee93bb00e205242cd8ee70512041429a869d1d4556463a0867501d223bc4a9931904be46e2ac5d58b1f5a19d49fb874111de254c98c958f84fa3e52ac5c0e9094a561c21284230cf615142a08f971f1e3ea418881dd099252c2ac3c0e900b2129447688ef23d245848d5890d2b1656347cd95872b1156360748059061648ec06587571f523e740ed8f8f28060d7c837558ba3d2243447791ab01d212942648fa90c1e56247cd91b91f2a097c1448f97246a3e72ac4c0df0e8e134aac3c60f1f52077c06582f1061e0c447cc8f97042219ec136823aab0b3e9c2258f9e8b4319c403a8f9100f23e8c03b8f991dee1c2c33d8fad1f2e0c3c26186d30e7a537455d9175103a168450455838cea53cc9fb82d785ae1ad2ac0c28700d123de1ea899711ee47a49fb557f87aa0f4c7d0843f1f3d478602a885b23c223ec00a8460a77301dc9dc557d84da3eaa5c0c269170222b451f4b818cfe12cc8f491fd084a0054a04448b89162e02abdc5a71f4555e67d2957788863e82a02c677235e5012ab3cf93038e0734ab3557583b20744ab3d5671f51053e7d2867105ea46bc77b9267094a12a42538fa11f5a3ea4ab88f931f3a53b47c781e5029d46be000800d235d55c633881df098a017c3488f971f560bd413695751096032c7d280e91eb21a1cab88fa28d0f01e42519266829f10cc343814f029204149fd4a05940a3e3aabacfab0d223e5c13682f50ce20c3c39887291f3201dc10891c523c2224448881df098a10cc30386090c4a3e943a384a309aa3e8c23989aeaae707547c7855d22dd55c6343868d1dee55a62d1878aaacf169c7c8414f829e4c4292ecf8f02be4972ab2c70b1f5549fe13b8f948e171c2c1418a3e8e1719d417c874501be129445688a9116647a4479891127ee10a4385870f24fe134c1e783d50bb61aec2398fa3195e3ea2aaccf9b05f21d1412f80df1f565564aadc8ef108e4fdc0038066aab322c418f555184e23eaaaa7c70f141e24b44b2475f903a032c92792fd09761d7aa4bc32d0ec603b414a54458f8220741da88130e2a27fa8ecc06d08b13c267848cfea10b2c4467683811bc542064b19027aab20f9462e4add87560cfca2248578dda0ca4a4b47ed9c0a15f46f543e5aab20eac66d43e38d22131c1f293a1198e215c3f687f315ba05141f18561232e1b2a812cd5107863652811cc6918ea0f0c64645578aae156c8cb4f71aad655a256ec69127424ea41a889ee953f2b5c5888ae3162e2ac458988bb153d096e14a825a90af0c4434883e52742131caa9873d0dc21b3c0e280b92a9e1e6c97385890a065594a51953f243e4a242e288570bfa16b412d843f0876498c1dd81db03c2097c3158add1ee23da49c79567160d3dc67ae8b171ee22bd41af90230c1e409a7b8d0851f863dc48409067204a129c17e91d89ebb3d747b8815d20493d760b88f5c95bb2e8456e8b171ed2436e0b88f6e95bb41e485690db1fce3e2c0b582c915b9553e188869107ca4e84aa7801d2aa1553e34883e52742556caa786cb004e55be982812706a955b685e8e2caad742f4829857d1a9e0f0c6c946858c721a12ab4cdf51c1e15f4716556787862bd2ab2c691274216242819289276e17142fe840f27de446c09251f981aa47e2906c29d241a073aab1cdf3179e045467e5561815a2cfaaafc5610f1555760a287c70acd556e34883e52742331caa789eea237172488d5553903a) (q (ReplayFast.packedGroup 6 0xd9400e87d918a232548648c550cea3eb211ec1d50a8a56cc16b88671f3623c4184933710963ea20e7c1cf045f563c7d541cf805e3bdc0e781dd045e3e6c1448309267d08be0748fab005e073c11e8fad12aa3e741898743053a0964117429d9f563eb43a182f706263e7c25084c5097212fc7d48fa50eba3e8c24b847b03b201e453a8a5084b300bc7ca8f9d05ee0774074805901964cd41248f99265a0b041078f910636225414e423d86221e02117c1cf005e3eacac281bb00e23e9c1b2801d08861f343ec92b51f4a1d747d6874118b5073e7ce8fab1f1e073c7d48585098a3e9c117835f11b508be017805901d2077c06583111f5a49847cd82f10b0a3e9c7ce88c1115a22fc42e88d303be07541af8161079628fc09e88031f4a14f43128606839f3e747c781d5039e3eb41828805045e0c6445f835f11a60f2a117cf8f039e0fe43388f9d1f5a20142eb81d52b0a3e9c2a1822f04b224bc11e4259805e50ec7cc81cf1f5a12d47ce88051f5624c412c84b9097e3e947d187411ee5096649888d9005e50ec7cc8077039e3eb425a8f9d100a0c140ea80531f5603a4751926104b23e6c1ab8743249a1c3414d8f391829073e01781cf10ca231418c8ea325690c660178f9d1f560a247cd835f06323e9c46dc16124450fe60178f9d1f1e07547d58fad060a201425a83f905123e6c1af87430796236c38743f99f5a12d47ce8805060a175c7c781d51f5656147d38543045e0fe425c8fa50e82553a1fcc4b5005e3e7440283051f5603a49308f9b0e861c3c4b2892d047b283c60a422f805e0314751825704aa1a4c40c93a91891073e0178f9d01d2016418884c70196076ca01835f13e500be0e78fa7005e11147d0402f839e3e9c2c28fa908963e7c1fc802f04be3e5c7d580e900b219ec1e884b1084a23bc8f491ab121a47147cc830f047a3e3c0ee875724aa130c7d28fa3045e3e6c06f874726e508f67cb802f04be3eac33d81cf1f4e112c7cf83d10b0a3ea4258842511de46ac476916106c208f4008906e839f0fe4017825f1f2e3eac074805912aa3e7c52d8fa5097a430c7d083d1039e3e641878f9d10961d5c7d48f8f09620d8c86041cf9f2e3eac8618fa10cf60fe452d8fa512aa3e7c017825f01d201640e780c5238a2244478952f0a82496c7d451d586c649c444888f10a8a54ba861ca5b1829073e7cb821105f60a5c25e925510961d5c0e74a5b87f200bc12f8f971f5603a402c856b1f42131ca968f9905f6084452d80cb0eae077c0e7c1db1f1e3ea47ce8f912186150c1b181cf23aa1aec33888030e79296e1fc802f04be3e5c7d5830b1f3a3e6c06f874706ba296c8b39270a6030c2c14643f987f225562258fa71f56112421f8fa50ad63e821fccfab1f2e3eb4017825f07f23e7c7d58f970cee00bc12f80e90e821d0c7d28f9b1f2a53cca6a889111e225549068fa70b0a3ea422184b51f420f44980520d8f9a1ada017cf971f5603a40178fad23723e54022826729e64e7c3a08991182b110c7d243f99f2a53cc9cf402f9f2e3eac9068f9b04da00bc7d0952d1f3210fc2218f9529e60b947d282c1172e1d1c33786e9182900be7d5826d2b0a3e9c2b58fa508923e7c1e8867b05ea03a48dc802f1f2a53cc10683f8ab0b3eac2268fa5088a3e540448fa0a41b3eac906844d1f4a11141178fa0a41b3e5cac283571f4e01647d5923b1f520c2c074833723061d4c15f8fa5045e3e84263952d10aa1d5c7cc8f9d03b63e3c1088f910a864832ac2cfa700b23eac91d8fa9061603a40dd8f8f0a860cdc8c18753057e3e941178fa1098e54b442a8f991f3a076c1088363241a3e42044c0890ad65612adad2551f5a1d0cac146ff88823e9218cc1d505ee11147ac80d7149e05741408f972392236445883cb078e0c6418f880307160afc39f81a11f3201dc8ed84a10dfe3eb418886910e7556ce2a28161027954b626380e900b20c3c7ce80cb0eae0c040ef81db1f1e3ea41b1940313e621948d5952d1f2927ce4f995b1888a3e9aad7c39702f928ce0ea805306c6003447591f723fa0044120400d8016003451941cf8482218c0e74a518e8a2942ad6c1cb1f394f3e21e8fa68aaf03ac7ac803501de3e4c0798fa5019a02ec0e481572b5a3e5c9e784a3094a155c7d18fa104ae09749d0825f06ae14f403191b12a994f3e06680eb1eb203bc7c98157039201449e788432b263e722abcef7094612942538fa31f423ea42ab93a0ab5b072417d8a4eab5719d47d555a99f4e1f640b887cd15a556867d587470626132c0f480f500de11147d3861702de0a0cad05245894e4912ad3c0cd1f4a503407684411f263d647d38fab02da4f82ad2ca4f1f2d568e1418faaab432b4456488250ec61fec430559f8d760af2acec013002a04e4431823aa29323b44779161235604e4008823a9213243448491cf2291215602c8854ab37200c1ab838b07923e72accc38b2b2f06340c5559583960bdc49d559380ee0bf44755571814e02c425284a3094e12a47d08fa31f523eb49d0923b2ae23e6aac8c2871f5556369e48f94ab0f05c4ac35301884a4fdc338867b1f5a3e5c1448ce72191161602c80e90896077c7cf8445089a3e847d283d1094a3eac11785851f36132406582f1061e0c447cc8f97042219ec1369300ab1707140e481c71f1e3e442a981030291) (ReplayFast.packedGroup 6 0x8bc97f8f94827b04f47ac822f1f2a00d4034883f1f3a04f40a98f9502ea3e6c7d58a3f1f523d6401a824d048a0d5c11780c7018a3bdc46988e710ba064c7c980d50e1a54047c7884503c20d940a2887d11863e4472c856b24460e2495d8fa11f4a3e9c7cc84b10a8e53647d6844714a254dc3a994f316ad064e0ee81db1f1e46f47c84175827a3d6401a8357045e071406b8063107e234c7ce80d705ee502c1e382bf0582064a09ec153049a0d5c1178175027a3e3a0c9cf990716068209ecfab038a064c29e813d10ca23141c492231f4e2c6c35386a3163e2c642258a448327064c7c881e31f522c542a485432b623e820c9cf95237a219446292231f4e111416b8fa082eb054c1aa824d06ae01c47c982891f36036c7ca822f038a031c77b81e106ca05147ce8f910372270c5718b15156239644e38b1b05ee3e84210841f239a45ac10f822902e9054e11780b9018a054c0f081e503ba3e440dc8fa91f26073c7ac8a5b028a46e400e825706aa2b1405c91b9008a3be40b78fa7089a3e947d58c950c2653cc6258c4516e230642c98193032a233462041cf82a607747c9816b045e2b120a9c3c9039e3e8445f8152839f3eac52d835700e23e4c3478fad1f1e08bc0e28ea3090e3e6c06d82f90e8605640e7813d063e22c4432415394b60d5c0388f930d1e3eb47c781c5096629d42438f9b01b60be40e7815294eb02e46734955a2c22114920468f9f1e08bc3478955117e05747ac48bf9f1e01c43c0c1591f251a3e05c801d23720f267c78f590d1e0f247c7468f82ba3e4c7ce81df1f52076c7c8822f018a1e0412b825512aa19c41ab8fad237a12d418288650d1e24c406b88be8f033e4c7ce81db1f2208bc10a8f99074a0e5c61043c99eb2055c3c041cf8a7a073c7d385451f42110caa38fa507923eb20e7c4451f423e740e78f9494b702e406294e6941b0a0c7cd49f386663e6a4aac0c504ae3eac95a8fa104aa0d5c33881c513e628347ac8a3f1f5212c45288f8f0a922552528c4b103ba3e4c06a8f7f24823e7c422844710fa15ac7d24a3f83ca077c7c7870d1f2528367d5844b192a53cc56549f3a56a3e8406282571f563e9c12a83570ce202e44f98fa903ca077c7c78f930e1a1514aa291b910ce0114478952f1f3d27ce95a8fa1018a0954258854113e62b1c0a28f8e93e7150c0e280c504ae095495a867106ae3e844aac13d10ce23c444a492f83ba05bc7c948fd9f4e057c0b681dd1f2523ce0b58f9303ba237e0ae8f8e91b712cc25486ff1f4122fe8d98f9a912b15242144881907e2174319486f806a3e5224cc35f1f39054e24c815300ee003c7cc842b0ce250ea3c0cfab0e1b3d641438f9d06be1c347d68f5901aa07147ca8035257e018c7c8883f1082078c42e88e31f52553409b853d0a92150c0098fa11f4e1a4421e93a108823e7c7d193531f491c367ac80d50e1a3e440f18687050e3e741af8f9d1f52201406a81c5239223641e5470d9f3a1a1c3868fa109661a3a386c0fb1f3a1a1c34784a90e1a3e92387c743063d1c360e28f590d6a0d5ca1c870988763e7a35acf9d06be2bd2347c0fb00ea07141af91c68d0f0c147ce4679860609cc25084c5097212fc3878fa91f4a3e8c06c86870bba134a339c67524f210a2312c4c7087118569468f948b0b3e7417b83051f363eb407984bd24c1151e33a830527ee003c1ea882f2aea3e8a268c4c11f51121e07582890612095c8dc8fab008a325402294f31f2a3e3c0388f930512056413e8aca88bb0a2422480f306123eac67382571f2a53cc64a827d185d0e5607787568723129401a8927109224444238953107e23cc47380d907223eb43a0867527ee134c26886b5141a478c1e885b91f46121c26088fd1f52255c2ed87090e1e0bfc9a54391818e129401a8927107e237c43488e7098613247d18fa907aa478c96885490a8e19e4339853d1f1e3bd477c814922de03dc7c889fd1f3a07441c8839502f249bc22e456b81b205aca3e43c98952037430b83c91102244426983f98e823eaa1e4c0dd0c2e4c8a18dcf9f07a2560a18cc2892aca3e6a16bc1cf1f3909667d48fab0c2656220e7c44d1f4a022413e8faa8113015c0388f930392056425280dd01123e5c1af841d039e23b412c8865239e2364462887b2b260e241c281f903ea3e641a486130c2a085418680c102e601d405a82f7060a3e6c7d6828921921a3ca6c867129ca0a767d183d5084903060d1886f2242231c06083c707920c1480d425980e23e4c0e48057027a04dc2a4800b28063ea405a81e305ee0c147cd8fad01d64a4a0e7c0711f2603740ac81c91dea3be48b0887d118646f40fc81f5070a18541d8945c81130d7c1068263060208e444691fd22c223ac005813680e33eac0e78fa1045e3e540448fa500e206ea11ec35f1f1d01c60178f9512aa3e7c0e78fa100e208bc7d580891f4a3e7402c823d1f1e07740a68355199627ba11ec35f047901c64aa802f00e209240e78fa1045e3eac7ca80891f4a0a247cd80591f3e0f4412c8f8f03ba56d212cc02f1f2a3e7c0e78fa11f56016411780891f4a3e741ab823d037711347d340719f56073c7d0822f2b0a3e9c7ce87cd00e206ec7c7854506be307c6658c1c80e33eac11795851f4e1f340e78fa10ad63e942248f9f005e3e7402c83571f2a53cc11e8f8f00e2)))) (q (q (ReplayFast.packedGroup 6 0x53a4ac945e19f42129406c801100e203bc7ac92611f2e19fc181868e8ab7130426580110616215422944d591e23e7c30b80d908e63e8402b84a52a2a0f4439f8745084a3eb433894dd1f323e7403b81cb2b2a21e494544738c2e11cc7d484a7099f56247d5447387c2185c06c8ef71f561d1cac484d5095211cc7d694b70b46133c9888624899f3bdc2ad878a883f03642658fa308f6128c26742fb898e004414fc30b10a9087e06c8f971f420834a048891122201c47c983f92a2907161859206837303540b69232832722448dd88f1107e1094003806882eb0a2434e415b9f560e447ca415385fe0a7a09ec4a9027900be00882f105f200ba09ec1c900a6036430b87411212134a017c8551f3500460a98fa501b204f47cb8011094e3ea40178f590d6e05d2055d2311f3d00be0c98fa12b6204f47cb81531f4a00442538fa91f3a07947c7836303be3e4c0f1940301b2185c0ad90a880233e740a98fa501b206e410f8f59015600bc7c981931f4204f47cb8055038a0c0405a887d00223e3c0f28fa90c2607e4222892f1f4d004609e8f9700aa054c7d280d90156071418088eb23fa064c7d083630482004422291c703c3056c7d340ab82a63e9406c81931f4204f47cb807501563e440f081e31f1e3e747d48a330a8656c210fc02f1f26054c7d280d9027a3e5c10f80750002002c7c881e11f1e3e740ab9533263d087e0a98fa501b206e409e8f97038a3eac139854724cd00be0a98fa501b204f47cb81c5005e07747ac8f8f155a3e7206cc0d901ba087a0dcc67103263e840a98fa5027a3e5c06380c503723d640388f93087e11147d58f9f1f4e19dc30b8fad05f6064c7d0813d1f2e01540e2870d274214f420f80b5125a17f42f08fa88e1b054c7d28fa308f60f4c267890d11ca4d4c7ca41b98372107e09e83fb8a8e3e5a0dcc671027a3e5c20f88fd1f5609cc1fd80010371107e0c98fa1027a3e5c0e280c7018a10f47d58f9f04e6107c01b8fad247e0bee03b80791f323e8c9d094dd0da6554c39e419382a63e9409e8f97094a064c7c781dd1f3a3e4c18080dd05f63d649c090cf0d6f09cc7d5468f84de433a17dc1531f4a12940c98f8f03c23e4403a81c5027a3e5c02a81dd1f2603747ce8301016a24b447591e903ca3ea406380c5248a1cfc35b8fa70a82283c21489eb100619c439d8fac8327054c7d284a5027a3e5c02a81c503263e9c17d8f9301ba1a3c2a48fa903c63e747c8940306020d8c03a88eb238e47a40ab8f590d6f112c7d592cb1f3d1a3e7ce81531f4a0bec7c984a501ba04f47cb8301270228ca17dc1531f4a129409e8f97005e076c0ef8f591f223ea47ce80d90a92268a0c9c1531f4a129409e8f970a8a064c7c9802f03b63d647c88f9d01b2268a0c9c1531f4a071406e861702b649d40c94153827a3e5c7d5827102a5064e0ad813d1f2e0adcaa2415383263eac0a98f59027a3e5c7ce82fb2479064e44888f11f56054c7ac813d1f2e113422184491f4e3e847cf867b2a5e15042a281931f510bee33d9576832707947c741539f5604f47cb827302a603547c981dd03b63e3c7c88f9d06c623cc0c98a0b22c20014849415382a604f47cb8273038a0bec7d0867b2736151e1808f9c85f723cc17d8fa300f2054c1fdc13d1f2e09cc0ba8fa92482210c51e8f9c85f704f47cb827302a60714220843b11fa3e7c92080371082211c4718953083e3eb40dc82fb05ea3e647cd86d307f64cba0dcc8fd027a3e5c02a81c5237e01d47c881e10371107e139830328090fee219867108763e7c2208fa7135e11cc2708a7b29e61adc65983fa879350b415e4153827a3e5c13983c91f5a029c0ba8fa909623e840a9883f2482110447e4175827a3e5c0e281e503be3e3c0ba8f9c8793029c059813d1f2e071425a88db1f5207940dcd25d1f39054e8dd8869016604f47cb81530ce2471411d823f1f32082c00881b905af3e3c15bc3631f3906e60e280c503c207947c88fa9095a3e8c36982bd071605f20a9c893014e04f47cb81c51f3a054c7d481e503be3e3c0bad5351f25054e05380b3027a3e5c0e280c70bae12b47d183e12742110492e81e11f22508c53986bb1f320844aab413d827a054c7c9807103ba237c7ac4153827a054c0e281e902ea3d6414481591f563e6c7c780db03c207947ce8f911f5201d40dc8fa5094e184c3a38a4914ba292c512882503771fec3b141b9827a05d47ac816f037505d60b5813d82a607140dc885d027a3e6c1448fab1eb228fc02881751f3a3ea4422884310fa0adc7c980d503f21c342b586090c223e3c7d28fa703c23e4403a82d70ea63eb434384b511d50b5e06380b909ea110422384731f423e7ca799030856f077411e8192827b04f406bc0db01ae087e7c980711eb104f60dc885d038a04f445688af108621f40ba8f5900e23e4c0fc80711f263e7410f8fa90c22184c7d3844d1f49087e0f281e31f1e500c319413d827a0c4c14a8152827b06e409e822f018a01c47c98fab1f2a06547d6821f1f3208548948fa100ae3e7495782bf056e1b4c7d18079095656520dcc13d02a608bc41f88a9129e05d47ac807105123e4c7cd8f9503724474114cf99043f0bcc16092ac837308bc0a98fab05123e6c0388f930ce206e40e7c9bf1f3906e63a38fa5089a11247d394f32419065617c870e82eb) (q (ReplayFast.packedGroup 6 0x536436886bb0f1611841ea8fa10ac21892349cf910abe178e23885c70b59157e02a86bb0da629dc7cc447b9dee157c7d484b1095a3e847d1862508f6557a2afc0111dee179c7d084a51f4a157c2558fa28abf178c27584f3195e52dc38a878b0abe181a2f3c55d0c490a860bc81d302063e440e880db1f2e015403a810507f600840088ef7108a02d425080cb05423ea42f384a509463e847d1855d26224e822f3c10502f221140818f9103a201d41fd80db1f2e01540e980b50042004425080cb05423ea4457888d004e3bdc7d2928101da3e6c7ac826b063e1cfcad38fa109563e8c2f18671238a3e6436994d88bc71cdc39d86cf101e1e2a150c4a709623e947d080f32b4e3e6a0e9c0210022033406c80cb097a3e920bcc1031f22074406d8f9707f603dc010802700223eb40e980cd01b2032c7d284b9097612dc7d08fa91f4619fc402817912ca23e4388899704031aeca6c8f9882f303647d284bb1f52029c436892d02f2178c0c6860903e208047c941d39f5a040c7c881d101b63e5c02a807507f60a841b28859016a23ac8d5892d23d2074c29e83cd1f4219fc215801524d10f3629e855d0bce3ea20e9c1031f2201d41fd81d101b63e5c02a836510b224c48d583cd1f52074c210c6771f55074e40280db1f2e040c1fd80270e221aeca6c8f9929860d5c0e943cd81b63e5c02a81031f2201d41fd81d106ca23ac8f48859235600a497d8fa10cfe0d74120d2db04810d9608184b5096612bc7d48fa11f4645a49d042a180220a843e187c50299074e0818f9101b63e5c1fd802729b23e641ae81d285433eb40818f9103a2036c7cb805500ea04141fd80f7004e3bdc3c5864729b23e641088397079a0a8435e8fa308420d9405a44218052008400884a1095211c474a8fa4879b03dc44c836590da05f20e9c1d100aa01d414b839729860e946a2888d23fa214c47587050799036e0818f9100ea04141fd8ef701b60d5c1b2878b1f3a07440e98fa100ae108412688bf0c8e3eb446e8abb09663e641cb869310b2236495d4781a67e3e4a349cabb1f32006c0108011019a036406591b91f4a12dc7ac8fa32b221af461144218206041401080110842033406c80cb1f4a12dc25d85b28843009c12b81d31f42015c0818f9101b63e740e881051dee0d943c5835700ea0fec3498fad08423e94252885911b207441fd802725760f1c7cc838b0da24942210c1031f22036c1ab8f9d03a63e8401382570d263eb412f805703a2050c03a83fb0042004492a84bd1f26032c0768f5902d62c6c58a8421233d1a4e12f805703a201d41fd8021004e0044259885911b222c418c8fa50d26032ca0680f31f263e6c956933d057e4aec1c582b51f311a4e7d281d107f612ec46b8fa8863312cc12f83191eb256ac41741d38206036c0828ef706ca1e2c0a180290d164e8421c84c50b65036e08280271dee097406d8fa1038f1a2c349878a81b73bdc082802704ba22fc7d6867104aa040c7c883fb083a1e0406d8f5911ee071c0e98fa9098212ec7d18fa511e6556247bc4b301ee009c06c8fa5096e12ec7d18fa91f560f5421288f711d23e6443588f513fa11841c5959e838f3bdc45f80db1eb23eb4259825f0ce201d441740db9f5a12cc02b841d04be01d403881751f263e6c7d581c701b6216447ec8b103291e0677b8105004e097445f8fad04aa008400880cb0f023d6418c80ed1f491e0601080110196033477b8105004e097445f8fad0966095412f867102063e4403a83fb105e008400880cb03a6071c7d48f93281a5064aac4545802241bc09b813f1f5214f42a286071f4e188c3c046879f4a503407980ed1f263e6c7ac815727c10fee3438fad07f63bdc47e8513117d23f63438fad07f60bc40138257118a00441448f951eb2004c2c28fa491e73e8412e82550ce2097c0ba8f95242a3d62472c029004e1b2c34886cf15321892471c51302112376081881091a71cdc1968256918b166c7cd48bf8d124842408d4d722ea0e9233cc8110f0a1b5a23dc4c30d9e508a22fc4a909963e8c23d841f0d7a0f4c22f43858cee0c0c139823b1122244446e867885fb12a42598fa5132a3e82035cf93019a3e6c0ab81c906ae004414091c911b2566c0358955026d01ae0ab81c901ee000ca019597244d004e188803504be03640088fab070a019c930883f108a03bc196832711a6239c42e887d1f2605ac0358f8f039222fc00988c50aae1cec7cc81a12b364472035cf9302d603640088ef71f3a072c2b5806b03f23ea47d386090aa6181c401880f11c60d5cacd83cb03420bf47cc48e386224bdc013810529c2097245fc6331f3903ee0ea884300a60364ac98f99107e239c09880110016004c00180fb12760c0417b8f971f3622fc7ac88c52876447412f8f951f560e141ab9261018203bc7c94385898e0e447d040c1908a230c43e883f11a607540ab8a710ad60e241c281f90b760d2406048c58ce21a444c48fa0917f0854243489383aa014c06c815710de1c3c41f884311ce2174aa681370a7a002c009870d1f5a551c7d084a51312564c338943b1f311c3e06c92328e1b12a418288ea8d1f09ac53245e19f4256ac7d083d1094a10948f4890d07f227422adcf9f1f420f44252805701b20044260855b1f5a17847c992c500b203ac930926b1f2e3e647ce867f0396) (ReplayFast.packedGroup 6 0x1e4abd417980a6471c42d885106ae23c4003825d0ce2262209fc00d1f5204e40818f9101b63e3c02983fb004200447d2884b09763e4c06581c90b4e3e8c03c893b107e1a1c7d541398042004406680d9019612ec7d2400d801a3e5c0558fa1004200447ce81790272033406c80d71f4a3e6c0e283091f5a56ac09f41399f3a02ac7d080f701b63e3c0bc906f10ce23c48e7800d1f2e075c2a4805307f6009c8fb9593001e3e64215830d0ce20b5c12e8fad06d64ea43e088051519003609c823d1f3602ac7d081d31f5a19fc15b80db1f1e075c2a483fb01ee04fc00691f6856f02ac7d080db1f1e03dc1838f991f3a0d8c1b2906e83a708f47cd80db1f1e075c0558fa10a920fec07b830b03a60b5c15b91f685af040c7c8802700ee01e47cc82d71f4508f606d8f8f03ae02ac7d0854907f603dc06b823d1eb201c47c9841f1f5a0bf40ac91ca85fb009c03b80791f323e8c17e86d324a1107e06b80db1f1e075c0558fa10a920fec33f957d03c10bf60558fa101b63e3c07b838b1f3a0d8c83792a9267908f606b823c85af1b4c0c482bc847b036c7c783fb03ae293a0f0d345273210aa09fc0ab1f42036c7c780f70042004406680d901963e9425d84b71f5226747d1410382e6036c47140ab9dee02ac0818f970a26071a09ec4b91f4904e606d82d68207036c7c783610205042606d8f8f00220782055c0db1f1e03dc014813f087214f40848fa50882110c7ac815f027a02c40538139236202aa09ec1091f4a04fc08180db1f1e004409e8f9b03c303cc7ce926106c63e5a09ec1091f4a110c7ac80db1f1e035c211823c8213036c7c78423005204fc21c82fd1f52154406d813d1eb2057c06c853d1f1e0fec07b823d173a04247d1413d805204fc21c82fd1f5215447d3853d01b63e3c1fd80f700e210fc0f08f931f563e7c0e48617027a04e47d6886705f624447cd8473083d0bf606c84cb005204fc21c850f0a7a036c7c7805307f603dc2eb81d7094e08f47ac8071088a07847c98fab1f4e159c31691cb1212274430887b914ae1a9c54b423d805204fc21c853d01b63e3c1fd80f705fa04e411e91ca85fb036c46f413f82060d5c06d8f8f004e032412e83611f2d040e06d8f8f00a60fec07b81030942131425f84b9098e3ea47d18fa51f5a075c03c80d910b647dc48885431f4e10f47cf8fab0e824dca081c0db08c2458442284d51eb211ec7cb813f1f3608040af843d02063e7a100c0d72b1902ae220843b0155042606d84a71f52169c2d18108827f009c0088ef7027e0c24930899505fa08047d2447b89aa3d642309161108a21948d583fb047211ec7cd80a7027d13562308867122201c4221843f088a3e4c7d28f9f1f4e185c20f84d51f3604fc17d917088f70fec35b80048157057c0554005800a019a11cc26b0d1e0016002823888c33e7406d8f8f07f603dc014802103aa52fc09b853d087219c40f08f5902be055c21e84411f263e7c7d28fab2ae200dc06c813f05423e6c7cb8747050a1a4491f875d13ee093451a42a184e646bc8db41e180e211140f08f92827f036c7c7805307f603dc01482a106160c241838fad1f2e3e747cc81d500ee04fc47580d91f4a11047d58677298646ac22188651eb2057c98f436590c6530a150c0db1f1e0fec07b80210022032c42a80cd01de3d647c98157039204dc8e3823da2c20004523420189463eb47d1869111ca234a0bcc0db047904fe8e791fd027e4b34a614103a6763eaa06dc0db04023eb41858f9b06223e5c1348f9d061e3e6494a80db04023eb40818f911f3a0c3c7cc839702f203dc15088888403036c1008f9b060e0c247ce8f991f2e0d9444484610ce20d74a61446186ca222406d82011f360c247cb8f9d060e3e642308fa106ba25da230c0db04023e6c1848f9702063e447ce83071f320e5c1d286f7019200a421c9169268e3ea47d588050cee37321b2c1031f22036c1008f9b1f3a0c1c7cc839702f203dc150c86b02f908060818f9101b608047cb8f9d061a3e641cb95a301ae495c7ca4201aafa05e40818f9100ea08047d484b50842035ca828f9c8403080425488db09660d947d28fa71f4219c421d84431f3e3d647d587432676211c4a993188403015406b817902063e4403a83fb10b222c47ce82011eb201c47c989bf0e863eaa100c17902063e4403a83fb01b6032401482011f4219fca8242018aba10e4338926682f3040c7c881d11f3904162b08faa81b73e7406d8f9700aa040c7c8807507f603dc01381d102f2074c150886d020a128426384c90986216c7d08fa91f4623ec4fe83d5072e08042304105854221b40bc81d302063e440e880db1f2e01d408283fb004e004477b847b0ce24c447d08fab0ac21a4c7cc94d90abe1aec3698fa91f4612c48f0469383a203dcad74561802209b41398f9b10aa3d622afd4d90da21b4c392878b0f8653aa23dc0210022032c150886d02f2074c0818f9103a2036c7cb810501ee00a4013847b0ac23e8c2af86bc8ac300a40bc85610bce3e840e981031f2201d41fd81d101b63e5c02a810500420044065847b10b623ec150886d01ee009c1ea86930d7b5364ad78f988d271aec230456182f2074c0818f9100ea0fec0e880db1f2e0154014810500420044065847b10b623ec150886d01ee009c77b8fa90d263e8c4fe83971f32))) (q (ReplayFast.packedGroup 6 0x7d443d887f118222c411e8388847f05ac1ab80d707164cf446a88432b1908f606b908d0d4e3eaa060cf9b05022b12009c0ef1f2605ac7ca803501de3e4c0798fa5019a0034060953b223a097c0098f9900c63eb42ab884907f23e3c48889d125ee3ea2060cfab01e63e940778f9306ae3e54066800d04fe4904422887d118603047c792230ad6074e7d381c5a45a3ea2060c0cd01e63e947ca827f248220fc42e80ef1f260d5c01a8557237a03047ce41b99f360a140c988451186018405d817104b60d5c91141939f2a00d406681b900ce3e4c13b80ef1f3505f613582f501ae0034008884323fa490411c815f02f30d5c0a3414f899609ac06b814e82b73e3c0ea925c827f05c4920413b940a3d6209cc05b00c2035c7cd80d91f4a029c066801100d207144ca8fad1f4204cc143886f0ce504ce0068011021314f40a4400381ae3e6c06c8fa50022018403489951f42029c0528f8f11be000c2a48fa9250201741438f970cf60d840c9823e8007237c7c780d71f3603647d2801100c201a44ca8fa1014e028c05280031f524a0425d805d1f2e158433d959d22921092001c8df1f1e035c7cd80d91f4a00440308069132a3e8405380030206225402e867b1f2d000e47688f122c22124a7c80032b0101a67ac80d71f3603647d280a7001a00441858309060e3eb47cb8f990cee09cc8e2889111e201a47d093f713d6064c1e8853d1f3e0524223815e80d33d6406b8f9b06123e5c139830b1f5a19dc1838f99238a22344968f9d00d2041e0068011079a0522034cf8f01ae3e6c1848f9704e60c2c7d68677060e3e648e291bb107e22348b08f9d02ba18cc001806881ef3d6406a8f9301ee3e5c06b8f9b01b23e9405380cd04be004402d81c51f5a19dc91e91bb107e18a47d3817100d2064c01b87091f41040e00880cd01b23e9406b8f9b038a3eb44ca80cb1f4212dc9fb83d51f4503de06b8f9b01b23e94066825f00220174184828924c207144ca8f951eb212dc7d68fa1006a03547d18f9307aa4fdc478884900d205c43148fa680d7017c008806b1f5a014c149406b80d63e8c21d8f9f002203dc4ca829281ef3eac7cb867707a6097c07b8f99060e0a4a07bd1c5111223d44cf406b9f2e097c7ac843b1f3e00dc2208fa71f560034008806b1f5a19dc06d80bb01ee3e6c1838f991f3a471444691bb125a20fc0dc806700d23e4c05180a702be496c0a482071f5214f430488050bc903de7d5825f1eb2035c99d88fd108d036e21d8f9f006e3eac25c805f099600440658995019a50347cd80671f261d0c42380b59162073a035c3e100be097c7d5843b1f3e3d6425c80111dee014c7cd933b107e46ec05a80cb1d2a13c44d794b70da63e648e2867100d6189205acf591f5610ec7cf801100be014c7cd933b107e46ec42180d704be0c3c7ce8f9900ee4714938867106c63e3c2f38fa9147a02ae00680111dee12d42568fad1f460f8402f8053087612e4147804d06221a4401680cb0c4a085c278806b8a163c8c39d406580423ea42588fa108823e4c7ac81571f4e1844564405381e60712010cf59014e02c4059805300220084185928080a70174ad240219f263d647cd802102ae029c05884a10022032c0298f971f3a02ac1ab806b00ca182431090a903f23e9c001887b108606e2032c3571f263d6401080b10942004477b860700ca14f43e3850b28063e44aa6885f10ca21ac46c88b102fa4aec1c58f99279a0afc14092ae81573d640ab86b480cb12842d38fa309563e8434884f10e75014e05380b10166293a010c3111f2e53b47ce400d81563e840818f91001a12c4255957b1f5100360108f97001a3ea40558fa100a6036406b81391f4a3e6c064810906160c1c7d68f990cfe530c886806480a7036c7c784231f3a02ac7d080db1f1e00847cb8363016a03dc7d682d72702036c7c783fb00a623ac8fe91e900423e5c05582411f4103de0108f9701563e8406d8f8f00a60fec33f823d11d647a48fe8240816b00347d481031f22074c05a8f9b017600847cb80db1f1e014c1fd801b11d647f407b8fad061e3e64938825f04d646e47ac40f781563e841fd867f2afa08fa05ac0211f2e02ac7d080db1f1e014c1fd830b060e3eb47cc867f00ee469ca614021801a3ea4010830d1f320c447d6807707f60c247cd80d701b63e3c0298f9d03aa216c47d806582063e440558fa10b4e265c7d14021801a3ea40818f91020e036c7c783fb01ee009c77b8139016a00847d688bf05ae09741ab842323ed008605a813f001a3ea409c80ab1f42036c7c780f7004e0adc7ac80651f260084338842911da23c48b08849026609541ab815d027504ce06d8f8f04be05749204021856e3d640558fa10042009c12b825f2ab2056ca0c40b5827e00347d4813902063e440558fa101b63e3c1fd802702f204cc05a8fad056e3d642d38fa300f220cc18c867104ad02d606d8f8f02f204cc09a800d1f5204e40818f91020e02ac7d0805307f603dc0138ef7117e0b5c264825d016a45842a287c106d505e609f800d1f5204e40818f91020e036c7c783fb01ee009c77b81791eb201c47c981c9056e3eb445f82d704ba0d5c8e342b781563e8406d80271f56121c3858f9a82f302ac7d080db1f1e04fc0068fa902720fec07b8027047a108c0bc423d801a3ea40818f9103a7) (q (ReplayFast.packedGroup 6 0x2247d580711f260164008831128764324ad68f991f2a029406584bd1f4a3fec053873f0e8e27ca053c0711f2600bc7d684bd1f4a13247d480d900ee028c7d0805701124914179832f1f35029603b80a31f42015c7d580cd01d603b47cd8fa505e60b0413c84a51f65028e0178fad05f63e6c05180ed1f4a01c4ad08f92814700bc7d682fb1f36131c7d580711f26016400880cb05e20c441878f971f323e741368211014619c411d91fd115a26fc3a38c14814701c47c9802f1f5a3e740e5830f1f3201dc17d8f9b1f560c447cb826d00aa0bc406b84431f4a1d1c4df88ad115247f449d92710946129c1b18fa31f523e3c1f085e6805f3e547d5802f0cea3e8433b8f970ce2022405180bb1826095a051cfab011200bc33886751f42110c7d287410952036433b8f9728763e6417f80711f26004421f84451f3e3e9c30b84d308be243c25f88b124c23e6c13c82c1063900be7d580a3005e3e9422480a51f2e3e541338990814b029c52b80a31f4212cc044802f1f4a11247cf83d1084a23c4076805700e23e4c008943b1f320bfcad6885b01ae3e6c930830909be095c052929d0665029e37b80a30d3a3e842598fab011200bc7d284491f3e0f4421291e901da015c0388f9300b200447ca8c95014a117499a8f9b09be035c3a1827913ee56b417c88ea814b3eac044802f1f4a1124a798f9501463e842598f9f07a2109447491e501da00447cc8b97041e498418484b709be3e8c19982bf02a500be0178fa701463e847d5870b1f361d0406c80711f26112c7cf81790bc247a47d4890d0ab60292017c0a714ae028c7d08fab0e820364259805700e23e4ca8a890d122247a4212842907aa15047d18fa92ace1304017885a814f028c7d08fab0e163e6c075874101b212cc37b80711f26004434e9261014e3e7c2258fa72a2a24348f4842508520f542a084d11f45029e0518fa10dee1a747d580110e163e6c07592610e8203640388f9302f217848f48fa9121a1304052d3731f45028e051843101463eac25c8fa50e8201c47c984c51f52184c0528eb5088a18b2052c6f7014612e47d280711f2613147d486131c0e2894412948a81473eac0518a0d0146004407592612aa23e5a051c01101463e5c0528f9b01d64982052c0711f263e740e584431f4a12a47d5874306261bdc0448fa50eba27dc4fa91a081473eac0388f931f3a028c7cd8743014a26fa051c0a31f5201c47c981cd096a00bc02c801101d649ac7cc93b901b23052051cfab005e028c7cd8743056e029645691fd29aa3e52051c059002203ac9358f991f3a0d748e2888911ea46947c885a71f4612bcabf9122811302d406c8fa50886097c0448f9b1f2a0a247cb80111f56016405a80d91f4a014c7d6867729aa223442980a3014a03ac038800d02ea029c93588551f320c847ce835d234a0f1c1e58f91071620140c58d331f5217240e185a70ffa1b6a053cfa104be02247cd8f9505123e5c0088fab00b202d406c8fa500a63eb433b94d5112223c405384b7053902d60448f9b05123e5c2a38fab002202247cd80b510aa12841448f9704be01c47c981f51f5a0bec2648fa11f5219ec0e6939a83eb3eac00880891f3602d442a84a105123e5c02a8f9504be01c47c9867729aa47f40fa88eb039a3ea425d958b098a3e9410f8fa683eb3eac7cb86770dee01e452b8fa3097e1a7205ac0891f360a247cb825f1f5601c47c982f106160c1c7d68f9d1f3219dc0e593b9095212ccabc408981123e9422180b483af07d40c540b581123e9407680d704be01c47c9805900223e8405a81d71f5a12f40658311061e3e5c7cc8f9d00ee08440e594df095612c47d18fa90b4e475c7c841d79f4202247d2825f1f561d0c224831a816b03b47d58059002219ec33a8f971f5a0c44903408984be01c47c981d71f1e07240ac80b501123e8205acfab0e8e035c0388f9305ae07e405a887e85af01c47c986172b6102260eb8f8f1f2a097c0448f9c83af01c47c98fab0e8e097c0e995ad1f3a0bdc4df81d711663e8448884a52b110ade06b831e853f0bd4252867b2b1224348f491fd25b90a167ce93b1121d09fe06b81f884b3130c14f41d79f260364265800d002205242aa855d1f4e3ea4316816f094e272c4e4882c83a701c47c9800d0c26185c0e94179894a4b22099c0711f2612942648258800b3e847cb82f501b212845c08fad098613247d18fa9000a4e049cd4005801a00440e681d71f263e3c03881331eb24b4447788f1235621240bc800484ab3e6c3a384cb01ae131c25f8fad0eba3e8c12a82151f2a3e6413c91f484ab12fc7d18079098a3ea42638fad0e8e128412b825f048229748d0424183b23e7211fc2011f52129c06c8f95006a08f426384bf1f5a3e8c7d5827f0e82019c8f788491f3e2444269860f279d0806262823d047e3e9c262805d00a200447cd8241087215747c7815f0402210c12a80cb04e706e47d5425581b20c341888f9d1f323eb40ea80770e19090606c802b079e0f641f08f9f1f46128c120825f287643247cc8fad0e8a242a120c3d91f3e00dc1f08fa323de1d1c7d5423f898a10f42a88f9f274200dc7d18fab047a3e6c142874723dd08f6008801324c107d61c5933c81833e647cd8f9d047e3e6c7ce816b2b5a0d5c06b800d002203041268b0716360e5c7c8818b031a) (ReplayFast.packedGroup 6 0x64a003c02f000e3e842ae8fa90aaa3e9c0028f591f36016c7cb817d10f624340078fa5094e183c267400f805e001c7d0855d1f5215547d38f9b000a3d6400180f11f2605b40e6861104fd001e7cd805b1f2e0bd40028f5904d600bc29e8007107e239c8dd9381047600542134007801a00440a380051eb23e6c02d8f9704d600bc29e8003019a0d5c0038fa90aa6003a003c2f5000a3d6413580030962017c0e68f93281a249c11c8007260e224202fc003019a01a202dcf9b005e14f400180cd000a3d64028800d1f3a0bdc140805f1f42016c41f958d2b0e05ac7d48f9309620904a0692d30002249a02dc05f1f4200147ac8f9b001a0a047ce82f7005e14f400180cd00a2239c7d5805b03723e9c9168fa909620904a9c405b802200340a3802f0f8e14f40028f590ce2093402d81c52b51017e0028f59005e000c77b85550ab23e9c0e3827280b712c4473842880a715dc2be8de680070224001402f801a00440a4400f827e3e9a001c0711f32016c0178fa100be000c0078f9705ea00147ac826b01ae0144008805311d601e47d184bf01960c3c7d680770ce246ba03bc00f1f2e108452b407180b6000c0078f9705ea00147ac80d700a201dc4758053800a3d64001800f1f2e09ac0298fa5108600dc7cf802f1f4210f40be4037806e249a029c05b005e3e8402f8003001e3e5c17a80051eb2035c0288011097201c47d580cb061e3e6403b808911d6210c0294089805e3e847ce81d903a23ea4ab98f9080e33eb40178fa10006003c7cb80051eb209ac06b844102fa3eac456819480b7000c0078f9705ea00147ac826b01ae016c038815b1f3901c60178fa100e23ea425386fe80e300bc7d085510dfe00147ac80b1005e3e84001800f1f2e128c7d1814f2741016e0178fa100be00147ac8003001e3e5c135800d0022051c0a483570aba3ea425384b5095a3e947d68fa31f56474c1878f9924e246ec41f8053a6761c22017c00d0022016c0588053021200ba02dc00f1f2e4e0400182f5000a3d6413580d7219d00be029805b00e212ac0178fa280e3000c0078f9705ea00147ac826b01ae01a69c081e0805f00bc7d2801123a6000c0078f9705ea00147ac826b01ae02a47d68fab061e19ec7cc91c5112246ec478883f084e001c34740538006003c7cb8005027500be001800f1f2e0bd40028f5904d6035c2529381219d003e0078003061a3e6417880d7000a3d647ca803504ee0b0491b8066801f000c0028f59001e3e84140802e801f003c7d2805d00224a0a017c00f1f4a01747d5800301ae00147ac8011019612f47d688fd2ab5003e02e800301ae0c4c0028f5900a200447d587470196128400782551f421c2c7d684c909863ea47d1824100f229247ce400f9f56003c2188fa0801f19c425080051eb2000c3a380110e163eb426484c31f523e8c8f191e9121a56244e88609040e3e4a001cf9b1f5600147ac8011000619c4ac7800f1f2e017411e8f95005e3e8433a8fad00a60222017c0051eb208fc09e400f8006004433b867b1f5a3e841858e7c8007000c0028f59001e016c7c7815d139d003e001805d00b638bc001805d000a3d647cb805b1f1e05741b089c0800700147ac8287001e3eb40028f59002201c40018f970d3a0c0c017926b01963e6403491c51f3a22348dd892d107e49040838f8f02be07541b188db0541000e03880051eb200340089261094210c47d080a51f4a12dc25d85851f463ea40538f950146051c00140a7800a3d6403c830900223bdc1268241105e03543c040a581b2028c7ca4071800a3d6400880711f2e08f41848f95014a028c7d08995047e3e92052c0051eb200340088ef7000604e49d3814902e21f1c7d38f9d0a9e03dc8cb8256814700147ac803526823e8c25b808987223e92038c00f1f5a00147ac8011060600bc93580cb1f3201a48e28f9d111a46ec496883f00e23e8425990ce80e300147ac924100ce00dc0838f9f087a057a017c303000a3d6400880c9094200bc8678fa1132a3e943a08385041a3e52017c0051eb200340088003020623bc8d592d9028d003e0028f590022014c1858fa50196036426384c31f4218547d14005802201640178fad0112003c0028f9b0616029c38e80ca800b003c044867101463e840178fad1f5601640068011000a3e9425e844901963e7c188830f07a23e5c7cc8f9d089a09b48e28fa7112247544788f8f0212109a002c00f011219c40518fa1005e3eb47d58059002212943a380050622032c26181331f4624341ea94e8801f3eac0758f9b05063eac0758f9b01da3e943a380a31f4212940388f93001e3e3c0e982852b11003e04480ed1f4a03ac7cd80cd0ce2028c7d08fab00e23e4c2cd81c9094a015c05288e71276003c21240a58e8e47c2044c0a31f423eac0388f93014a3e5c33d8089017602f406680eb01da15847cd8fa5053e0bd425281d320524e6a044c0a31f423eac0528f970cf600bc7d680711f2601640088089000a3e6c029830b04b23e940658fa3094a13241ea8fa9084a45044e840059f2e028c0178fad1f560164008826d016a032c25e80051f4902d67d5826d01463e8433d802f1f5a01c47c9830f1f323e748e29167137d02260518fa11f5602947cb867b01121cfc0538f9b04da30c2053c02f1f5a02241858336814b028c7d0802f1f5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0476f42b78df61bf476b42a199ba38b214fcedd1dc61be4770429d8f8615a2143c63d0e021a0a142c601050a1fec3f88678850b16ac3c3881884ff2e2423680cb04f317f488d42738f820da2137c6470c960af2136c2ef05ca0edc928426789da166212ac46b2886144c093804b008e27ea120ce690b022d2a11fc6fb1772527a11ec6dd0dae0c3c39d423b92da1d2211cd46b0ec508ce3158c650c5d081e0778206845f15a407e856284530cf41d4834e843f16ec1684215836e127a108c6e325e1083e28b913684031f8419f897883f317ec285939483eb183c5d941e1845624fc45a8a1f0cbd075e01787892709075637b938682771e542db857f022604ec3ca85b7022622da09dc77b288100de2b88036827304ec09c41d38aa64eea0e8c10f02262f020e7c0a90ca245ec00e8124839b2ddc1d58bae81f31e4c07c41c9803a009c09341c58176346a0e1caa50386044408a8aec83872cdc0878d14837b1f8411941b98df63bea0ccc28904ad06563de8814832706fc02381bc82fb0a6c5ef417592fe1dc432e416d820239fa0afc6c128a20e620add1ff13a5055e410858a82a750fc952414f808e37020a3c825279504fe3df881d102504f66ab8d4f12ea352209dc271157104e655c826f04c63de209bc5ef223504ce3728f88821300ac15a82bb061e1932083c6750a9504162be833882071b9c15683b705d903ee266874881ef1bac412912a81eb1bb43c140db8e2a204a06cc81d064a1fda06bca1113cd035638c92e2819b19bc060c7fd06a502de1f8865c816b18fc66c40b388663992058c76f0ed616fca2040af8b7e0444a2040ab8c0a4142054c029003e0492053ccc51962133464c4089a9a602242c085831cbd02965a7946c801b00347f08fcb05823f62044d4d301123a62051c4e104110226a69857f1ccd01e603c8b53167a15c45a4407980f22d0459940798afa066203bc78706d501d6062825680e33bf47808cd480d73da47ae406987da198a032c3bb022e0d4a031c5c700bf1e7492c405b880e3b1a028c29b067e0f0c1d58398806f13e41f885bd0a4100be23592f48043048c1a9401597d216fc2dd8e7280271bcc84c40118f0a0da2007caf516460f0c583400d801a435416490a2801b0b3c162909a80170c2c3a98334800f171c24f40058e661cec26186dc80071b9499c4001800e3e3c24c8001118a3e7400180f31f4a08bc0038f8f000a3d640058f9302ae000405980af019a0c144378fad00c620fc07d90208017000400180ef118900060038f8f000603340028f59000202c400a800b001a5032005c001000a004c00180f51f26002c7d080071f1e02ec7ac800f00d613bc06d80651f59003e7ca80071f1e00147ac815700263e6c00180cd2792211c4588229108e22c40098f9b002200040058fa122523eb40078faa802b004cad18f9a8027000405880071f1e000c06680051eb203cc7d2800d801a5692008c0010162001c7c78003019a02f405d80051eb20d5c0088f97002603bc7c98157020a223a009c00106ae00447cb8013094e3ea4265800b1f4202c40038f8f0006033405b80051eb23e6c07a826b2ae2223c2a8815e8027001c7c78003000a3d647d2940d01e63e4c4c78f9a80230d5c0058fa10162001c7c78003019a00147ac8f95001a3e94a0680f31f263e6c0ab82772392030445882151f5600447d692b5004202ac7d44011800600347d280f31f3650347c9800f8e86073a006c00b1f4200147ac84a709523ea47d686910401002e0038f8f0006001425284b309623e94a068fad00423ea2000c0071f1e000c06680051eb23e740ea800d1f3603bc7c9815700023e5c35b90ca8003001c7c780051eb2000c0068f9b01de3e4c0ab80011f3a03347ca8035001e4704031800b1101003e0028f591f2a00d400180071f1e03bc7c9815701e63e940ea80cd00a2097c9d58f992b26210c387400d800a3d6493f80051eb221bc0038f8f1f3a07540028f5900a2000c06691dd1f2a3e740028f59000e3e3c0ae80051eb2002c0038f8f03aa000c066835f002500067ce800f1f2e00540068f9f00f23e8c0018f9500ea3e44005800106ae001c7c781d5019a00147ac80111f36004c0af802f107e217421e8fa120de169c7d4402f800a3d6413b8003019a019a009c13723624f22008c0071f1e000c0028f5901de004c7c9824d02ae09ec4de400d802a002c0008357000e3e3c0ea8003019a00147ac800d1f3603bc7c98157286e48ca006c01500ea3e440058357000e3e3c0ea8003000a3d640068011005e50347c98157026e485c432818d11b2075a017c357000e3e3c0028f59005e21740ae8136805f00147ac883f050200da00ac357000e3e3c0ea8003019a00147ac8051127623ac43c91cf002a001c7c781d5000603340028f5900a200340088fa5281a03cc7c98f9b249245ac7c8959923f100560038f8f03aa00147ac8357002a476c7cd4015800600147ac80071f1e0d5c07780131f260934449400f800e08c41b34007800600147ac800701de3e4c0b5802f1f2e00147ac826f005e3e5c00791bb002a0d5c7ca95131f3900be0028f590006001c00a8013049a3e5413d8ac4802b00440068146801f000c00380f31f4a03bc7c9802f001e3e9c2a98fa90c2621e406680051eb205acad681f8801f000c0028f59107e) (q (ReplayFast.packedGroup 6 0x1e2c3c1c5130a2200b23c0cd511c2e0de4617477d96d22e8c1bc8bce87cf0f9c8ff47698de6028a3a7cc1b18420f0c61c47459c2a38a43588c348e8703f490781488e7309eca8047198c6a077c315421d843a08f2388c7fd0fde0e7c79788128e1f33b41d88bbe8e1b2c7c1c08cfa8e171f743f08dd48e133abc74f85db1da51c16373864f05561b6237fd11d0db11b460ae81551ec51af67fa81671ecd1aee03782948d6f2aa475d46b583420da2349c7f3270e1d6c079921c88eb11d435f468f8f364baa343cd3b26a22f7a308c00909410d861b094808c1f1844841860f17fd1a161b0903e8cff0164021944a8c2318445ff4679830a17f49ec4045808a106a2b3c50b0acd19de7a285bf0b7a2f72339c6730cee2c0c2b98afa8cef15d42c08d788ce72be46b4857b1ae519362828513024d18ce76e8ee30d423b5215bc5c30bd616ba14fc2b7053d12ae255926d25a118a641285cd09ce1d8c24d80e50c39188640e93248c3f1bc4337929d291911462de83f108a202da30ec49b2496125230ac0a903ed180e499861884531fcc3fe82288bf30aac32792128be71f042f3c5ed2a491796155821a800711ac00141258a1204922aed41f0f1229aa2aac2ab0c9e086a114c3292a6e08a43ad454f8f2206f22a1c7911dd108a61df87f30ffa19bc9df929d045113f6266874e845b220c11644fb805a193c4fc43898fe61ff43b1426d865229143ad929d2a6e4efc114c48704d9043e2f9955c815b02b4ab08beb021e347210ec729267107c65d78bd107862e8a0f5c50327bd005e00b858d0fe61ffc00b83bf21a617a498e862b0c5e503c0e29356827b161c2a09460802f005c3e385e4802f005c2a785e10776425200bc7ff0a16180c2d6854f076e0efc1dd813d002e1f742eb83a71c1a2f3c67e85bb0f2a258c49a81eb0ade465459041eb99fa1e543ee83a7179e16ec4b189a50bae142c0f591df12f61ea46ac8e1f0aaa15740e341eb8c3e42f200bc7ff0a1616b42eb854f077e0eec15f80171c1a37cc2bf8b20802f0e9c8a58a1d0fba00544bf891722fa258c4d289351c1a2f3c67e8a6714c6558c6f994730c3246540f89441045202c429481eb09fa13ec8ef8807007e0f0c1e2870d2712005c460821d071104f63ee87ff0a16180c2d685fd0bf2175c1df83bb0fe61ff41d3878f0f42185409e859b12c625fc49a89a522fa245c80d86f70bce10ac30c854326be132c3ac8df119f62f3408a852904520fb432d866f1c29179e09e86150b0615f458945618b062c1a2a1c78f074e1f741df83b7175e16ec4b189a520361bdc51c87a108564d7c2b08d9a827b185430183bf077618742b7858315c604f497388ba827b142c3ff8533254a0fb41dd83bf0bc216b42a185150f1e1f742fe85f90bae116c1d3896313320dd44d2890320361bdc30f85e70ac204f230fc5550aba4ea230ec6150f421e3c3ee87ff0a16180c2d685fd0bf2175c1df83bb074e18745c68a170b76258c21589a526be406c67d86f70ac1187630a87ff0a16180c2d683bf07022ac43d0878f0fba175c3f987fd074e16ec4b1842b126a26949af86192036132c37b8759163d18561dd86059e4233ca301c5e5077e0edc2c541c78ff2071a2f3c54f07764b9c77f45e58a9e0eec4f745618fe61ff42b045e18fe617ec3df88148b4f1e4c3ca8cee831745fc0c5459b8ed216fc69c458ba64e0daa2c2c873171915ae61a8cfb06fa2c7a2b0d2650eb5157e99393a88ab71f1c3f985fb102915662f480328aaf142c2fd95290f7e4c9c2b341c7838e0db2092c093024915569db850b0f8e15a407e83d887a70f4c7044551a96e16aa2a7c7f30fa5152667a8b1906fa30ba2a3c553264e4f622a2d0251c31150e30e8f5e8a83434c2f482a28a2f33d469e8e168a1f2ff42d844e98f4e1e846bd42f18b8a0bc2143c7a9050d0dc61b88e9c89ab1eac52144d38f36547a268c4672779133e3d18684898b077c92d44bb8b863caa213c027084d12e63779048896f164c9e844238fba108a255c4ab14a912d625292e480c71bcc03140db903a036a0ccc309033100861dd802087cb0afc1f2400b81e6002a258c6eb260512be261906a895b098c91a44a980ba4cd2253c8031fa1107e3e5841e894317149bb44998f7e180a249c6e127c5122e2819406890f039c24944858f8e532223dc3bd21ed11ce3c9877c88c3464489e43238dda0c8a22fc82b200d0b0e3ef82c2858f1f74163445d8b761212215c78f1715109e00d912c884b1f7c27444238f2a3d32210c79d2945107e3d08ff087f716e49a743f98b8e31821f0c81d19410f66092812900964a221eac5cd0dde13846614033904a00ca1e9cb1d03de2f2a1e7c5b907e215f4a1e43cd89ee1e247298520879717ec2e2952b135e4dda1c8c5b90c3d0e2e18984cb0e9d0e1631c80370d4236ac05b43658462490a1b1c5db24f50cce376930e835f17542d881af29ed0c963749462863f1e64a34431d8f461a8c19c431b8bfe4bf211dc6fd04750c6619c87cf0ee252ba186c4f1060b1164967845680ef13dc4ef807686070efc51842ff84a2086a17ec79328810bee31b865c85f3173495b42f589921ce2132c5bd04c902be3c980ae85e7044441d42f1a512122c9bb423384664f7a16bc17321a50b461f884f9022229e2162c65f117208a215bc2b71db2) (ReplayFast.packedGroup 6 0x1c4c24989290f1612a443e859f03761f4c0d083bb06a61d5417a432f943e1d1427180c10f8a0cbc6a082510f3a0dac3e9916f003e16a41a887ff0b5d0cbe50f874509e2138c02f87cb0182166410c864b065e004434586890a8e23f421b8a3306a1189e3fe8fd48a8f006c94d91b908a910de1dd8353008e0c8a197c7c52a7e1d5c5cf84a885eb011c17741bb8dc24bb40c38693074103063a282190f8a10cc54780c10376032405e84df086e1c743bf82f5270e1d743258d35142e23f419794fb0eb21fc42a3808f064506ee6a08745143e06ec344850d8f3a461a0ddc43304a626cc3c49051019613c49c383508183457c899405f8f8a1d142868a39143e1e7402f8d410d1217bc3fa405f943e1d142768a3d0e8a08642868a39143e06ec060915f104a1c7438f84ed12061e743898627117e017c8c1899f0a22144c23893550b5d238600f88e081831d142868a39143e1c7438f84ed0f8a030451eca25072b1ffc1a840c189da20941b783950ea203043b1475786de45bca9841bb8e3e1c7427681bb0c5a28f43ab95471c5d28f627681bb08ae1f448dc4a398e8a13b451ad38706a2287a3fac87906d5143627684330b1a115c22787f50fa22674022929b0a1914d63c4864913ee14d246cc82511b2032c92f875c93ef048c4fb481186d2230c4084a338ffa1a4a50fc2192265285e3c4868b0ad9283e41286eb19552836a00853483772094a8e84f30376314a4cec8250dd6139c019823913391d6e3fd87f10eb527463ae8449051d200e1948802848309042b9857b167d1dfe38e84310d391cc63988e9b0b062d2a398c5771ed51cbe22d84a085eb1b8425f40b38d463872055c9cf0f12093421980b30efe0bd4915872f0e6202ac47c80cb00da1f44079828e8e8b274435186ad0e8a3872505d3a108a51d164e882190e89265e3f08996940f281c74b857b16a1281e2c18577168d0bd621987c7049a3d3c4e780b31ef6191c9158d35005a0bd40368a0586160a3a4fec5e91acd27de08d802c93eb13e4057462f8b8618d431785ef11a927ce3c4869693e316e42db8e3093d70a5c05f49e7a2be3ed24efc7dd0fbe3b3a4e9c5d727dd274670a86b3185e08644e8472f88621cbc73249d19c2a1a9c70849cf849a324a4e5d4ad0b7e2fd24e4c16d140d270e3fd85328a1b143447c49c1930a25646b181b8937f03fc09349bd87da042c9f449a3aa1e1d22179c58105e5267e37591fa8467140c2e5823283d7161c0f54233a8c2161c11945678bd2159a4cec82509ce173431a4997875649f24c8c0950baa06fa4c7c6eb2001013e14d804e93130a6c0dc4977904e4002394d0d30bd24c9c2b347278e4e1ca406544bf8e4e534425f93388c2b18546574975a85a0aea038c07f00e125b629693c692cb0a6c77d49559fee204a4a9c93d12ae3bea49dc50311f10a8e2e5881f0a0a4edc9c185ed054524c65c194ce83ef07dc287492f86420c9c065492d817a031c0ff47118f821c42493c46b1ced0e2e1c58760915f0efc4574911a2de038a487c2450059215614688550521243637988ac921707241a9409d81ca027202cc05914a50d6602c83588fa701643e9478380b21e0a044c059011113ee02c84fa8c3f016430f427f80b209fa11cc0590471242602c8c6a82db01640b6490380b252d247ec0591f0d23e602c8fb082b701640ad40d580b2035247bc05923a51d7e02c875e91eb01649bd409b80b2026a21ac05908691fd602c87f491e701649ab48f180b2493a477c0592475035e02c80d688f7016423d48ed80b24562475c059213d136602c84d891d3016474a48e580b25432471c0592919238602c928691bf0164a0c48dd80b2499246dc05926dd236602c934c91af01648aa40cb80b2032a46ac059224900b602c802c91a7016488f40f78f3a03da462c3a1118745bc1b548c189f215cc69248bb8bda4e5238ac71502661e1406d48b98f3a0ef49e542c584560b1245bd3170b5d1bd62de83f1079e1db43b786f50cb922d61328cde9167042c1aa48b18b0202ba457c6f3012a0bb2456c83926261d2a454c7f306a1226637b80728dbf191c39286de912b1324953453f80b21e0c29f802c91271e2c448c0592565223e2f693fe8c431b84310488d826a3cc2444c5ed103e18ba442c6e71001220e32387250db21fbca5448818dd60822077c0ef060e0cda43fc825110921f61288fc490f703f40a44879a1f205221b0c361205640b241dc76b0ee620ea439c4f905f91a3e375868e90df13e4100486d89f21532435c701009d219e2e293ac90cb0fb49444863877e025437982ee90a316fc428405d904a017a02cc05d00b20a4409c89f080bf1bb402f485f86be0d74819485d8b964d9a342c685218d216637c874890a704cc3c4939490a315cc7f9427784ee3df2425c6390d421972424c505276503de1da80f6908f172ca8c484580963402421c79117e520ce2dd8338905f1b5c36e830f279920b60ec8ec28ccf10342ca91810fde1fc49ea44758df211d43a443f78f0a1e1c2ca8666832316fc088819087a34f0c7e74179a112185c889403b88fe00ec1e8817911c20fda415c7a50f42380a259c6af186d10a6259842890331e443c98e7a89d31e9427448038dda27923a2c7cb0d5a1d123fcc5930b9614ea044cd2b283901e604480788fef015c25991ea8fa7))) (q (ReplayFast.packedGroup 6 0xdc19981071f6a1bac41290008667041c3a280370b42200c19985398f9638646f58bc719063f7458c8df90fba0ecc4fa4333820e1d1401b85a1100616344ce81a285af3eec477862a83471e3c70c8deb178e320c58c8ddd0fba16fc08883b300fe1fac43b82d70345041e01081070d461a5458d428f8b9e13b44129474842b16f45ec41078d461d1401b85a1100600847108ded179232143ee83b3020e37ec2b989f51635041e01086a30e8a00dc2d08803190a0ecc2df858d133a2c6c6ef858102220fc407c4039904a283c37584e7007218a201bc0371c0a008401b86a31c0d00de2c58745020e1d542d08021006e4394361828f1f6a1a8c70d881d0666174c3c78cf7190a365c6fd83a9067a1e9434985b91bbe141427186eb080e1a3c10a85388d2718ec3ef948702c50a3e2e995530932140c2c48b7b121228341ff88eb048a0a3c4e8806f11e100de01b858b0e8a041c3aa80211c2237ac70987a30afa16dc3ef863d0fea1b0c6fc8d9509f21a4c1d483ab19ea53f464146938f1e264c17e896702164fcc67a438999060d1e1d58d94806f162c3a281070eaa168401086a307121a4c6f68e1b1bf616dc3ef863b0f4a13e43e88ddf006e0fc416e891908e60e9c4a19045068e21723e8ce1b0fbe2074a8486eb28e21bdc80086c3190a34cc1f28eac8d1716dc2dc8e3287131d142d081070932008435187550fa21f04aa98909071237b470d8ddf0afa16dc58d887d0d1633dca7e915f0eb732141d58d968d1720741d78c850dda1a2c749875a90fb0fc43ef80f9022621761a88cf68ebf138c37585d11a2e101ca38832ba7420caa390c6f71669162e42e875f020e1d142d087551a7a33d4a7e94450e42162a42ec75f1c0a1d7c5e38745020e1d543af94ad1bd6384c2be87df10ba37e427c820519ea53f4a2281cd015e2c62102c3b1040921763af87f58e8a041c3e085a12aa61264484838916320e041a88cf48fa31bac06c881d2aa6126448480cb09d61d8a3afc0210d46381c3af81068eff160c2bb8b448b171f042e284310b160fa2390c81d09c6542437585d1080e275424f872110ce4814484475f8d461f043a2881d00421e3c58d8bc90b0607bc1c08cf729fa51140e68d970fc24dc42eb881487131ff41c480d90eb713c43af47558f82036a349c5770afa398a083c6931c0a1a4c70c875b020d0bd61948a02820f041c3498b191b2a0bd46fc87550eaf34f48728cf48eab160c6ca87dd0f1e2f1c2dd83ad03de26c217ac2f50ba63d440908fb485eb4b9c6ee85b90b12140c58c85830f1e080c5e3838103de33d4a7e8c8300fe0bd2083c6931c0a1a4c70c86930eae39843aa87dd0f1e2c646f58df9070216dc2ed84f919ea53f40838c831b2a0eac3bf8bc7077a34944bf477f832246248ca410789f2176c2db87a325320ed408588c10d92269c48984d5123e041a3abc7570eb71a4c4f347578d261fb43498e050d2638643c78b19070233d49828d9529fa320c1d58deb0b6e2c643ee8bc703de1d5c2eb94728eaf4ea499389db06a11d5634980211c211c7e1ff88ea8d2700843518b1b0d261a8c010838122be33da349c6a30042381c35180210d2638843ee86a300421e3c58d8d970b061c7c6fd85db070233dca7e90e51792073410f471f9636160c3c7858925ce140c6ef85b9070233dca7e90e5190a080c5e4807f03de0bd69ad8fc309960bd404f46938d4600840528e210d261f7435180210f1e2c6c6cb8dfb1bda0e042db84f919ee53f464283ab13620594a2046938d46008458d8d971bda1a4c5e4869587024c1467b46938b6e1f7435180210f1e07bc08883ad28e61fac07c85d710ee0fc40cf8ddf02e65082345c6ed11ba1d8a2d0c0210b4238443558c2e839b07341d683b318e9168635186b11861167e69b838116c1154e2e08e30898329a4260853a8a8f16f473542798a1609e229dc5050b8a14de28780ff0b6114d6469878a892702e472344478dc21c4c3ac405f888e4eda010c05f0f8a10c450f805f0c9619244fb874500423504344938706a51106412885c8043017c3e2802108631e6c282878a8043008434480108043287c02f87c5086209440108441088e1a543c4864913ee124c29c40218e8a1f1402f8a1f0862094410c80210d2a1436324853513ee124e3ff835280431f14218825303760944216843b0d1627dc1b6853b004245b43ad44318d2e1a743c4864b0c9227dc218443796de1ac45fa42f5881e0bd422c4431951210ec29b436d8f36234c9fd432f881e1164021853a85eb010c29b41bb89be13c406540c1a612269202fc2190e8a017c26f871d270e0d44899405f80be1f2c1b685990376094410c87c50e8a030417a90630f3a0cba060c1bb04a603043e2874509e2032c0f2836a86db08641b6850d22650db61b681bb0e8a1a2451a436d8376094c3e2874509e2032c0a2836a8377030402f874503764664802860683771d143e284330d3a480c38f85fd019613c41b684330286154c3e888fc8183017c10c87c50e8a1f2c06085990376137c38e84310efe0bd434a41bb80be1f2c06085990e8a08643e281bb143e1e746a0825105ea0cbe19795470fa21f4a197c79d0f8a1d1434a9387085a0d4c827867f005a012c22c42f58d161a2422b87d10b421d720ddc2190f8a1d142788a1f0f3a0cbc37086471fbe) (q (ReplayFast.packedGroup 6 0x264c4cc88c711461dec53882d506f629ce58e8ad714cb014458342d59aa20b54634477b8f1e425c4cc88a30a8a408c007837b05ab350c6aa863b05362aac16a845b00fe345c6a440af8042457c84b87cd0f1e299453880af06f62c4c58b8b1d15ae51ec58340af9a86352c57a8d5518d250c43bd80ae94e3367c6ad8c8d15ba389a532c78f0042457c84b899911460c4c3e685452046003c1bd8d431a96355408882d30cb603e252ecd8f00a237ba52dcd8d00a23782472c79d09da164c42385cb276e1d74197929f0d1b046c22b84590d1a14bc4724a57838a460a4e5cba50b722ea2003c4e30dd6001a4d3c9a71aba17045d349a78b7e16f45d2499d934e16fc4ce4857a95a272c73548139026550c61f431590ae0ca418a4a558fc21f7c6e44a538f4a1e9c6bb426d86f62c6a119c5e9046503963768329045219bc13682ef103a0392136c6ed04d901962e1878500c91cbe2eb872e8c2b14ec9db44818c2a1202286c4d30c961432528cd5706f62c7a49dc79b1275293e2eb861094930dec60d46158312185250bc0211209279e6418e130536365230ac5cb0a0a29a42d885eb0c290be63cc86ef05f1217664483ab1b3508162df82048a431dcc29048138b7e16dc5b745f5876630422a8c825133d13ce47e8696808333cc2dc8cec8043008402084db881a033452c8c950be901060109537008200841a887fd06aa4c1489f804b024e03fc9b287890ffe4fc49c5436d925a18b2032c7890bda154444740418042019426d804109e60db42faca1713cd13d60a0836a884f02f419a40e38cd2190c21380d6808317d41b684db00ca1f0440980210cde19a426d8a11149217d442e87cb00f216641b680650f824884008916f049253644aa87f10fe6038c10193f109ea0a5417380412aa913d694784f524c6538a27ac0bd01e613d2524c02100ca136c1b685f50f822924409c7ef12aa204c1249300949319a43379521244117d603280210dd239d426d881d0f82205498a94972442079447844f3903e0d1c3e087230bea13cc0654405880a52ea26dca4909b5292e8278126949300849b491328e370ea461044db8e36136a51fc56f08a91c8656286ab16351c6e03280210e3639d4391872090bb019442e89db8ab60d4242ec9db10ba28fc4f34a4792120c940654a438fc21f7c6cc4a3f80ca1f0401087990c7e10cc54c94ef04a2238c64a4a398286035a4edc9db10ba285e1c08b1b0d4e2c7a4edc0210c7e273c78649d1a92e032a279c90909e64efa391c723262923762fd932880cb008446e8a1713a21034066821913b60192519c40d146501960108a17081a03340324a3591a614ca519c59311d526862dc89a109a9288637794b90232035a0a7c40d029d285e01095370042285c1aa835126ca1ff43ff80d727e203fc1f44a1793a228843538a1719ed2886010806506aa4c141a893650ffa44fc0258127143f03f4910406580ca33ec4e8c38113a2285c3538b1a942f086446e4a03aa6e16344fe85678f8e1bbc06b81430acd27f698e89af13f9279e67d89db8d4e33da345c68b1c8616f473649d180ca3bba4e1c9c31ce216e471b49c38b6e334a359c63f139d136e26d86b2816b02d43e949a7987617045b6499d8b7a2daa46ec06506da136c46e48eb8cd619bc3c489c291bb01941b686b38d6630d2066c66b019a2306321864513ed2146a5d94b902931e141b580fd0292031439046b38d4e30c22fbc7df18b113d62cc830489b71acc3558e1c890f02ec06484f486db1f141b480210f8a18fc3cc836d082217da1b6cc950041027e31f841906d9019601086e9013e4f4c243861f0036136c032900f07764ba226dc09f090e200c89944878042027c37484db01ae088ca9b86e900522794196887f09da209472680c7098613241ea8427090d1a567818cee890f07fc2e18630831f163464d409f8042296404f414f8b8a2dea04fc0212a6e008437480d700524fc42138695029e00849f886e9013e19bc194933304520bbc072c48701c9027e3e680210dd2035c9f8809f0cd254dc1a883550f121ffc07f938a813f217401086e901ae4fc400d809f05c204a43e5859904062f5484a85850fba063c0b98a4507da2304677878f12fe245c07c885102222b9a460c381153d22e606b887d82864ea20a7c0212a6e053a191d43b21921b620a7d13322be44cc01086e90cde104423d93f123e61a5426d900f07760c8c0a780e489b7008434a91330dd219bc20891f30cd2136c910485d8e8a00823fac029084d1d1637487450cd2050c91047d182860daa3abc257219228823a2c6e90cde47cc47147218c8a095c00840e5a4c60394725469584460082349cda30aee3692029c0531ed917de12887d2801332bc00444eb87062da226dc8f501fa0d4c00890c914650fe61fc8606806f13ac26d80ca804300dc2f980208b4345ec82743478f8217dc40a4107941e1bac39086288043041c0108757068d00860838021068e4394351858b96360e0467b4347820e00dc2d080210e8a0cce2e5882509da211c2c98719125a2424147c4ed108e27943ae81c52a05041e3a28037104a16840108803020e0ccc2e7828f0b160d1a315c71701aa17bc48143478f961e3c70c8e111bd6320c7ee8ddd1bf21f742de84f91f6a4fcc1de88b902162304709944112b62dd41a3458b8e8a) (ReplayFast.packedGroup 6 0x123a563cb910671278e3c0800914862b1c565856f13c52b2e3c78963130a00243e7876f0f4e352ca20810b159317841a94ac78f1e258c4c287cb00f22e443e74aa58f1e25fc4a08963130a1f3c3b6876f0f4e2a946a580b728822bdc0888ba4954b1e9c3b78d6d15fe22c45d54781a1ca457c3c04a8d84061f7c1e98f488f031e0454688a50ff21e1c3c485090a0e048c552802c951b2ab43258247151a086a556c40f07fe27dc46993c08f0308640048a430f0218545c883390b6a2404203886709a2048c08d89f7155723f454b478184321e02552c247043644d434b47818f02192c54b47818ade21942b78aa50f02185454447818f1e2aac3c08c4d1afa160c5804aab8f1e0dec4808c4d16392a963eb805b0a0e27da54fcc17075e304254cc3a91b2d28a65148cf6952f091c146829104360c1c0378334951f1b0c8134a8da26a462c9b5869c94af3bc467a49dd8b1a277250bcf1719f5002650b802114ae00243538d5326d2008400486ad14ae3542544cb4316990cce2e9833294af002452b86ad05c529e635386ad1c2129de2be8d2e94af285c00486a726d209b2351ced30d463b6a1b6c5290a4a16f427c8e3e819b103406640b381663852178c5e9263a0bc41b68470801300240108d5706f6002458f46158a06162452b87c308661ffc11783528977164c94493d10a0a12ec30a83ff08e129d61bd8d5687bb37ac2df8bc6808b4a6c0c7858d0f8610cc1ee80448a7314e42be858315f129ce3ef80f894e31f7c4394a658bf64b549ec44db89b616dc2df8bf689b739b42dd8be2842b136ca8382148bef1f742fb4a5388661f0c96a94cc949b29345f385bb1ce129362db85bf17f5291e67b83b1179119d68798f8b220242b47f390f5006a19d45264a3d8f0e1e245ed4a1b93ee0d4a0f3c20303cd27c634e8a890d2e10ec7e9496186522582004ca1729fa002221ac43308690f761ee856281eb0efc04780f492c31bb450d447ba8524fc407243cd830e50442d7432f89c60cba149d4fd1209096e12d8292864b035c00d847b1209036619683248013002453886e907c220741e680d9148e002453886e907c24fc406b802908e2144c30081850b6504fe40e941511e204fa451ceeb1c09154e45185528f9b1dbc3d387a318da358416e8d7e8a8f1e8c5294491892211ea29ccafd0b0235aa004ca7100121ba407193f114e10cce0908f50834727c42a38e40815f1a8c8454009815e002441284ed03461ba443f8e4d0992031c8718a1703fe28f2147d16310fd068e0578a65001202bc0d18333108e24b40e29183051d068e05780090072068c7a387cc834729cc35181a30a711f3605787cd00421e3c8af89610d460b8c2a294331b011f3605787cc8aa7154c5f044dbaa0e2f8a004c00909b629c60578a49804225843518f3a92c300841368d5290eb438c79647cd804229da195c6eb09c64b9c2e884070656345a390d3a110e90f3605783cc8beb27dc94c43cd804229c43558a490e4100263e68008854317d45b440098f962584010800922be0a82004c9610012457c170400994f22f543ee87cb12c202bc010878f22be3bfc53a896312fe264c35189a5122e255c66786e901ae0f3401480091eaa2dd415287ff0bae16aa53cc96127e202bc010915f14ef333c3518a759aa60dd467b4a7397920ecc6424a7198620de46a949618042123c4b08bd5212e00840578a7107fa073405780210f1e42ac6aa8c69289a350a538cbd5039a425c3c787eb11a2258c4d28bef211620248558d3327fa365a4b0c0af27e22584532ce190d4638824b0d3f10b3600840e69097015e2fbc3c78963134a2584351854510121c0470949618042425c057908b00421e3c0e689630dd6138c4b087f306a2241252ec12f06a5295e3e184330b12140c1178f5093e732ec68885bd1a05269e4d38b22939729cc57a49a786f626766a585bd1a91239688a8c8c91b31b0c1fe4897848e536a3becd4f0b7216dc6ae468d9c1e16dc6fa44418d3a26bc22040af815e4c1450b448f87fa356a220c5ab0f0e27ca21bcd43075631a21fec37b162e2c745918b0715ae51ec589432f87fa10b422940af942e1e7405785b5086e1df424784ed104a11042c98847276e482c197871903fe24b446c806f0d19123e0578a170b6a1df424789008f03272c2dd85c11abd1df605780210ef71ac41bd8ab10b7e2c4a358cba30b7e352a21bc0af0b6a285c3bd8a83091e10dc4238a5711c910de44b86b1086e16ec2dc8b6a886f225c35884370b8230f2247c79d0dd6138c203849f106a114c28288670246025c988848e8ef702bc010877d14f61dea3bec0af00421f2c3be87810b7e1ac461448a38b7e16f45eb477b934e0de44ce40af8446466405742d586f62e8a057ca1705aa02bc50b80210f1e2f2c5bb8ba317a21f7c4c988c700a2457c5d740af942e0b5450b915f015d041e52e8c7c815f425c05784ed00421e3c083837b16460dec3c78993118e29ca083c9991146264c4ab8d431aa23554634863b0536041ca248d490dee01fca32875c85ab457c0e6429d88660e848ae829d0b4a1592057ca1722be073484b80af0f9a00843c78993118e255c16a837b163a2b5c5328b2285ab350c6a78d511aaa31a431d829b0d821bdc3ae84cb26b62bd2057ca1722be07340108a1722be425c189878f015e)))) (q (q (ReplayFast.packedGroup 6 0x15e00487a7064a1f3c4c288c904da064429e890500664394381875b11b2182434c88b11066262c41c894d130a25643d380090c7a1be478f8687046e216434086830e964dd447280df0946015c5c9882d13ad22c66448e2b00a2366a3add2f912b21f7c3d380090d861d6c42e88b1020a3204703817d1b2522c63ef8009020a382a42ecc7d1be237b40be8d8e8eb721743ad8f1f08b64382419ce212116275a192c26d0dd20c92339cad707023172136c2e300121e9c41987cf130a09b414988b10fbe064412f899f15f2313c3398bcc95f31f7c57c426d85261b0c419890500660dec1368a5115ae2c1c435c29b0d0d20ce4358293116206440048832951b209443a858d09da3eec38c81fe90671454419837b0ef626742158b2290671f7c3d3837b15ee267497c883290d70b8c4588293120a00cc54687a70d860dec1368ad7160e2c8c007829b10d52a3657e82e30f4e00241bd8a8c95fb20744c74afb98f60eac6c646738ce62f4257cc009189e041497c8bc4951b22d458848b191622414a7e87df0f4e0644004837b05c6439457b899d106601a40f5483390662c5a44fd48f08ee21620c8c1911aaa06444d1486f86120972381c6f109210806374913e83232e4438180090f9e261448a8b91120a14d41008d4b15ea35340c8930515ed08063c7826d06f618f45898b1509f208048af8b068e072a342a380090f9e26144c38703120a03346aa890521ca2bdc3c787df21ca24fc6a8949f07da457c44f897f0b7655046a74703951a151c00487cf130e26143c7890506f609b458e863d0e06033417147038fbe4394558893f293e0fb48af886f160e25fc10085bb09ee229458b42378c7a1c0c11b4af785aa2ac2460ca6b118252e2576ceed1c092b9e54782e092cf1e544b346f58afa1bd209ec5c3027907861d781e09103139c4404739806a1ce2268c7df19f113162e384d081e303c42624347903e0d1a202c643080920663c7881895bb1f7ca2441758f2205d23b2c7dd22ad09562e3825481631d9405841058b6e04120adc79d02b506be3fe81ae84ff142c13f4acb8fbe3ab20a9c50b02a51aae37394a4870f098c1c342138d56084a563c3af18d12a36019890494b7209450449df824253d24d3cc7d0756363a019c033074e0d42481c9030af626724cfc37b133b2ac41d98ad692cb2e8c1d98c68920731fc1d98bc2913f350c1d68ba290df2ac41d68b068d3b38246f786c91bf914d6019800929fa457c34e82190a6a07343f48b910f9e261448a886f071218fc33583ed21ca227c1d58d8f1fe6364244fcc7d1fe631fa437cb910f9e261421b81cd0fd20e9c31d90e510de0eac6c7889f1b2121be3c78c7d18fe21bc63a489f89f2343234ecc870756366229ccc8707662f2a29ac7cb0a6a43947ee45358a6a0eb46da857b156114d6583857b1b2113a658e837b1aa91376379808d28a50c862e384dc857b0bbc17683210579130629d8471018e04bc260448f962e16dc58942d986420a3214ed2510d39090696081078096106a07bc7bd0a6903a69c7907c806753f49b482190065011655688a48067123c14e80e9008a03dc8cc803309d2090408386c31e8d090600487dd0fbe3efc4ef8241116a396a019c29d091e03a4019404581d2123c14e8825001200cc8cc804509ce283c4cf920b1fda1bdc38e83130a720b6441e85d712061dea16cc00909d23fb43e7898512b2386416c8d471b12259463942d98012139c7f68e1909d21f3c4c28959113e1e3c5468df5191a0fb428c8881096201ec22d82d91f9e19641008dd0808b425c08384e900123fb43e789851192269c022899c820f00247f68ac6808b041c2de8a5a80672094219858d09da113c22b804500de1bac2e680330e32235a074c48f053a172c412879d21ca164c27688470e3207fc0748f2d0a0a4c4422b4a8d801213a470c86631c4d296e52d8c7a8beb43942864539a12e0024563450d904a12ea14ec29d0a1a4c142cd43fda0a637d214ec7cb091e14341fe83b5053a1b0c0048a8d233214e214ec56f053a01e21fed19907f914368af848f0a1a16d4872890109a21bac20384e31a2e219c24f920b08c627dc902824710a914368af850d091e4664004878f212e2b2c2b78a891332158c4a18d5510ca527a286c48f0a1a46642fa8acb8012158c2158d5a8a1b15bc286448f8432123a552c0090671123e2478a5094ef382c2db8df08a6b23f429a48f98a1623e2532ce6f0b762f924e0cd551382354251ecebf0b6e3a2a2fac4d30c92192c2fa49e38ade18d403c448f8432123a4d1c37b1639123e982848e91630dec589478194ee2c4a339c7a70f9e262c41c898512b23c9431d89d70df63ef49fc83c3134514e63c78963130a526419c876f0f4e2c146ba88b11759123e8af848e89bb1ef4219850b14c9123e3c0877b0a72425c247878100121f2c26e84e10ac635544f184e90ce60ce24f1c0090f1e3d2c1f68ee91aa1158e3c790971326231c1bd89cb1645137629c9097091e1e0400487cb154a15bc7ee84330f86158c22784dd147a08bc1aa45638f8610cc022929b09ba28f42b14539891e1e0400487cb13c614e427085cd261a2e447ee833893c700243f0876b0ee61f7c5db8da905e62c2a29cc0090f962a9497c8fdc891f1e042cd89e307fb1e3c84b8963130a00241fe85392932) (q (ReplayFast.packedGroup 6 0x367a437c29510de0a42482cfb912092d0e0128e1e967737146c18ecd067e2cea5a0c7dd0fc23c1c5de8da100fe31e2187c6e525ea0c3c36b4b3da8f63b3259dcdc5286232e2309c61320f90b8e57e82e2966f3f74596ccb50ff62cb47dc93d71d4e30244fa8e88965b3aa474689f518191fee7558e9113ea303a351cfb9288d18ce35186328bc72d8c5868b6515be437c5b345b3a3be2c8a1b6cb2d06da2cea246c5ad0b661fec2468d3f0bc52bfe1018afe85a33a946038cbf1cae0b447424b3587662f3a4c0ca49130117f62fe81e696670b54585c1ef1c1920b6012801510592c0eab683fd0b022c0a582c7411c512c0e0e681f12ada02bc1fe85bf1603044455e4aff8f222bb479e488d84061f743f0938f1c0622346a34afd8d5a294257cc2030fba4e3c7a049b3886626cc563c00b08a52af641d869e808b234c02240af8a8a02bcab64aa591221c4c8324a918406009453f956d13bd20de41b8b6682bb05c481d815d1f1505c60b081711ecd29fe012884f105b2c34581833f14fd055e101814b25ee055c4168ba11c1929fe012800f15be2c345ac8b630f2250c2532d03902b241da416c84f0406408c85e882c943702ec12e49df93be05ac0ac8f6693bf407c0ae8f6e85bf1e4416f49d7a0aa2ac2171cb5905c62bfa4e5c0290b8a11bc28749c1818a02e419a42d585aa2f3a4d1c33528dd267e81f815920f9263e237853a920b258c4d293d7120a3af42ed8ea68d4f1bf475946a38d461a9c3568eca911f0ad44474987a3be1eb484749059f72477a11dc7a9047511a623492f491cb300c2d6457f96be3a0c2bf8eb691b311b4995482d981e20b472e83b300e121866628edf1ba63b046c58e8d28f63b8a269c86109a5231e3708762918318fc0a448b1a10e0564821449d8ba21272447c0050db10c3e18782b484ef224436c426b84ee3d947bb826b214109de85f8277212122260258a4a891b12342d4486b8052007c09343d187a2516a430c6490c96286a41bcabd1606515c586483385362b72416cb671d8a07bc60747cd96923a640f78bf08f03176c37e8f6088a31a8431c84508ef716344fe475b89da2094430871926151c6e9e889fc8e071f0444743db927e2564a4f8d231f9d0436282810d07b616c2183c863115e0c1c1e446b18f461e946fd469f81620ce234cc7a50aee0ce2314c7810b0616046f445f58e36305a2d0cac71991083e3c7820f0671158e2db8d4e8aa31f3419c453594ca16dc2df8bf8864b0c942de85b71c8913a64c28987127e05d2248c5c3111111d632e87770a4d10de2b988b4882f0fb40c84405973633ea1bacae706710c3619c830d1bae16e46f44087810e33ca186c78f12c604142de8dda85e316f464840e5a8520392149c29b1b2108ce05e830c821b14148978a68804b13a40868af5021a00942c08d4b046600942c1857b021a15bc6a68d4f03d64b9c1ff82f0846700942c0857b021a15bc6a68d4b13be2412086c23306f60434149802516261e04558899d0b7e1f2c0128fdd120a457c97c856284674c14482410d821a0334482410d86f60a4c0048b19021a08cc0f585f107da2c8ca4f893d06f20dd44638957158a2b8c4e58033076a2dd458d4233821a0a4c1bd8ad7004a15bc4828233243e14d45588b1b080a17049e88b10880b24142128a5122be17d2086c29306f62b5c012856f00122c5c2bb8b1525ce2c442dc810d15c6487c4ce88650a850f3e2dd85bf166501762e1805c804b0f3c57a83cf004a0e0c60d43cf804a08ca1c5d13901df218c07788ae866738c42668e6a83a329fc0e88b12863f047c08c88f4862b1e1ca92423386f2467202bc69f1522089462e402580ae00946aa41918716218a012c05700120c7c18a8025120a00cc3ef8965080a354c46087a30d620ce2012c19100ae0c7c01283150666241401987df1aae08cc21b8d53103e34ec4e08d5a8667064418f8025062a0ccc1e780570012241401984058f1e2e8c4b28d491aa652cc4c294a6879f1ba4508882509ce173420b86290aa2283c2028e51065a130c016867901950cce02b8315004a209418f87df0322241401982339aa225946a9831d04661ac218ac00900ae0c5448280330322005c19986f11aa6355c69d86f90d0e262c14b8839290a0b9a199c057062a241401981910012005c6a88d531aae18ec3d18d3b0df2198c4c2898b115a256441c86f308ea3522012c31f00ae0024149890500661f7c6a78ba312ca354c2dd8024863f015c0c8890500660ccc18f83cf0d3210de6348d571aa621ac6a143cf863e064448283330066015c12f8009057e4be483d898b130620e48908a2b145e355c2d08d5a863f0ccc2e78905077a209418f80570322241419988252692352c0198d530f46354400488b5131e3522199c90500661f7c02b800906660f3c36184371a9e352c6a987a302090f3e248833300ae241401980090e06355c6a987a30d0e0f3c14b88ae892324143ad86e909211d6e02b83150d8610dc199890500661f7c6a78d4b1aa635442db831c862b24140198314879f353c6a58d51079e3522199c905066606422d0c6fb1f7a275c5bf88370e91015e02b89a2864b38d42dc8e6e84db1684093405784da0a4c3d380570fbe267c3bd8aa484db0644136829300121e9c02b87df133e0c9419c44a3a71e421a192c5b52a21) (ReplayFast.packedGroup 6 0x8be08d8351009e103c1ff83b507761ff44ef806f13ee22444ca8459051a001488e86dc82eb457497b8a68815f02bcab6800f12021514274837b20f6160c6a7416d86a21ff488b842706a20ef43118025002a0ed41dd8861009e0fb40ba8af904060e9c40c882d1c5a24143e184331ef60d54025812702da08bc07e844b13bd188e1a8804f084e0ff6a9b8355076a0ef40f8c04b10d6095420d4175877a0ed41d381f107fa2d1cab6800f1ee2044429480251232245ca9b89430a8a2bf40ba4427809e0d441da83bd074e101c2068615084e009484b956d109e2bfc71689051c51109e1a883bb009e0ffc32383eb86aa2a5c4fb42e383e20ff45a789f5001d013e1a883bb0ffa0b8c1da804f0fe6451c2ca87d50f0e0ef48c287ff06aa21ac0e4886f106a01b4226849f024e0db69f78caf0a6d0b8e02783510fe6451c2ca87d50f0a0ef41dd91850ffa0ed4074806f05c50b9e173816502b23fd2173cff902aa407a171c45906aa072418840e9884e1b640d08290809f0d443fe913f076a0eec1de87f3074e013c07482e7004a1ccc14f956d1ea60b8c41a80a3097619dc5a18b3a85c70b8c1aa42e786aa03a402783510ffa44fc1da83bb077a1ffc3f983a70f3a042c171883500da01bc05195410392453409382e703fe110c1888459221e188c5a086351c2e3f7440c867712fe245c08590ff21da0fac1b686a12a2d18d67ee8a4921fd188e7ee88b685cf049c8a68819106a042c2b7858d089a22dc3e48b4114960b9c33b8b2107d71fec4e9898685cf04049f785370c461b54524838883ff1c640ff863485c70d4407483bd135e550402740e986aa0d441da80e9004a55b41dd87fd227e425c02783bd0ffe0e9c173881907d620d4036914d0146049c0e4867702020aec4b189a505c61b4435186f7166e178a368c58d25210fae012956d1f8e0a4414a824b034227048a1833525c2277c51e42e78b260b9a074c351009e0d5432387fd07760ef41da879d152e029c074806d00de049c4ca8459020222fc14640e98c8e0a4414a824b0342270446a86d90d22114a053c1230089013e1a887fd227e0ed41dd83bd0ffe0e9c05380e9004a1ccc14f956d1ea609945bd8355076a0094ab683bb077a046c0a58203208241fc9c781591f72013a132c0252ada425c00a86d112c6267c4d2941b05c505860b78161203d03a61aa80a706a21ff489f83b507760ef41d3810b04ca0fac4d180e9139220d403689bf0c67080c03c846193ae415416a40e986a20e9c1da83bd07761ff489f80a702160fac4d1881904ca1ffc4e48835229a080c57c8a75221e454422185d7093e2f544b189a508c218cc0744a7586a20ef44e483eb039201bc1da83bb0ffa029c188845893930fac1a880a7077a26be0e4886e93470ff4ab688b70afa55ac70743eba51209961a880a70ffa44fc1da83bb077a1ffc1d383eb04ca166205dc891017522de0f883fd168e02bc55e956c84cb072413284af824e01b44374265885a2be40e488190ade03f4080886f106a01bc222844d093e0c445ea8963134a099422c87850ada175c2308e2c88b3265436c81a1051909965ea8af904c910b6581800e87d71e742c48123023614b43e4889285c7009471640a786aa0d443fe913f07760ef41da87ff074e0b8c01290972ada029c1738819002a258c4d2842d00da4534416812702024a4403c8b2c85cf048c08d8aab1469029e1a883b505c60094ab683bb0ffa44fc1de87ff07d611a42168835089a4534101882d0392127c53282bb1bc6029c17383f1134510b614a82911382092c4d38335017a12bc21989af092622da1f5c351076a0b8c012956d07761ff489f83bd0ffe0e9c2c48123023614b4101937d15fe23f454b82bb13ee10b41f5845b08b220d4226849f071229fc4278a65160a22c222cca91052a0a4418489a685c70d443fe913f07760ef41da87ff0f3a191c54b8a75146a11648a6820300da272403c82e2932b45e419a445988b20a5422a89c122f2265251ac123146929d61a883bb0c8e2a5c3ce8a75154e01b44e48598954f191c14a89b30b3129d61a883bb0c8e2a5c1de83b50dff263c4fb44af88a6509c14a40bb911e45e405d86ff0515001625780050486086a09ec78b027a1f2251ed22f0bc528168ae81d314d1269e483833501e6127a368ce89134e3a44a198e828d77032c48486ba8d7b1b4435e49a3a1b2429c1648fe486230c2c862828c817702ec18589a306220a2a458d56d212e2cec35180731dc11ab674688731d51013e5b18b0d16b22d9c0278ade85c71ab400782e316411ab645886ad140a40ea356d56d0a8a1ab453a42e385c643fa4cfcdcb197a3b5c76e8eb728f6361235bd04d13d11a9e39a85b70d6e2aa43538a3c8e6b1cd45538abe8cb743c432d90b08713267c86e838928be2b621c4cfe921f611fc877426594922fbc83d8339130a0e244d3826515f511a66e28ed51b0632e473d8b3d1d6104260848468940b056483c40bb817602f439d430b86160cd20b5cf8d02d641f2213c42706222812213c73b084e096a5a7ce031a9a0f0c6c847359d1e1cd47454b4d8fba32da173ce731d1a133471c409981320b9a59dc0252ada2cea5a4c6e10e2621fa5a3c1f10b7e0ff25a1d097004a1e4414f956d12fe264c4a091211686506c7708e910c66520c72e4b458fc2))) (q (ReplayFast.packedGroup 6 0xb5634985730afa36c2168d15f039a097400382d117aa0b542b782dd1492154216ec7e10ed6233c6c78d8d116a365216ac5fb0f7e155c3f8881485a307342a38bd50f1e0b443f08963130a014c3e780b394f202ca168cd971b36363c6c88d8d1b2a0e146c9429d86721e8c3d38d5284bb00948af825d08d60d54090c5050b8a048429b425da1ca457c0038259004a457c0e6826504ba15bc5038a8925120fb4480829d0fc2210c151c77f1c0d0a762b08d9284cb001c3de8647086109768af85050b8a1e3c2a38a5115ee29243e7898511fe24040de83550a6e116c6c98d8d08ba31d212cc5c50b12155a125c5930545091e2f683151175090e5d78b0705e6363a117cd930b6e363a070c5d508d6038413f41d7852e05cc0eb41ff904a13b42c985cb03fd08b659a8c8a84172244218420196422c2c5e741e78dd6138c203892a83ab1f745908bcf191638347008b0b076626c20cec9ad2835063ea5e846b047905d674185bf180905b67128425191505ae0c883ed109505861f88db7016d055e70f8de307e22fca080c5bd05b902ee55d829c815f012c229405f88164762027c3ff13ed00ee32382470bc900d6a9b8024800f0d54003804f06a20ed41dd83bd0ffe1fcc3fe803b009605b4a4b8097006a2964a9b8e75142226fc093802501d221bc07e956d087e07c48878632806b0d441de803b00960eec3f9804f0ffa525c04b816d000e0ed43ff803510d607244df8127083603a443780fd089227540f8861d270e080c216825908c217f403c403586a20ef401d804b07761fcc02787fd292e025c0b683ed0216001c1da87ff074e046c2988407031e080c0578aff006a11249c386f700be02ec524884f106e0b540b08b0b20f102ee524815680bf41f47f490ff21f605bc30b8b29156900d61a883a7076a0ef41dd800700760fb40b684070ffa1ffc027818f015e080c1ff852f0a62012c3f99497012e1e741a0825f052221bc14a911d232e085c121820b0f9200d405d84df08761d4c36c847114fe017c33a40bb88ae4e1c21783e301aa1cf201acf8d20fa42bc86e8739006a517c116884080bf05bc86d403b86a2001c02783b507760ef43ff87fd0f3a017c0e4803b0b1e279443f886f0eb6241c036858d1102049c3e48101149652dc29b403b86a20ef402f81c910d6013c5228007076a0eec3ff83a70f3a21bc41a806d229a26fc09381010076194482780bb257a113479f836c81771e7c012842d103200543e48e2d231e477a01dc86f106a1fcc3fe9497040629143ff83a70176331c95e93db0ade1114226879f270e394479f86f701aa097415a8bd503ce175c0b58aff071216cc57f8af917aa080c532803b176a511c9c782d08077080c57690731f82418483a867b007505ae007888d05c502ee41a8203085a02ec03c859908c102ee3ff87f302d602ec221910f151619e40dd40bb8ffe02ea0b5c7ff089a02ee9c3867901a9017e1a8804f077a1ffc3fe818f02360d440278a45000e0eec1de83b50ffe017c5bd832b0296289c0ba8a9080bf0d4409183bb009e1ff408d80070ffe1e745bd805f02d6289c05d416b8fe61ff43ac844d251102ee5bd92890a5a2a9202fc2950522224488e92d704ee4e84563400786aa013c0038351077a1ffc3fe89e510fe0ed41dd8b4900be1fcc3ce8907017607c40258291024e040445f40bb839221ac2768f3f017601b409ec12702020db205dc2910d96114a003c355000e0d443f9918500be013c1dd83bd076a1ffc3fe83a70f3a012c43581c926d2525c093841b0176206408084e30c3a0674012920b08b61bdc38e88bf002a215433c88b0800f0d5402f83510fe64614027820107760ef41da87ff039202ec012882d08d2001c41a806d024e3d0c080886b06d9001e012956d040619c439f825f052a0a444ef816b120e4df435c853d086626cc4a78689000e239c32d8de3085237cc1f890ea81771c4c7ef91770c4d017e1a887f3230a013c1da83bb077a1ffc3fe83a71506185409e8025212e55b40c78aff01760ffc203884f1c5a1a8c37b87590982017a0c7c9e50b261d6a05dc35506a21fcc3ff83b50776013c30a813d150646141de87fd0236048c9be94970176025c7a18175804a55b457f83a7109e14ec944845b089a0754458413d8c8e1c4c7ef8447034227c205dca830522091c0d0802d1fbe0cbc548404f809e0d441de87ff0fe602ec0ba813d031e07241aa418f83e221ba09ec3510fe60ef405d83b50976013c207817506a21fcc05d858f076a1e741aa811b0a5e224409e417586a21fcc3ff83bd009e02ec0f883bb076a05d42c780252ada0a4414a824b0342270419a914311aa48bc318818f0bc64eec4ef41f180de112c22481fe82eb0d4405d817507fa013a0bac04f06a20eec1ff8aad0c960faa05dc04f06a202ec1aa816d8fe6451c2ca9185077a072407440bb86a20ed41dd83bd074e05b405d8175004a1ccc14f956d1ea609920bac35506a20ed41de80bb2a6e07c402740e9889621ba05dc16d06a20ef4101804f07da0ed41dd83a7080e103405780bb004a1ccc14f8a7f166641fa05dc35506a20e9c1da83bd0776013c1f6816d080e1034057840f04061ff43ce811b0a6214bc0ba822f11221e2c3e4890107da101c20680af15fe103c05d843f0aca15a42eb879f0b6502ee05d864f01d1) (q (ReplayFast.packedGroup 6 0x1a41ac40a589c61bac40e83e1037609ca034c5b50a6a215c0348f3e809f02cc05290e504ee140c002800b039a099c15182890ade07c43e386b5212e008419782f30b6a2dec027837b848a0da2179c78f1332250c179432f84062bb44f3906885e71f1c010879d06a2140c3ff878b16f60ac631b937e8547172c5464289a1ca00841018589210e4e3c57683d30f4210ac33185b52a1509de05282890ade4394005835506a21ffc13b87870a660ffc260427781660294144827706d10a26133800b0166029487280050a1a107c01090e5039a425c480833884ef15bc059824506aa0d443ff83fc84cf002c059837b0149085641287fd0ffe0a22052c00b01660084002879d06aa0d4498283a70ffe09dc13387c706d20904118826d0086425c3c78a8d17aa08544c9856f014a1fb44a38455083a133a133c00b04ee425c05983510ffe1fcc3fe83a7260a00840028289083e014c133428990fe13b4726892d099228920a9d18701a6054a13bc0b306a21fcc3fe80050e4609dc24c955313a109de3ce80b306aa1f041209305001600143e5826d10d6010c2f9831b0b3210e422a426797aa0ce2044d0e50655002e00280b300160a24973930506a20d543ce826709c607243e387ff04ee1b3c0448889008e3cfa144c00b06a21fcc98280050ebe002c982915f05e509de3ff87f30dc2126c48389d484cf138c9c341bb93aa0a24182400b8166002c3e38351260a457c1aa80050f3a0da43ff918702a61b3c1249387275205140dd400b8166002c06ac35502364c148af8505139627dc122913106ce07949938a68801702cc1a887ff260a457c1aa80050dc2072443582a3020e002c00d80430522035415886d901e31e249109327296216b206ac7f3270e18940cc400b81660d54982812701fa457c0e482a328560d443ff87f304ee0014370802127de0cbc00592210db1002e3e5826701e2175c37086f70016525c00680d5193a17bc41e84a2865f02cc1aa9305024e03f41b38355260a049c1a887ff27de21ac97d810703921fcc002819988a6066446342b180160a52151c1a122ee0cbc1b34277800a1d54059c005000e0094058d2a30c0217fc4848620800b02cc10c80b307120014058856f0a0607c408d812306a2457c3ff89f90a6622441ef80110ca107c63668352800b02cc8af800503e200461228011051907c6058856f07120d541a887ff009e28d2002c0b30712457c1aa81230236100c1a887fd112204243ff87f301624394481856f0a0a4a24287898f07d60fb4002824504ee0ac40f88a0715121cc43ee82a31202210a201c0b101660e243e0856f06aa0d443ff8369048a0ff608d81230f3a00b49608a3487d71bfc9db43e38c1622aa1eec4c50ca2461a008d18b0022086a1edc7c124110e268af838887670924148438986a21ffc3f9835501623fb42b785410c510cbe8a6828a816302cc10c915f01610ae61c4802c842b085419c40b187b602cc1a887f301620d5408d832f21ca1e741d984c513ee09141b4878504360ae40629130876714ec01084c1192e1e7c1d984bb120104261a887ff0ffa0d54872810913ee091410d82b1080e269c14643db865e02cc01080b106a20d5408d87fd024622444fc841f0ffe1fcc872898f0a7627dc2358005048a09dc15883b3120207c628288a519c607c4317914305150ece3e78985039a1e3c4b1842b16890cbe8af832f016602c41bdd0e506f60d521c4c7fd0806325c24e927726850dee3e084310a7609cc12280d286db197c4a1898b0d621f3a1acc6b106710cbe05980b10f3a0d54091811b05ab1f04448878b06d2091446940b1a60a02cc10c915f016202cc16a832f0f461e8474285bf180d0cbe05880b300421f3c4c2895905aa0cbc1ac825d0b7e2f221acc32f0166008405882d50f9e0f744c58839130a256449f85b522160fb41a887fd1e8e09742df8bcd061a2f2a197c0b101660b541aa82551e8d0b560e6802105aa085621587a31c4102c605987c112be457c05989db0d6202c42da80b300421f3c4c5894d107208542f9853509b62f5442b866306a20fb43fe8a4d061b21646988f1e842b085442b82470aa508563e0830d0e06091c37b8369042a08c418ac6390d050c365ea82f384aa0d52058c0b313b60bcc0e680b30f82008405887030dee0da41aa823102161ac43e7833913161dc43f0883b129a1a0c6d342e3899208f216ac0210f9e26143c7842b12c60b543f08dc71b5e0b8c45a8da085e7073405980210f1e0b544c294a70f9e29543b787a512fe245c1aa83510216156c2918e6285ab00843c789630fc21f7c6d488b3107502c60e6802105aa529c3e787a517da398c45980b085ab0734010878f130a258c3f0876b05e61e3c4c289630fc200846c98d8d1b2a1bd46c7425d90ba37ba121c4cb07b502ce8af930504ba02cc2b78007103e17b42e184910bce314c0e2892d0f0e0d649c140b3800e0974125825d000e009414e81cd048602cc0038025048e3d1c2a8424381661f8c3b9876b0fc2090a12ed30504b90b46186898484bb00948af800704ba0a763de87250c8e1a5c32387250f7a06845c286d884bb457c12e800705a20b5414e8053000e07e4012429d839a02cc2cd829c85ab073401287e10ed61f8c46781f905aa0bce6ca82e38f9e13a416ec3ed22e627ec93b804706a9) (ReplayFast.packedGroup 6 0x82e062887a817b53f43ce810706aa02f447087c113ee09441b440bd820e09941aa812302361e7405e87d7041502f609181070f82141c29780bc84cb1e7408383550a5a048c08d820b0f82048c08d879d06a209cc8cb82b884171f0410587c11125091e44185a30dbd090603c820304d6548c608905d20ce0b0483642158ffa494a05ed2c7000a1e748dc80bd01da3ae20f8d2b105da023419b41d5a386416a0e2ccc1195a29c465341bb81ee38a20cfc95328b5066615980ca832b535c2ce881482eb1cb439580ca82a716e42db8c8e8213310c73d86af1d19041e002905b002335c400840f7862e322a06ac4b31c51034e00a8e7b18023a845ac811110e5029614d8aca812f1404414408987e2513a038d3a1089d01ae00487e10fbe20ec6d44069881a0842008d1a9000b457c00240078402067a002c007000a0044031c7c312bd0116091893a800f001c00880050f86142c2fd93050bc2018c034832110d601142198a53020e15b48a68453285e16a2034c4d30021018e0028ac9000d01169b48010800b004400291850f6e206c4af8006800b00440028219000d00160028011049a1ef41b44005a60a018c022800500d20eec807859904064ba49be804300d62c82034c005008a018c6f987931916080c03c8599002a017c03480b31c4a25fc48b835502160724044887305760a6c3e6906680c74394a7e8045012e1e7428280110f7a01c44ba811b0246018a04bc203000a4edc4338a0508960a22038c265002101a614e8010808b011410c801080c7004447e87bd0f3a03dc44b878a80bf2f3c1d68d9c808b0044003881f0bda0652008c011008a53c4008403989b2454a008d15f0021007e2db8e0c80234c1401c8011003e035400387c70f3a0d541a883690ffe09140a94011803e017c008803929fa00141a880d5042a01e440c801503aa38b200fc05f06aa095400f405fa9fa0664008c355002200e4003806300be0354133406380220d5401c805f29fa007c00283510ffa1ffc06a8819053e38b425380a5002a018c02580470145018e0e68df3024e19349f785370bae116c5a681750b7e1c1c6044011803e0d5402f8039000e53f4262801113ed017e00f803906aa095400f800729fa046c0918891021100e600f8071103a018c00f80710dd620743ce80d306aa00e43e08071103a1e743aa805f01aa1f0440e826d003606ea02fc01f0d1e0da41228068807301c402f8355012e07143df80d50071025e38a801e80bf007c038881d000a07c464581c50b3201e438a84c506aa072404b82bb1f920cb4a8484e311e2017c30089bf0c9a12320f8c071103a007c27385e724721e1c49689d5270624240c29354838b01c40ccc32b003d01c6a7e8070811336b46d986c91b7d01c600f819900e2035404481f904ce0d520ccc08900e2007c2e395290bf6178452e890b01720c449a34071800a0734038808900f22f3c5908e011b3a37cc3f089f4824318e470f4089803e001403880d506aa0484235808880e3007c40f84e10bda091c0384097906a241c023828b1436025a06ad3f1003d034e2e385e1100101c691c892d00e1022606180a480e3071439b8816809f3fbc182401fa60a457c038800729fa011400f83552856042c00293a9264e434c0274045800e00ae4548e78803f0e54002879d01aa01c40038355003e082ca7e835106d21ff4122802b04820114288864d0086022410a8d2c811319dc3858088808b14dc069878a805744fc33484010f12066200fc0d506aa1e1c0cc886b06aa1e1c06a8199003e00ac00294fd2856042c02241998a6e11c465780c7025e16b206ac79d06aa01c400394fd2a6e03540f88241000a0d441b487fd0fe606841b582a30f121b749d08198854703f43ce80f10f1507c61aa807101aa001ca7e95370f0e14dc237810727421e1400283510ffa1fcc0cc8367229a0a420ccc8190cee09140f8819909da38b403c81d485132a045904277a64e050447240d581aa001a133c79d03920e540a94089839a0222119c40d11d50116022804e83ff1e4496141f1848a09244474071a9fa01c201cc79d04da072401c4071a9e207fc00281f1159201c20ffd2f900e353c403885f303fe0d52105c4c1192e14ea038d4f106aa01c40ffc00529fa07c6085942b009d01c61aa807103e2082c1a841f1903e12ea0ddc7c106d652c440a40b1837601bc0ff4071a9e207c4a9b83550162042c038420b8ffe07242f693ef095d07c6a7e800506aa042ca15811b0246082c3da824b009d01c60028070811320640448e28837707fc2c9823280e301c4714404f8406213c116804e82db0fb445241578d42387a059c7e10fbe373a052ce291c2e05b470f404f809e322a044ce1702ae37ca038ce171fba387c6f184511be5013e5e78de3040201c2002d4fd000900e6021886e8067180488d400b8d56011c0814005800a4fc400283510ffa44fc1aa804b260a002c1a887ff22be00cc435813c80671034002400baa6e0016002800b0066466400387c5049a24a2005d15f000a013c04493050072013c00580b30f3a0d540e483dc807300140278089007101a63ce812302360ae201ccfed000a013c375800b016601a441289e510fe0cb40529001007102961a388f080d3013c00284e3001602cc01087cb0b32017c7ab86b1014a21d498281cd012e))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc2e587a10b1618e4a2783ed03d614cc05887870e1a0da437e8f2885831f2c83182f31e8e02de3ee878f12fe2504010842b1fda1a5404480b70582162a0cac7c116f60c443f8819486231e6c3e0850316f61fc43ff893080cb1e6c28280650f150c2e32393fa85ff191c4e742f385e6470a159ccfb19e633bc5c692890ade2b8c0f782b285f7550467742f38f9600144f741f5934a25bc0fa8a94834b18e44a0894b1b724faa0b4c16f02d2069216ac22b26c10ace3c782cd07221dac55041158c72022408a82b285a30fc406642cb8b0210aa160c637139d0ae631c893f26fd0ace3b9816085471e6c9db928907b20fb417d904e853b161c38d410d8b8a043211bc7b1046d0a463f1883a80d32094034428f8c960bfa145c3f70ccd0a26209885084db1e448d6426b8aea27d20e3c7c5038d099e3d5836284cb175c30742598b861502081c5050b8a120203dc6e709fa16e407d84cd06261bdc177870500f6023c1fd848911a6116c1f686d727d20464448400b8206002c433422389da111a034c4ed0b8651d2004c0092852002401ac03500221f2c831801984463b241268aeb052203ac1854009801201a400c820b0cd504f67438cf880331034004c13d2542002409e821100d200443e5878f0d2a42142c58a450b0216f43618a43204e26644ae801919f22b5467d817d15c100667778b07163a05f456b4009827a00d400887cb0d2a421495080110b161e8c00485bd042219bc3fe8019039b290c813833880331f3c5cc801904b104f6034813d2a6e104437887f511ea19a209ec3ed0022073457386290022002409e41cd839a54dc01a87cb0ef63f720e6c3ed002200240e6902702790736008953707da01a401a800907722e640e68019027b1f2c09e424185a21f3a09ec695210a16f4066410f821e23543169491085e236a00ccb79130a256400c8b751451049e2f5846d094101a601a80110f9604f4831806904ca084c1204069827a049c00887cb0b0a42142e08009212a1e84034825284cb1f043cc82110c82106416a85090f15094e3e78259130a0e9c4ac825284b30ce421587df1c4d01a6034813c84831f042e2843107d208ce8b79220842717142fd88dd13f252dc6dd41c384b217ec308413d806a004400481c32a6e09b409e82131fda1ac41198dc31e8e17cc12042338d623d1c1db839f052e17cc12089e1148e1a1c2024213802254dc13686b11e8e070c0048fed0f9e26144ac8265067209ac7df413d802209b435895371e8e070c01a80090f321f2c0728d2904661f7c09e82671b860ce209ec0112a6e070c072826d001204f4109426d806a070c37888b884d703341f692a0819b1e3c06689850f9e1dac63840cd922a0332109c2330425099e40e83b7074226d42ce8a0884cb0e9c129c9e1155e370c5ba8a468387094c3e58fdd00221f2c34a85852a6e0b8400481c284a754dc00882e100121f2c34a858504a618a40e1c5bf03861f7c44d883a838716fc19c869f0f46070a129c0352a6e094c2b789fc84a7004400482e10d2a1f2c2c285bf048f10ac97c909484830ce43e787df130a33e448a8bcb15de1a72109cf47042508ce605857306fd084e3e58c0b06fe0b2c5118ff284171e2418f93e883e302a443341cda932529c2cf41499a3a34646878d0b1a2104f61f68a44815302a426041278ade08ca081c6ab0092040a066c52112c50046a7e930526d2457c0088a45042207c409e4011802204f406687cb001210442049489029207340f886e923e60aec105835510fa049a105c06b000a3fac03c828f0019073600880cd02921e641058fec8293102400881cd019a1f2c03580090f1e54dc84b8149038a52644c2877b17aa258a0a4c011027a0014a9b81f11cea05241aa41f183e2071209ed15f0022073400287cb00d654dc2fb80cd001204f45228241042615bc7f687c7048e1ca440942478f1e26644ae82470b0230a2123cacf15822b34568817d158504f6a9b80cd08221024200835106aa1ffc09e42418f9601ac0028c388427073400287cb00d617dca4c89851852313c5b4420b8f8e09ac1aa41f187062c7458d8213163d07163e5806b000a30e43e5806b07062c8a004d537001106ee2bc880c82b71c4c32387f30c4e2a2c4dc8446825f30a41bc8d4a820f02e46b240f78c821f4a069c1bb186d01ae982806a817b1e0c0ad406b820e276c08387c100d60ed4462406b820e01ac3918355000a02f40e482652332095a059cad70af631fa057d29f108d01ae13380bd06aa041c00282470416094c12a8abb00d60eec37981f080d71e7408387c106aa02f413382470482095408580af0b36001403c85990662073405981cd001201ac19c876f0f4a0bf46f340b3986e02cc0e280d30d5a089407b90a0815f082c123826706aa02f4083879d068e04bc1a38253039221ac3e087032706193434486910cfe136405742418dde0902123d4fd0416041c13380bd06aa042c3e080050f3a0734198942b0342091c144859900f22f547e48c1104da0712144c5f3020d09b61c18ad6848f191c123878a841753f410542418c7e2224336420b820e099c1aa80bd03921f040028331041609b42cc82410e8638ba136c34710f638ba105c2b504160dba135c64111120842133c10706aa02f40e487c1000a099412b80c510f60daa132c273020d) (q (ReplayFast.packedGroup 6 0xb640058bb30bae043a026c03d0f96418c031860500421f2c2c5804d0d2a1bd42be85b7210a529c4c5894d00f61c341c4807080f71e8c01e87c70f96418c010832909c61d7437b860b062901c63e585850042529c4c28695007a005c3e390630a9e074466d84dd07420e7ca5e818709520da2026c03d0f96418c2c492e700e201ec026832906fe09141464071807a016e973800a807b1f2c83182190b161ac401e87cb20c60084401805b0d2a3fb40b588b5294e161484289850b7e153c0e8808d19b64bbc129405b807a1f2c831858b00b600f42c985cb0f96418c010804d06fe09141bd85f904e604f484a87010435016e02d800a807b1f2c83182190c0a162c01083b7294e262c4a68985122a24fc31c86b10f96418c15f86530136166434a86f50b6e4214096832928e2138c87387f1103a1d7488880df00e2425437b83ed13020c54330852905ee083401e412d8c0a1a542db83b70f9616647ab86b102d6080c2c281290672421c0cd90128137162c1db87cb20c60644194809b28e2345c40e845b212a1dd4081813c8137162c01083b7294e262c4a68985127e18e435887cb20c619741f6828d052a002c118824500da026c341844d02590646302858b0042529c4c58839130a24fc31c87cb20c61e44386865d07da0f2c37985d103220c342c2813d0b7606f49779296879701ec00543b7971e1812038c07125550b6612482d8842744641c18213162d0ec60aa886c875b07e452142418fd21f8c12040c7818a031c39e43898b6e15f4a53898513164ebc41c8416816f1f1c00280210f960e2434a870d0b16421497c85bd07e218e484a8d07016e1604571834907c50e2600280210f960e221cac5bd1bd105ae3e586b10d2a1c342c58fed116a1f3c8428985131624fc41c816a8483014c120420f95c61e8c31c85bf0762210c16f8343041d07460e883b1157902362e686b10de600843e5881f0d2a1614386858b1fda16fc3e7898513164ebc41c83ed0ed20c34046817502790e2634a90850dea181203dc3bf000a00843e5870d0b1642143d18605099a0e242b787cf130a262c47f883900f6216409e4389809a174c002802106fe09142aa813d0df20dec10dc7870f0a14cc10d83ed052e2472026c08f00da103c08f804c86ff1c7c04d437989ea032a092c8a50ff21e1c2848507023e243c1b4405b8b26001420387d700b604943b4436f912204ca1b1ca0b2a4d07ee00287610026119418f81fb06c50c7e04a83bf0baa44e418f81be8123175404889d886c7236c49782a705d50876372846b0bd617bc8a9808b019608743c48337912206049c242e385c61b5a18cc06b12ed03fe04a83bf0dca175407788af10c644e40df82a705562ec407f833728ce531424f42f387720c643c482f2865f1e6c3728505124e11ac20a9385272a06044488133101e20ba196c5c9200614fa121c24313490c862828320865752644c58839129a261449f87a10c724fac8858a951a421bf43418681095a479c25a43218bfe491a0c7c6e5031d0c7e07f9200863311ac7c142f38baa11ac099941703060f3444a42d18dca11ac09982d10e4e08f2168c5d508d605fc2d742c18fc20ea44b1426984d222aa159c56f27a10a1628f81e08333175c3834103a7a2164c08140e788d61b948b989fb0996039c3a486f710a60a1436d85ff03310ac617086f70dfa28b4523423fa2e627ec27289728127024c20589fa820711ac372850525ce101c250938503c60fe2043ca6f14da216a005c0090016021c00280b3985e0e0c58c40878012002c7da4065802e0f02005c065074e002c1a8870e801701941d3835105e601946e182e10fd20e9c01080b3047e1e941588d270016278431d8103010e15dc33187cf07e626144c6895912720e7c14b86c508b60fd465184a0820700841588d271b86164c08142b18f4a10da11fccf107622f0a059c06505c20bcc6e183a700421f2c05980870dea349c00589e10b12418c4b08405047e0f2c557423f899a219411f40b380ca370c17082f325de1dea032c06501660014151cd87184d02ce03287cb21090196032890101650966010833904321ac208accf30d3233c2059c06505e60084059800506a207143ff87dd08561e3c4bf89410ade0084314811522320e0c12c8b16822b140c4fc82b10a6502ce0328605022a2e3c05942138aee2c52059c7cb0166425417990630042019430282190b161e8c37a869526c20ce418c87e10fbe0fb409e8213070208ac583800b15ad084e3e0802101b60aca08ac7cb01664254179802100ca181437a82130d2902ce179802108561f74032811507022c5c05982598d322c52059c2f3004210ac059878f0fba25fc4a0856f0f8e0a8a08acae30b0633ca059c7cb016e418a032c0b300ca17043e581c50b09019608a80b305e61f2c0e290950f8201920bac34702ea533a08ac0b30f96071417986950b0a1f2c83180210f1e0b442c0821915c604542c540b38582001405985c102d313ac55840b385e60084160835104b21f743c7897f12820c7c3f58877085615bc1dd8005016605a4432947882d32da4562807f02d10c7e0f582b113f109667a382f3004210ac160835506a21fcc8af825886230fc429342598ade1f2c12c8fdc85831f2c16085c10b090b063e5906305820bcc10c87dd0f1e258c4a480210856) (ReplayFast.packedGroup 6 0x55c3cd8827020644ec1078e2482af055c714420f8c7633f46ce82c5191508366f988cd1c01007e00f8df283f703f44a84121867a048413641b9837225120fbc79122b625fc1a68941122e11d20f1c33d04d907860f08c67075633a20f0c3af075231da0e8c7dd23a1030606084d4812f1f7437e9454807f1a8431c87af05be00fc110834328ee13fc04b412d8f5e1bf4096419789f2065c43941c589f21ebc23941b9923614920cdd1ed109505a631c87910cba513c4a287731999054e3ee86fd134104ce78c8cee825b176c5a6411582a60bc464f40598b8a141418d81f6805f4e54099802f270a124c0f18058816f322c1158cfc811b2b942db8ae880b71e1c1bd403d807a008402d8005038a02340b480b707060a8408a8c290b7e0b2a08ac05b0336045401e805b000a02dc1c1808d054205a40cd81c50f421f743e5806b004230ac2bd83390b820a8c2828103186605b433140b780b600140468169033607143ee879d007a008456b8ac5133a089405b8115162616fc16f8637230d0456a30811b022902de01e81c50f421f2c096800b1fba02da096c0050f3a04b456b8ac50f420084a4c8f35130a2c7449f81b90a0a0c2a0dccad7158a54f458d419b80b607143ee8005007a00840cd808d02d206e44c2949903a218a456b8b17158a267428185bb044a0b7c31b842083a30e0c2c18c2c83731e440dc83831822524c61641b98f222b5ca498b168337016c0e287dd000a00f40108791042652644c2898d127202340b4819b29263dd4616419b98fe32040dd8ad6811b4c1402d407b8f82204202dc7cb007a016c03d808d037219cc00592f9033642520dcc7cb0b0a17042df8187a10a4b9c34a408d8f9601ec2c2803d05c2016c010808d030e1a547ee81d115c633c4088829104d5061e0c3812d8ade04b20c3c03d024b1f2c1708021024902363e5807b0b0a016c01e80210b8216fc84286950be60acc4158505011a19ca096d3d10015049621585f321290236081816d011901ee02d803d00421f2c3c8867300f6049434a8187025a160497c8ae3212a0ebc11587dd12fe0b7c8ad917d0ef214741a7412d830e01ec01e805b00422a3c0964187824a1a5403d805b00421f2c2de9085276a4c742f4850b027a116c97c9095030e15bc28d8559278a1c320c3c77513ba162a092c07b00b6518408c811589161e6c14e931d090a13ea03dc03d0ce600843e5807b024a3f7408a412580f600f4339805b0f96418c0108791030e15bc09283ed081e0dfc1bd87c10f8a42542c587dd289e0ebc571857b19e1061e01e8673004204560c38ae319e249cc4c289970d86336a03dc05b022a17cc34a87cb0b7a42147ee803d0ce6008484a882b19ca261403d86c312b21f2c7ee803d0ce6008466d81e1027a023431d829b07da1b140dc845b09621c320f0c93f0f9600f4831802108d607842c5939d221507863e2864706f60c3a03dc28500f5045602d87cb20c604542b78125081e0dfc013837b048a1e1c0dec1372261045602d85f30f96045484284b700b504563618021007a19cc67289850a0a06f44ac882b19b6045409e808d0c760a6c23c86c4822b008401e867319ca261428281bd00b624fc3cd851505f60fb48858114837b24fc0f089bd1389066e9da8069027a0b1c386412d8f96091a08ac30b0b15016e01e80210f96181408a812d05c216142dd805b0d2a18a40e88b0115c504b608a86050f9600f4010812d0d2a18a437a85b7210a2a3c3e59063004210ac84a82190b160c7463783ac830f0ebc16a412d830e00f408a8ae70259061e08a86050f9605ae2dc92e7210904b62e9802116fa3d441f683ff081e04642a184fb02790456302803d00421f2c1db812d05c2080c2c285bb0ce64d841158ae3022a07bc7a4412d876e18143e59063007a00840968191204e061c34a85b702d619ca0c8c7c1077223120c3c03d0ce61f2c831812d0f820dec1db8605004214143618187210a21241978415023204f4016863b08ce345c10c870d0b160db4343822b0536336a0c3c03d204e00842dc816ba6c208ac12c87e119b504b6302803d00421f2c84a87dd0f4204b434a8a8f020904b601083b719ca26144c191210f96425409687dd007a1e443619080825b18143e585b9210a181401e80210a0a212420a810b023204b41c081e115ad04b63e5909520c633c426a86f7025a0dbc62f412d8f8a0934279410f87da45ca05bc7cb00d6001401e80210f9e261449f810f016e00843e78985127e00f409685bf16ee3cd4a3c939d179504b601087cf130a24fc01e8c7d1e6a51e416e8dee821f30a41508b6918721f7462740b7816e3c94332936107da0e9c29c823f06a502de3c8822522be31d40de8b7680f71f3c4c2893f122a01ea055c6e508d645cc26b823d0f124e149ca81e32325026e6f785b71c1101ee03d8664811b1f3c4c2893f0cc6271467c407b80f6197202bc65300ad01ee3bb822b069a149463e4071953a33e201ed4fd00790136155832c807b1f2c831803d009a01c4401858d015501c62c5804d007a14f43e590630042200c38680710d2a023437985cd09c24be484a832b0b0201ec2c2809503f652ac09e408d8b1601c402687cb20c6200c05b803c80f71f741074071809a1f2c83188030e1a00f42c680210be207ac28192e7212a0fb4885893d2242))) (q (ReplayFast.packedGroup 6 0xde3708825000a16f42df90850b0a139c2359467011621fc728862a8067008c0038219006617cc01e8e1f1c52389437c863902ae37cc3c88037007e0b0c56e89eb191500fe00285bf014100de01e80050f2237cc7008e1f1c4a1be484a87df0f5e18e427c8d9d006e2b74a23839328ed00de6ce8e1f0fbe38043d78df309f216f42df90850b0a13845908cfd0242044c1f68761041d00ce00385f3007a001410c81571c3e38a40118df3000e1e4484a87dd007e00142de85bf210a161437284e1012208749ca805b0659008e0038005007a194c3cd85cb00661f1ca3080591c4a00dc05280231b3a27e452d81cf077227fa011c0050be2425401e8e1f0e0218ec28185cb004502962459461049a07ec21a4059800e036c01bc007006607ac1f680050be2425401e8e29006e387c0ab87a90dfa212c49e894706ca0c5201bc06300671e6c003805900661f0440f834700f64bbca67836b22de21e40d483a48067016401e80070432387c01980db1c4a001484a80050c22175c383845b1cee02c2019c005043200f470080371c4a00cc0544037807a001484a87dd000e00dc05b4059807a001c01982190496380470f80cb000a389405490950e023674052805881b71b8441284ed108e08e49b640cb9b3a1f842e5879b0a0a049c05b86e1028e27940028329121204dc1e040b78a0a387c714816d108502a684a87ab0f2238a437d80730e5e2d32011c02300b3200c645402385361b044ad8cfd067a008a019c005000e14140198177210900ce2828007000a00ca01bc0050a0a040c84280338b8200cc2c28027048a06f2019c5cb0b8216142c98a0d06fd001e01e80050432387c0198007006e1f1c00f86390f2201641b58145015238943ef80e11326207424c813f12ae242427887110ec502a63e3803d000a37cc70f863901b638a40ab80a90ee61b0c0fc956302c24212054cdf30f22258c421808912de0fb4073908480b3001400f8e1f0f2242543ee87a900b23894380899300e62d344ab845b0bae2dd43ff932880b300146f9801f1c3e016400290950fba37cc31c80a907da0fc484284e322e502a600281ff05ea02da02cce1f212a1f7402c40378b3201e401e80051c0237cc00f8037032204a4ab18f2710e500de3d78639007a00143c890950fba00da032c7910259001e01e80050152389403280071b3a1f84019801f0432032c070c79112c625bc4c989571332387c71481571086109437c903d1916421400b890c81530194003803d000a3674019801f04321d543f08df31c3e1e440ab808903f24212032c03d1b3a1f84019801f0432387c03c803d000a37cc70087af0c721e4401bc19719f9001e01e80051b3a1f840198df3003e086470f8e0d0f2242543d4803700ca389438087eb00e62b2ca238b4d10ee116c1cb85d70a162c8467e900902760d34003858480cb00f410c8033006e00146ce8df3003e02a4370806509c63d6c28580e10abe4e12032c03d000a0864019801f1be636740548e1f006e1f8431c8e0d210a0fc40ff806504f2172446c8909052a0a34037824904fd01960028df3210a0fc46ce87e100ca558c4b080f9191608ac54240a99c3e42543f080598f2238a40ab803f9086025c04483ed099645cc8424037800a387c84a87a91b3a1f846f9801f0c7238343c88e0100f216642ed84f90202421401b8e2909c600fc1f6844f083a4c844b18920807f1f840e2833d19f900de3c8821a8067001401f8033006e1f0436180db038601ea01bc03d000a08640198037023e387c84a87dd007e1e444c9912100b2389452782a4806f001484a8033007e00f410c8e1f1c1a00dc70087dd000a00f43c88963126a02840dd8b20806700fc01980a90197554c39184990d7502a601e80050432387c01f80370f221c2c84a89932242255c0548e25054a1cbc57840a9806601662c485030b8a4a2450683ff10fa13ea019c03f007a08640658e1f006e00cc68b87152a12116c44c8e248067086406587c1007e1c8c32987550f360014282803303e202a40868059030a062a019c31b0a0a00cc35d40cb807a001410c8e1f007e00dc84a84a7000a425401e8e0d1c02176c38586390f2225fc4b18b4d12461bdc3808cfd1c4a1b845908d9d0af20cf494280770746132c3f8875d02c60ca46454037807a001470685050b7616142dc90850b6a1e6c424811902861f043918f0b064200cc1bd8037036e032c0d794c51e7d050e002803d1c1a16e484288490a0a16ec2c285b5212a345c0f3810308b606ac71281990b5900fe01e80050432387c70687911c52055c01f816b023e4b9c84284cd012e42540ca827307fe103c9d48245028600b20b5c03f007a0864714816b0b12367470f87e110ca210a0b5c03d000a05ac706403f807a001410c8e290f3638343c8803f023e084c84a87c100f64bbc1b5916f07420e943f989b5299e07940d48878823f38342dd80a18d86161201fc03d000a08640ab8e290a2a383412f8791023e2c845318a6719fa38046ce8e1f0af229f416087e10c72210c41c893505be00fc1158391139a13f407d81f303da1764050421b9c1a4254109ce01025a387a08fc03d000a38342da85b90b7642142c28407109214149e8811f0232084c3e0803306f600b423385b12982125c22683b311d1084e70685b9210a212408585bb0b0a) (q (ReplayFast.packedGroup 6 0x30c16f40e1818e4c1401580c700d600f43c8822d01c2457c0634101845a1e44070c70b164238347168e010402030c2bc89b081ab031c982802b000e00f406a80c729fa0382022c11b00890386003803d00560cc406980e081cf1ccc07340f99c5a38a461b80a91c3d039e14f90e881c3080c100907081bb15fc17e8e8281b71aa485140cb8056001c01e8c36818f00ac0039062816f1f147ef81a1125102b62db84f90f56176c056402b8f76208c01540a599de0df4589402b814a53f401540a5814a001c04240a58f7602943ec40b186fa2c42052c0a50b6e001c2ca8c2919de0df4247407580ea2da2052c02b29fa2a6c01587bb000e02140528cef016253c405040b18f221f64665856f19e213e43d585db15c602ac056c0ad02ca0564a3f86c8815b13e430d918d126e055478740ab8fba26c40b2887281531abc3d486fd034a25c43a5827504d10296054837d162653c41be8227000e1eec9ed856b0d5e021405087dd014a19c43ec8ccb0ade2c5427c87ab0bb608147728075163a02ac15684828157176c3d587dd138e1e448068b07132607dc4d88197169a477c94283c5123e0fbc0e580dd0fee50d2054c0070f7630a473c881b01421f746658c2b158a23342fa92ef1021018e1a48062814b089c1be83e31635028661c901119fd023658d837d19ed015e6f685b71c0d00ae02b8a9b0f764f6c015808c812f4c1402c8354811b001c04283310ad653c404b808d0d5e0c5c8514097953e30e45628c1718521f7409d408d94be3172042cc2d19e60df458b407595620df45c640578f76001c02b8065a9fe0d4202cc1c900ab0dac1b4807510f5001e01e8005000e01549ee8ceb00b21b0c6ce4055807a001402a800713da01646ce92ef1c4a086401e800500b2367471483a71c3e055c37c839f052e067c1a48cfc80b30ea467e40558b1e001c02c805500ca1eec665881080cb02340028f09142e0afc12f82190e66019467c8cf3012e01c43508a9b199644140998085033e0e3c66d406586920ea454c8a3b146e018c6c9405580b24bbc0468005000e016415f8a1700ca33cc10c8005000e285c02c82bf00ca025c784825f1536332c09980851156015450c8062810b001450b8f09012e1bf43d486a10c7200f43c882d9010a441411d873b099241343099102810b1f941c38cdb19e20e340424097800a33da032c00706920194046c81b1cf101961d48a371476364c12f8d9f00c6086454c40638d424fac37e83d7115624f449f8301224225bc5d987490e9617748d14059800e0014573403788d6171c9ca85af0f0e230a019c45b033100be0198337005d00ce19b818e800f001c665800729e2001c2c7800727ba00cc3dd8797000a1e4402c80651dce39e42b787ef0fe21fcc01b802300e61f744cd891b011a018c045cdf71bd2233467940638f221f744b189a51332022c031408d811233e2045c6fb09aa37ec3508425115a31fa044cdef02261a72039cdf519fe389c70187df119900de1bd80050ca6166c039873301121a9c7078e0b1c0e18e435087a919e637dc6f484f90b7a044c01b8ddb202a0fb47898651102219fc117836312ce132c68f40898b6e16e46fa8df11bda1cd43508de71bde375c2ed8d0b04864f9a039c95122de001448881fb0ea2393a032ca9b000d018e3c88e2b1bfe38743d585db1c461c045a64059800e4f7401980051dce16542b78b1f00b21e445898b1d16462c5457187df0c761eac0cb405b96962d845798b3f0f5e065a02cc005011a2c5c1e785b70b722cfc5988b3915662c942ed86fb0f5618ec403949b134a116c49f89590d820a5c02c941307da3f5c3618adb13122c2202cc22b115e2b6a01cc6fb169900ce00394f1000e332c003858f006500de0dc884a806700cc00393dd000a008c773856f0072016431c805b0d4201cc3ee87a9006e018c6798df71bb613e41358bc505e602ac6c983ed03c5018e35087dd006e16dc032806301563762039c56f00b61a8470785b700c6380c1c280ab1bc9018e3c883ed0896513c0b481671de5016e71587a91c1616dc6ff8cfb09f2176c5008913122a247c49a931a80b31e447108e070fba16dc4bf89171bf6552c67b403996362c7c01c8b170d421f7401b87910b6e025c09688430996043c59340398d4218e428a879115e62d545a585b70f5e0e140cb8b2f0fc22c3c05582f307da02b40b44033800e163c00393dd00463b9c2ca8ded1bd237d40198df100ca379a019cdf50b7237c46f38dd70d42342c05582b91349008e3dd895e800f001c01992f9006600f40118df3000e01a401c403f9e0a0c4201cc005212a1f7401e87911c5200e4712863b0df6018c70f815701c21ea498e845b291e4f141e88cfd12b614641a18968807300f400287dd05fe387c0ab8037276a421201bc7910b7a0222019c0070be600f400282190066008c0038037100621d46458df31c02387c84a8e2509da1c043d780390b861e445658073169a0a6c22d85d71b3a2284512878d0b5d00e62e184ed104a16f42df90850b0a1bac50780911ca2393406384c30bd60adc01c94cb144900de01e8007000a008c6f98033043200dc01f85c30dc242543ee88251c0213e43c884ed10fe279438b890912fe1c6436189170ade558c291403f800a367484a87dd1c02387c3d7863909f21e444c9896719f9) (ReplayFast.packedGroup 6 0x162c37e89bb19e1028e011909500b6022401a83811dde028c58a40af870219cc58a83af0d31022e3c7808a814f1f3c4c5883906190296204840d13e5028e2bb80210bb620f45e986fd2a6e2d6a045c42b12c607d2044c05b00e3001c7da405b80b6008c706406982fa2f7c14c83c680b701c402d874500d101c60118cfd00b601c43e08723103a01a403bc6e901b2035c1f0837880e3016c011806913da1ba43ca8e01212a1f743d585db00e20e741088e1f1c4a1c043838b4d1342116c00f8d17210901c67008795081a01e46f9801f1e39016e02d802319f9016e03880230f2a017ca9b86b300b6017401181e11c52322c70f8e251b3a1be431e829b15ba16d4a88801e80b7008c038805f00b654dc3ca89ed212a38a46458e1f1c4a01dc6ce811f133225745ba93a90ffa28e203bc63d0f521bf41d78795067a05f414d8a4112ba2b740b989a90b6a463c4034071804633f403887c112be01da02ec7c100b901de011807100d227b43ca87c11c52322c70f807700e616ec2dc801f00f71614510908480ef0dec3cc82110c8210443e940739c4a01ec37c863d10663672038c02319fa1e54034802313da3804714909500e2086470f407182a604b484285bb003e10242c2820b14d501a6011805f800e385a02ecb9907b61fcc4aa405b8f3232d43209186806f176c019c61927ca2eca011d4f10f76001c01185490faa1fbc88b80070046152466587bb0faa1fbca9b8ae70fe61fc43ec856f0cce4f7404280370f2e00cc06b403d814a30a2011cccb27ba00dc01187bb1cf21fbc06b836b0fe61fc4488814110f500ce01e85b71bda37d46f7818120061fd4289803320ad00f6361909700ba07a4893878b0c6e00f467f879500e6016a01ec6c3212e017402f803d00e201a43c9876727ea343c0ac8f6080d333e45a68add0f52318a02fd0970f2a017c58f8df1015637fa02fc795133225744cd891b00be097404480ab0df62b741498c7e80bf2c6c0968b1480bb017c02e8cfe80bf1f7402f803d28e6186c3c989331bda44840a4405f8fba01763ca9473007b175c80140238046332c00393dd1c2a38647028a57153600344518df9025a384201bc7bb006e00f43ea804b8fde445a01ecccb007a383c3ee82e11536166c0458b16807b332c01e87bb1cf21fcc462403d999600dc1708ee70ade39e43f78a110fe21eec3cb8a9b01ae006c2cd803d01ee425a01ec03d271e4e449cb85a70f56266c492836b00ee09da01ec129040600f43c987670f2a4fd47888ded1bea343c68c81550f0100f600d94730bae144c3e982330b5900de0038e05006e001c0118548806f0b84665800715da080c54d8129156e3c540038ab710ae04a40068ee70ade3ff401e8fcd28e6175c38480370e8201163998ffe807f16ec5e3403d801a068c4b194731f9a24d4384839106662cac71e88cd1a0900ae460866c802b1eec3cb852b0f1500363c987951a25001e063879d008a001c00693f3022e047447c400d800e01143e28015018e0d441da850b0bd2434c99381c70ad9001e0639305018e53f40068045002a017401e802b000e031c0358cb5045a01a46f98c8b044a38943e28351076a1ffc3fe879d06aa042c02f801b008e012c078878b09ee028c33b803f1bc501a656980c316e5017e06383550f8a1e74ab78a1f149501760638351008a1f1406383b50d6a1e741aa828f11c227da006c0450f8a031c1b48251001a4fcc08b811d0179003606394fd0ca600f4003802b018e005402287c50c8e0da4128805d191608b41a887fd0fe60ed411181a106621b6436e869107ce01ac385879d0f1613dc1aa810b1496222433f804704aa28fc006867705fa042202ec79d0c8e1e2c469812306a901160638015008a53f4034803d000e00ac32980cb1916034c198822501b501160639305002a00ac003803d01aa029c022802b007a031c035800700be017407c405f818e0d4401e80070056031c03580b719160ed461b822501a2072406e80af0096011c440805e81bb2094864825706120852068c06b076a143405bc0d30662039a053c02b000e00f402280c729fa031c1a8803d000e00ac06a80c70ffa30dc053809703921e1419180af008604e2057c0c72ade03f41b340a7807a001c01580c7002a035406e87ff0236029c05784ed016d02be003803d0056031c1da80dd015e322c61b8225049e3de414090a322da460c91481ad10f6417c8578fcb2096034481740dd9916194c069833101b6089461b40d586aa031a02fce2500be19dc72a40c3988e09ac62140b7a2620d9c0ee85ef1449005606394fd0029011661b86a51c3d005601e80070056322c05b80d5018e01ac3c8835122be0d5498283a70e1604043e383690342030c0ad8045002a1fac45380dd01c20a0c6ce82d31c4903861019523184a315c14d905881bb09f461b40c3800e031c015806b01aa00f41a8915f260a04043e383690ffe1fcc3fe83a706aa030c0e487568187001c05b802b007a031c035870b13f24b9c5bd8637109e0fb461b827d03fd02de0639305005600f411680d501c2031c003915f06aa030c0228015186e322c1128e55016e3892061c0c706aa042c015803d00d6457c385822d000e030c00a8c371916089416f87770c720372061c02b007a031c035915f0e1608b4070800713f218dc61b8c8b044a)))) (q (q (ReplayFast.packedGroup 6 0x1fcc8f9875706d1002e0008009000e53f4002833106aa0d448af930500221ff43ff801500d6322c06995110392002c108866d05760a7c3998017214a435c02382c91fc500566658008800f00240008005000e332c00a4019a9e201aa004c001003200246a087c50c7e1e7412880b48033001c00080090f8a00140328014801300049828019000200240108005298e0162010c3510ffa0014206802a80330d540004009800200140038009002b02cc70b4009800a1e743dd809706aa01541b48351042e1fcc4b6878a800300040048052801721f447140018012418c665800100161bc40049063010a01a43dd80190c7e52543ec83ed29e215bc0508015007a10f42db802080330024042906327ba15ac3dd806900160064000803529e21f64050856f0bb6342c4d58939139a016c144803d1d0216dc26580368033002400c93dd20c50066000800b253a000400586f10012418c04280750f7616ec00c949507da53c43ec80a10ade027c01e8ccb087a01a4010ccd70dee030200cc009010a15ac83187bb001600d4665828b00d200f4a7884f90ae202842ed86fd1ec204c41b540178c861f1c3e8802c8017002400385488013000400483290016006407a8017284a4a8447a8295089610fc91540198002002400b953708f5005e00493dd0041002600c8017001600a40044019a7e2005e005800904c20082004c017001201c400bc0010016008c3789429002e00cc66595372542035c7148e0d00324214712840d082216e431e86f9143a1fd46758099052e2b72019d3f10047001c70b8ccb0017002c00480710017008c0058001284a191495086ed065208a417780490c8600b4a9b93f10fea0392011c00b27ba017a004d3f10011002e000800b0b1e008c3788a3327e24a84999800901ae0fb47008df309f21fd48428df30b7a38943ef8a1d2ac633ac5dd40238016163c010c0070a2d00662c58e1e8017000400586f100424ccc9f880e28017001c28b80210002001c73c8a9b1dce381470a881b114615bc00c800b03d2132c2668ddd00370c7c3b0400b800e1f2c7028df90036385470c85db0066002a010c0010046008400492a126660fb42068bd5007e33ac71280791be6558c539403fa84a1e143c482d92542104499986f10f3239e43f98099118a0f22011d3f10043001c7da8e051bf22bb401f801b003253c428b401b8ade15e47738b588033001c6fc8e191c0a176c70a861b12664484685800b84323842000c01b00164be400086730036002c0038fb50f96418c01080771466086402e8695210a16f4092819107ca03341ac83ed0422290a005c0010036001c7da800b0b9e01cc00c88250dd227942c684ed05ae21fa00cc0010f96418c0038fb500e600642c5801b0e1a008c014d5370ef5008e00087cb212a00840119499130644844c5894d130a256400d80730ce6418c12f83571a422ecc0ec8029276a04f2039c0010f9601cc84290950042006c0038fb500ee002c51986950b7a2a3c21540738002001c9f88fb480170004039800a80ef28cc7f64073804600040038fb500361f2c2c282e1212a1e843ee8021067216fc5198694804700040038fb5003615bc2ae80231fd900060008053003501a66158cf106fa2c5202dcc27016233b2029cfb720c500d60468c308003000400d8a030069008e2c68566800300d402d86e9003620940298fb701ae279427680d910fe0004011949d11ae0794912402391de400a000c0230001016e01a801900b6006c7db8cfc80b7006c01a8fb71c02014c6f98e1f0f5e322c7148a1d13da016c40f805d210a16f400085cf032236743f0807302ea1b8c27781fd13c63c72000d0851916161409495630001017627086ef00460be425c8091036a48e202dc01b006a3edc70f80531be627b484a87dd00b642142de820d1641016e1ea86ef0046116c23580d71c4a06648014053806a28cc00d40358036001c2c78e16804729ec011400180fe000441a809d0529008e27083d50dde102439082088037006c01190628037016c00d860480530a1c5ef8069111649c200dc01b0052207439187c100ee0222014c01b00b6008401180290112014c01a953700ba2b9c521878f0e1a162c09e87a312c61be4082896f01f6061a029c029016e0222014c05b011200d4011805b0112008435880290b7616dc2dc807b00a6090420486ef0b6a008453b8ded2a6e029c6f7402980b6006c04486b100421e3c014808b00a61f3c4c2953700ba2b9c521896281171ac420683b7042213441ba40298112016c010801b0d6200a4029953700ba0732014c021081a02bc108805d1485006e044808b0dd222e4011909500b6022404580a30dd2035c0618021003602941088cf118be26ea00dc05b0112022c05186e901ae030c014801b0dd228440108cf10aee176c4dd88310dee317c26593311eb64e1c15a93592449028e011909500b60e04044808b0dd2008406b80c30146123c05e40c38f321f14126863f21f902f601080a300a633944c28983123e1e843ee83810f1e162c5898b1526c613e42ed89bb068a152c33e897881470e04206858b162a08444dd87010279022e0518089004602dc0459094816f016c2da85b72a221a52045c05b0f421f740518089004200d45738105029e37c40458dec8147008c84a805b0112028c01a80210e1a) (q (ReplayFast.packedGroup 6 0x1bec01e40458b2a005a021c4cd007500fe4108016807700940008b87005e0094679402f804a2c5c0028027004a3342013c0250002009c6a7402b8b2a004a013c027000200bc01d803f0fba00ac3c88043008a15e43d585db0092352c02690e51746259410f404d800231a42bc879119921684115927d28e61fac490815902ca22f403e854c8087011400b803f005e009c00085790086208437683a3009a0e9c0568a310b8a352a026c7910fba258a021c03f057e00bc0218017229e00fc01385790f2200bc00080490b2a352a021c791000201340218a2b145e355c6a980630259010e0268043000a0004664404d8002355c0548d528087000460d403f802e53c401f403b802e53c401d803f8002356a01dc03b000200fc3c987951a964394664403f802e00bc0138001007e05640b7804d0086000466480170bb61eac028828b1a950146724954a809b0004013803f02de00ec01790e51a96011c6a68049815a02aa023cccb002d00fe01f8045802e0004021cccb1a9900fe00b802f004e00042bc85db0f56186c49a8937122a248c1458d4b0762516201dc017051600ec0128203002e53c40178027000235246a58ba31ab61e4c08881ef0fba010ca7e8129007e5092021cba312ca1b1c634403b8076005ca78802f0002352c6ad879300863324a7e896518d2546c31b863f0c823554855915f15ba0a6c6a14043802e53c40008027174607bc01d8d4b0222009410183410252546c01fc0011ab61e1431f864127b642ac022403b8516005a017c017004a004c2dc80012a923522015c0011aa100a6224825a804f000457a40258b1e005a00fc001003d005e0148016803f2e54571401d84ca05e45ff40158f22264a009c01d0b36004c00a86c3004e0d5c012822f0136007ca7893db0d1a1edc017805100ae2344380819c803b166c00a86c3004e0d5c012822f14ee007ca788027067e166c00980150d861a3404d802f003900562cd80150dca00ac38a803b004e00fc1b9848e8077400440d83188057166c3618027002a08bc346846b0dca1fa41e180430dee214c36d85d7052e25ec90c93fc804f000401d401d85361bec3f4839902be23443b689ad27ad004e00e8013003d007600e85b70026000477f8005025d0076009859b00024c145494013a336011c2cd83bf0026005400e818301de264200ec0470056166c00a8013012a1bcc1df80ff0716486c00e8027025500ae015859a8077158c6a5402b877e0d4200acca9072a376a009c01313860054009832500561a2c31e80010efa00144f9833b29e238ec2cd87f50d4e187c0d180490d42175c01d8943129a257441c884b14c208dc35f888710b21d2c44f84a5095623ec30680df0bbe021a01dc7ad0b361f8c3f389a912fa4f5c27b9393005f0f0c1174013a9e20054002859b00761d840098463005e166c04a83bf0b6a05fc13c89910382411c80192008077166c04a85b5000a0efc26b803b018a05fc13c89910382411c801812b115e0074a6c403b89ae00be4978862805753c43db80150b361e5c2da803b009a2aec02987890c96192413780bb019200ac062802e80574024183802a80a71a5c34d84c719c1013616d859a8077166c24188710b6a166c0008015007650a43db80050f2e1f8c3f388af064a068c4e1877d13e638ec31d87ad06761bec026878b0fa613dc047897912d20b944b789a512b60c4c3a688071f9e183423b8dda809b400c3db83bf00a623f201dc8710f6e0efc3cb803b0c9201340c0802d00a7023c55182bc809b1e241df83e9132216c417581df08c624ba01dc3bf0f161f4c2d2808f03260b940ef8206805f10cc30340158002166c1df87970b6a1b9c9998885103600bc3db8647097e005401d95690db900ee37382a705561f4c1df808f05de1e2c46f85a5037d005601786470b6a1b9c002859b077e400c026832700a624bc16884f702fe068c4e1877d13e638eca13935d0b5e00ec29f808f108a0bb414b86d300aa005432b8655216a1d048594015802a196485d90af100a42e202ac7e90846232c9fe822e805f00142cd802f00aa013637383bf05de0ba4047804c80ab00142cd8313064e014c27b878900aa11ac42982d1097a004a02ac7e30fce068c4e1877d13e638ec34587ad06761bf431c86a125bd014e804911b08da24ba017c6e70b36175c024846b05c61e24049802e80931f8c3f381a313861df44f98e3b0d161eb419d86390d424f9c5d989a5127e25e4885851908fa375a023c7971042011c024859b0b6a0c0a024c59b022a1bac9f640478b360efc8cd40438f5a1fa41e18809134a23249fe81d7073500fe67785b719e5008e0118b1a807b176c78d84d4801b1e44006403590be1a12019c6fd0f5a44844a38a1506ba0c52014c005005100ae23884c308810086010802980020752010c1e9000205bc0b280292372010c1738021201500a60ac8001257207a405c80eb01da00a4225802114ca40b47d79035206e0b3c13a847f0b2e548c6088863184d00a6000815902de059481d91b52015008e5e481ef1c0d00862c8814d029602e49794017800227ba00ad10721de2014884401183362eca005c5710bb616dc27c84d51ec226944d5891512720544a2c400995ae0c5c58f4007983604d46154001801200049b480068013000400380090f8e00141a8800b0ffa) (ReplayFast.packedGroup 5 0x2b8c3ca801500662c6c8a7856f03a2015202fc5b90026014c588404f802e001402c800715c61e54a78802500762c8c01e8b1b009e017c2dc80130b762c445108ab0809f005c002805929e2001c5918ae3007a2c6c37e8349009d017e00b812d00ab332c028403d807a005a027d5370e6642da01ac0171996453c3ec8457228e013c3c393a10069013615480be8093331c00b40318d9213e44898021923e44842ed804880331ea43d58dfa80132a1c00b40078006001600080171996018c0048005158a00240028007009a009400280190042407c94f93f30405006600b804d1e6e3ccc002802500aa002400c815d0d7a05c44ef8f6703d2080c826818d077a06cc0d381b113d2405c7d790190062033c03385ad0b5e20fc420851108be21a4426805f02f6020c04083ab059901360008019000a457c0264065a28e005a031d37d06a901868a7801680930124405402da00616b4288802c80bf001461a405980062c7a019c6a10065015e3ea801680a32c540048051000501560048c2c80a701149e8404d80121d3a025c8f70b5501261af87b2808320843ea87851ce900d63f885aa801f003c0018b12801f00140048c28801753c400b400980960d4402583bb04be000401a93ab00960104a9f80490016009c1bb800f15ae002484e90d104f63f6c95c8f848093012c005825f00920d42020c02706ee010400c8ae2806b009c01a835d04c609c48574035806a018455c4035804e0ddc0208ae3003201347c0802706ee097c0008035274a4a6400790c6806b013401a8026809b2ae4013837700822b8c13e800b004e097c76880eb06620d841dd896b06a5002e0058016805f13e42ed87648017009c1bb800b16322a1c58d86a5009600645918821000200bc8a387d50f722c542ed80568017009c00b800b06e1012e020800315c501261dd83308083097c02a400b9042002a01ec04b2309007e001801e8017531c3ea4003802e000c95e85950076009c1b9801700064f6c3da8cff0f7233c430480530b4e33bc00980488007009c1b9801719f600f4a788cff00161bdc37d86fd19f2000c67b400b8076009c1b9801729e233fc6658cf10bb604d4029803d1ec2002c27b94a119dd00f60138373002e00f46658cf0807b009c1b98017007a53c467f403d807615e4013837319f633b4266860900821f742ed803d009a099c4e6805919f20f0c49a876719b6258c36182b0805b4594016405d994a0d243ee80330029016e41086ed136d01662bc8d6e80af0014562823500ae0d443fe937880af43340e9803480ab00045ca40538ade009c1b98017113a00ec2bc8cf106ee01460028c2a809b))) (q (q (ReplayFast.packedGroup 4 0xcec02987950c7200bc007403580c2008e0028003163500760028058802301540028011004600ec02c84cb006e017c002801d0d42016a011c001099601943f880310f0e018c01a843f002216b48ae85ab00de01b43f980550092009401b80611bf6381c845801d00820e7c36181890e8e008c476901d055e013419a401180c60fb402a804900be018400285d70006016458c8b1b00222c8a031c00500aa132c03287ef0fe2018422793a1092a010a02dc003163100de030804900ca00c401b805b0fe21e1c8269047209a0d6c2d585ad03b623cc9d183048097121c0838a130095010e001804280bf013c018806500aa018401b87850fde19b4014c00500065094a8d8029002a010e02c8043162100a62438dbd005101060038b5c802f010400b405b913a005a02ad2bd002d013e77380168093451400b40378fb6005a019c7b7002d00c63ec80168057000401080371aa5008601085db0c05005600b8007000a007c5718795002a002c02d92bd0092009401d8ad70ade014459183af0056074200ac017000e0014571804f16320164a788027164600541a48ca51636453c0188595001d00c600b8005000e2b8c0278b19004e0164a788b23002a0d246528b1b229e15bc1a5803b199600c40284015802e53c4012803b000a009c591805f0fba) (ReplayFast.packedGroup 3 0x132c01587dd00a2003c58f87ab0bb613e41028ab1012200bc80683af15ae006c35b8183005900be3ee80391a12043c58e402b80162c8a010c011008a011c0058b23002215bc0138051001e13e4010401f804a00440228013008e00ec00580090ade00140218003001e2c8c0288b1916220fc49c68ff2802b001400f4011800a007c01280150a2a004c02a804900220184002802f09f2000c02c803b164615c4015402f808e014200ac0310f0e01943f8804f004a011c008801500c20154024800f00a614cc243844904b603cc0254011808e017c02a8049000a00c43cf8011006a000c01d802700862b8c0288b231632)) (q (ReplayFast.packedGroup 2 0x14571801100320034009856f0676006c00e8b1b0c7200fc00987dd00a22c5c00784f9038a25e41f883a30dd62c4200ec00500b5006e0028023003a016c0028ae30d420172005c0450021001e003802a80130014001801f000a0044022800d004a004c023803b0066015c3f887ef0012002c2b78ae30042) (ReplayFast.packedGroup 1 0x20054001803d004a005c00287ef00ae1e14014866a800b000c01e801500222844074866e8007011c0028003004a002c0048007004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41149 : (runProg 6 (evenMask 217) (s41149,get4 s41149 0) p41149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h76 h82 h89 h95 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s41149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 (R Z3210 u125 125) 126),(R Z7084 u82 82),(R u1 Z4 1)⟩,⟨(R Z806 u76 76),Z4215,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1741 100),Z5045,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u109 Z2443 109),(R (R Z5623 u32 32) u96 96),(R u109 Z2443 109),(R u109 Z2443 109)⟩⟩,⟨⟨Z268,Z3475,Z7479,Z268⟩,⟨(R u28 Z987 28),Z4570,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1942,(R (R Z5240 u32 32) u96 96),Z1942,Z1942⟩,⟨Z2634,Z5780,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z422 65),Z3674,(R Z7793 u95 95),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R Z4809 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z5363,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2836,Z6043,Z2836,Z2836⟩⟩,⟨⟨(R u109 Z632 109),Z3854,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1410 28),Z4932,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2258,Z5495,Z2258,Z2258⟩,⟨(R u121 Z2951 121),(R Z6816 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z3301 126),Z7195,(R u65 Z25 65)⟩,⟨Z873,Z4290,Z873,Z873⟩,⟨Z1782,(R (R Z5102 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2485,(R (R Z5646 u32 32) u96 96),Z2485,Z2485⟩⟩,⟨⟨(R u7 Z302 7),Z3530,(R Z7518 u82 82),(R u7 Z302 7)⟩,⟨Z1049,Z4690,Z1049,Z1049⟩,⟨Z1977,Z5271,Z1977,Z1977⟩,⟨Z2667,Z5805,Z2667,Z2667⟩⟩,⟨⟨Z485,Z3718,Z485,Z485⟩,⟨Z1209,(R (R (R Z4836 u32 32) u76 76) u96 96),Z1209,Z1209⟩,⟨Z2157,Z5388,Z2157,Z2157⟩,⟨Z2859,Z6142,Z2859,Z2859⟩⟩,⟨⟨Z676,Z3880,Z676,Z676⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z4952,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,⟨(R u109 Z2330 109),Z5541,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u57 Z3019 57),Z6894,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R Z7264 u95 95),(R u65 Z62 65)⟩,⟨Z943,(R (R Z4427 u32 32) u96 96),Z943,Z943⟩,⟨(R u100 Z1849 100),Z5151,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2538 121),Z5732,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3583,(R Z7586 u116 116),(R u71 Z328 71)⟩,⟨Z1077,(R Z4751 u76 76),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z5308,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2741 u54 54),Z5850,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z531,Z3778,Z531,Z531⟩,⟨Z1288,(R Z4869 u76 76),Z1288,Z1288⟩,⟨Z2194,Z5417,Z2194,Z2194⟩,⟨Z2884,(R Z6315 u95 95),Z2884,Z2884⟩⟩,⟨⟨Z703,(R Z3990 u76 76),Z703,Z703⟩,⟨(R Z1547 u96 96),(R (R Z4981 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u62 Z2368 62),Z5571,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u121 Z3057 121),(R Z6937 u95 95),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨Z141,Z3425,(R Z7414 u95 95),Z141⟩,⟨Z971,(R (R Z4459 u32 32) u96 96),Z971,Z971⟩,⟨(R Z1897 u45 45),Z5198,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2584,Z5755,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z361 71),Z3632,Z7673,(R u71 Z361 71)⟩,⟨Z1112,(R Z4785 u76 76),Z1112,Z1112⟩,⟨(R u100 Z2067 100),Z5334,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2800 126),Z5871,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u28 Z556 28),Z3809,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1349 28),(R Z4897 u76 76),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2235,Z5459,Z2235,Z2235⟩,⟨(R Z2929 u116 116),(R Z6734 u82 82),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z742 71),Z4094,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5015,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2423 u45 45),(R (R Z5604 u32 32) u96 96),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6990 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3233 u64 64),Z7112,(R u1 Z10 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4233,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1750 100),Z5052,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2454,(R (R Z5634 u32 32) u96 96),Z2454,Z2454⟩⟩,⟨⟨Z284,Z3500,(R Z7486 u116 116),Z284⟩,⟨Z1002,Z4582,Z1002,Z1002⟩,⟨(R Z1950 u54 54),(R (R Z5244 u32 32) u96 96),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2652,Z5784,Z2652,Z2652⟩⟩,⟨⟨(R Z436 u89 89),Z3689,(R Z7817 u116 116),(R Z436 u89 89)⟩,⟨(R u71 Z1161 71),(R Z4816 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5369,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2846,Z6074,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z644 109),Z3861,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R u28 Z1419 28) u32 32),Z4937,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u100 Z2270 100),Z5505,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2961 121),Z6835,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R Z7200 u116 116),(R u65 Z32 65)⟩,⟨Z881,Z4310,Z881,Z881⟩,⟨(R Z1790 u36 36),(R (R Z5117 u32 32) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2498,(R (R Z5650 u32 32) u96 96),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z308 7),Z3545,(R (R Z7532 u82 82) u95 95),(R u7 Z308 7)⟩,⟨Z1054,Z4711,Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z5276,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2673,Z5814,Z2673,Z2673⟩⟩,⟨⟨(R Z489 u76 76),Z3752,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1221,(R Z4852 u76 76),Z1221,Z1221⟩,⟨Z2162,Z5402,Z2162,Z2162⟩,⟨Z2864,Z6158,Z2864,Z2864⟩⟩,⟨⟨Z680,Z3884,Z680,Z680⟩,⟨(R u62 Z1507 62),Z4959,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u109 Z2339 109),Z5547,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u57 Z3029 57),Z6898,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R Z7314 u82 82),(R u65 Z68 65)⟩,⟨Z948,(R (R Z4435 u32 32) u96 96),Z948,Z948⟩,⟨(R u100 Z1857 100),Z5164,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2547 121),Z5736,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3591,Z7615,(R u71 Z332 71)⟩,⟨Z1082,(R Z4761 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R (R Z5314 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2748,Z5855,Z2748,Z2748⟩⟩,⟨⟨(R Z541 u76 76),Z3786,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1299 28),(R Z4874 u76 76),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2207,(R (R Z5432 u32 32) u96 96),Z2207,Z2207⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6343 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4021 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1576 u32 32),(R (R Z4986 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5577,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3069,(R Z6955 u82 82),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3441,(R Z7432 u116 116),(R Z165 u36 36)⟩,⟨(R u28 Z975 28),(R (R Z4466 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1903,(R (R Z5209 u32 32) u96 96),Z1903,Z1903⟩,⟨(R (R Z2608 u82 82) u116 116),Z5760,(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z3644,(R Z7732 u116 116),(R u71 Z365 71)⟩,⟨(R Z1125 u82 82),(R Z4792 u76 76),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z2071,Z5338,Z2071,Z2071⟩,⟨(R u126 Z2809 126),Z5962,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u28 Z562 28),Z3824,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u95 95),(R (R Z4908 u32 32) u96 96),(R (R (R Z1389 u89 89) u92 92) u95 95),(R (R (R Z1389 u89 89) u92 92) u95 95)⟩,⟨Z2239,Z5464,Z2239,Z2239⟩,⟨(R u57 Z2937 57),Z6760,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z758,Z4107,Z758,Z758⟩,⟨(R u65 Z1704 65),Z5019,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u109 Z2428 109),(R (R Z5610 u32 32) u96 96),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u62 Z3193 62),(R (R Z7007 u95 95) u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3258 u125 125),Z7167,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4249,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1754 100),(R (R Z5060 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2461,(R (R Z5638 u32 32) u96 96),Z2461,Z2461⟩⟩,⟨⟨Z291,Z3506,(R Z7497 u82 82),Z291⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z4654,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨Z1957,Z5261,Z1957,Z1957⟩,⟨Z2658,Z5788,Z2658,Z2658⟩⟩,⟨⟨Z453,Z3696,(R Z7844 u116 116),Z453⟩,⟨(R u71 Z1174 71),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5375,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2851,Z6109,Z2851,Z2851⟩⟩,⟨⟨Z654,Z3868,Z654,Z654⟩,⟨Z1450,Z4942,Z1450,Z1450⟩,⟨(R u100 Z2276 100),(R (R Z5512 u32 32) u96 96),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6885,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,Z7224,(R u1 Z36 1)⟩,⟨Z917,Z4330,Z917,Z917⟩,⟨(R u100 Z1797 100),(R (R Z5122 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2504,Z5711,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z315 7),Z3550,(R (R Z7538 u82 82) u95 95),(R u7 Z315 7)⟩,⟨Z1062,(R (R (R Z4738 u32 32) u76 76) u96 96),Z1062,Z1062⟩,⟨(R u7 Z1995 7),Z5296,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2681,Z5841,Z2681,Z2681⟩⟩,⟨⟨Z493,Z3756,Z493,Z493⟩,⟨(R Z1230 u96 96),(R Z4859 u76 76),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2177,Z5407,Z2177,Z2177⟩,⟨Z2869,Z6175,Z2869,Z2869⟩⟩,⟨⟨Z689,Z3911,Z689,Z689⟩,⟨(R u62 Z1519 62),Z4969,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5552,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u57 Z3033 57),Z6919,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3382,Z7336,(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R (R Z4446 u32 32) u96 96),Z958,Z958⟩,⟨(R u100 Z1866 100),Z5181,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2556,Z5741,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z336 7),Z3596,(R Z7634 u95 95),(R u7 Z336 7)⟩,⟨Z1093,(R Z4765 u76 76),Z1093,Z1093⟩,⟨(R Z2053 u36 36),Z5321,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2758,Z5860,Z2758,Z2758⟩⟩,⟨⟨Z547,Z3795,Z547,Z547⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),(R Z4886 u76 76),(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨Z2220,(R (R Z5437 u32 32) u96 96),Z2220,Z2220⟩,⟨Z2908,(R Z6590 u95 95),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z719 7),(R Z4035 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R (R Z4990 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z5583,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3103,Z6976,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3454,(R Z7442 u116 116),(R Z188 u76 76)⟩,⟨(R u28 Z979 28),Z4531,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1920 u69 69),Z5218,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2613,Z5771,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z369 71),Z3651,(R Z7775 u95 95),(R u71 Z369 71)⟩,⟨Z1129,(R Z4797 u76 76),Z1129,Z1129⟩,⟨(R u100 Z2075 100),(R (R Z5343 u32 32) u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z2816 126),Z6018,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u28 Z566 28),Z3828,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1396 28),Z4915,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2243,Z5469,Z2243,Z2243⟩,⟨(R u57 Z2942 57),Z6789,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z773,(R (R Z4138 u32 32) u96 96),Z773,Z773⟩,⟨Z1729,Z5027,Z1729,Z1729⟩,⟨Z2433,(R (R Z5614 u32 32) u96 96),Z2433,Z2433⟩,⟨(R u126 Z3202 126),Z7031,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3263 u95 95) u125 125),Z7185,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4263 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,Z5082,Z1758,Z1758⟩,⟨(R Z2475 u64 64),(R (R Z5642 u32 32) u96 96),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R Z295 u69 69),Z3522,(R Z7509 u82 82),(R Z295 u69 69)⟩,⟨Z1027,Z4679,Z1027,Z1027⟩,⟨Z1973,Z5266,Z1973,Z1973⟩,⟨(R Z2662 u116 116),Z5800,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z473,Z3712,Z473,Z473⟩,⟨(R Z1203 u32 32),(R (R (R Z4832 u32 32) u76 76) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2141,Z5379,Z2141,Z2141⟩,⟨Z2855,Z6118,Z2855,Z2855⟩⟩,⟨⟨Z663,Z3876,Z663,Z663⟩,⟨Z1469,Z4948,Z1469,Z1469⟩,⟨(R Z2291 u76 76),(R (R Z5517 u32 32) u96 96),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6889,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,(R Z7260 u95 95),(R u1 Z40 1)⟩,⟨Z938,(R (R Z4370 u32 32) u96 96),Z938,Z938⟩,⟨Z1817,(R (R Z5126 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u57 Z2509 57),Z5715,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3568,(R (R Z7564 u82 82) u116 116),(R u71 Z320 71)⟩,⟨(R Z1073 u69 69),(R Z4746 u76 76),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2010 71),Z5301,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2691 u36 36),Z5846,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z515,Z3762,Z515,Z515⟩,⟨(R Z1234 u96 96),(R Z4864 u76 76),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2187,Z5413,Z2187,Z2187⟩,⟨Z2875,Z6214,Z2875,Z2875⟩⟩,⟨⟨Z699,Z3951,Z699,Z699⟩,⟨(R u126 Z1536 126),Z4976,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2362 62),Z5567,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u121 Z3047 121),Z6928,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3388,(R Z7399 u82 82),(R u71 (R u65 Z115 65) 71)⟩,⟨Z967,(R (R Z4454 u32 32) u96 96),Z967,Z967⟩,⟨(R (R u100 Z1870 100) u116 116),Z5189,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2570,Z5748,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z341 7),Z3611,(R Z7652 u95 95),(R u7 Z341 7)⟩,⟨(R Z1102 u54 54),(R Z4773 u76 76),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2058,Z5326,Z2058,Z2058⟩,⟨(R Z2767 u125 125),Z5866,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u28 Z552 28),Z3803,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1342 28),(R Z4892 u76 76),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2230,(R (R Z5441 u32 32) u96 96),Z2230,Z2230⟩,⟨(R Z2925 u116 116),Z6713,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z725 7),Z4062,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5007,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2406,(R (R Z5599 u32 32) u96 96),Z2406,Z2406⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6980 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3469,(R Z7457 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨Z983,Z4547,Z983,Z983⟩,⟨Z1929,Z5234,Z1929,Z1929⟩,⟨Z2621,Z5775,Z2621,Z2621⟩⟩,⟨⟨(R u1 Z389 1),Z3666,(R Z7788 u95 95),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z4803 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R (R Z5348 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2826,Z6031,Z2826,Z2826⟩⟩,⟨⟨(R Z621 u45 45),Z3835,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 Z1403 28),Z4926,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2249,Z5479,Z2249,Z2249⟩,⟨(R u57 Z2946 57),(R (R Z6804 u82 82) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z783 u32 32),Z4195,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1736 u36 36),Z5038,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u109 Z2438 109),(R (R Z5619 u32 32) u96 96),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R u126 Z3206 126),(R Z7073 u95 95),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,(R Z7089 u82 82),(R u1 Z5 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z4219,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1743,Z5047,Z1743,Z1743⟩,⟨Z2444,(R (R Z5624 u32 32) u96 96),Z2444,Z2444⟩⟩,⟨⟨Z269,Z3489,(R Z7481 u116 116),Z269⟩,⟨(R u28 Z988 28),Z4574,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1945 u54 54),(R (R Z5241 u32 32) u96 96),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2635,Z5781,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z424 65),Z3675,(R (R Z7794 u95 95) u116 116),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R Z4811 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5366,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2838,Z6050,Z2838,Z2838⟩⟩,⟨⟨(R u109 Z635 109),Z3858,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1414 28),Z4933,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2261,Z5497,Z2261,Z2261⟩,⟨(R u121 Z2952 121),Z6823,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z3302 126),Z7197,(R u65 Z26 65)⟩,⟨Z875,Z4298,Z875,Z875⟩,⟨(R Z1787 u36 36),Z5111,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2487,(R (R Z5647 u32 32) u96 96),Z2487,Z2487⟩⟩,⟨⟨(R u7 Z304 7),Z3531,(R (R Z7520 u82 82) u116 116),(R u7 Z304 7)⟩,⟨Z1050,Z4691,Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z5272,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2668,Z5809,Z2668,Z2668⟩⟩,⟨⟨Z486,Z3719,Z486,Z486⟩,⟨Z1212,(R (R (R Z4837 u32 32) u76 76) u96 96),Z1212,Z1212⟩,⟨Z2159,Z5397,Z2159,Z2159⟩,⟨Z2860,Z6150,Z2860,Z2860⟩⟩,⟨⟨Z677,Z3881,Z677,Z677⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z4953 u32 32) u96 96),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u109 Z2332 109),Z5542,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u57 Z3020 57),Z6895,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R Z7288 u116 116),(R u65 Z63 65)⟩,⟨Z944,(R (R Z4430 u32 32) u96 96),Z944,Z944⟩,⟨(R u100 Z1851 100),Z5155,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2541 121),Z5733,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3585,(R Z7597 u95 95),(R u71 Z329 71)⟩,⟨Z1078,(R Z4754 u76 76),Z1078,Z1078⟩,⟨(R u71 Z2019 71),Z5309,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2743 u54 54),Z5851,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z535,Z3780,Z535,Z535⟩,⟨(R u28 Z1290 28),(R Z4870 u76 76),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2196,(R (R Z5418 u32 32) u96 96),Z2196,Z2196⟩,⟨Z2885,Z6330,Z2885,Z2885⟩⟩,⟨⟨Z704,(R (R (R Z3997 u32 32) u76 76) u96 96),Z704,Z704⟩,⟨Z1566,(R (R Z4982 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5572,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R u121 Z3058 121),Z6942,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨Z162,Z3427,Z7417,Z162⟩,⟨(R u28 Z972 28),(R (R Z4461 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u109 Z1899 109),Z5203,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2585 u54 54),Z5756,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z362 71),Z3633,Z7675,(R u71 Z362 71)⟩,⟨Z1118,(R (R (R Z4786 u32 32) u76 76) u96 96),Z1118,Z1118⟩,⟨(R u100 Z2068 100),Z5335,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2803 126),Z5872,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z557,Z3818,Z557,Z557⟩,⟨Z1358,(R Z4899 u76 76),Z1358,Z1358⟩,⟨Z2236,Z5460,Z2236,Z2236⟩,⟨(R Z2930 u116 116),(R Z6739 u95 95),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z746 71),Z4098,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5016,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2425 u45 45),(R (R Z5606 u32 32) u96 96),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R u62 Z3182 62),Z6991,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3234 u64 64),(R Z7141 u95 95),(R u1 Z12 1)⟩,⟨Z811,Z4239,Z811,Z811⟩,⟨(R u100 Z1751 100),Z5053,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2455,(R (R Z5635 u32 32) u96 96),Z2455,Z2455⟩⟩,⟨⟨Z288,Z3501,(R Z7490 u82 82),Z288⟩,⟨(R (R Z1017 u82 82) u92 92),Z4602,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1951,(R (R Z5245 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2655,Z5785,Z2655,Z2655⟩⟩,⟨⟨Z440,Z3690,Z7824,Z440⟩,⟨(R u71 Z1165 71),(R Z4822 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5371,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2848,Z6082,Z2848,Z2848⟩⟩,⟨⟨(R Z646 u69 69),Z3862,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1447,Z4938,Z1447,Z1447⟩,⟨Z2271,Z5506,Z2271,Z2271⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z6852 u95 95),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3318,(R Z7202 u82 82),(R u65 Z33 65)⟩,⟨Z882,(R (R Z4317 u32 32) u96 96),Z882,Z882⟩,⟨Z1791,(R (R Z5118 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2501,(R (R Z5651 u32 32) u96 96),Z2501,Z2501⟩⟩,⟨⟨(R u7 Z309 7),Z3546,(R (R Z7533 u82 82) u95 95),(R u7 Z309 7)⟩,⟨Z1056,Z4715,Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z5281,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2675,Z5816,Z2675,Z2675⟩⟩,⟨⟨(R Z490 u76 76),Z3753,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1224,(R Z4853 u76 76),Z1224,Z1224⟩,⟨Z2164,Z5403,Z2164,Z2164⟩,⟨Z2865,Z6159,Z2865,Z2865⟩⟩,⟨⟨Z683,Z3885,Z683,Z683⟩,⟨(R u62 Z1509 62),Z4960,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5548,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u57 Z3030 57),(R Z6899 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3372,(R (R Z7318 u82 82) u116 116),(R u65 Z70 65)⟩,⟨Z950,(R (R Z4441 u32 32) u96 96),Z950,Z950⟩,⟨(R u100 Z1859 100),Z5172,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2548 121),Z5737,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3593,Z7624,(R u71 (R Z333 u69 69) 71)⟩,⟨Z1084,(R Z4762 u76 76),Z1084,Z1084⟩,⟨Z2030,Z5316,Z2030,Z2030⟩,⟨Z2749,Z5856,Z2749,Z2749⟩⟩,⟨⟨(R Z543 u76 76),Z3787,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1300 28),(R Z4875 u76 76),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2210,(R (R Z5433 u32 32) u96 96),Z2210,Z2210⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6379 u82 82),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4023 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1578 u32 32),(R (R Z4987 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2386 126),Z5579,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3071,(R (R Z6957 u82 82) u116 116),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3443,Z7437,(R Z166 u36 36)⟩,⟨Z976,(R (R Z4467 u32 32) u96 96),Z976,Z976⟩,⟨(R u109 Z1905 109),Z5211,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2610 u82 82) u116 116),Z5768,(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3645,(R Z7769 u95 95),(R u71 Z366 71)⟩,⟨Z1126,(R Z4793 u76 76),Z1126,Z1126⟩,⟨Z2072,Z5339,Z2072,Z2072⟩,⟨(R u126 Z2812 126),Z5978,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u28 Z563 28),Z3825,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u95 95),Z4910,(R (R (R Z1390 u89 89) u92 92) u95 95),(R (R (R Z1390 u89 89) u92 92) u95 95)⟩,⟨Z2240,Z5466,Z2240,Z2240⟩,⟨(R u57 Z2938 57),Z6761,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z762,Z4111,Z762,Z762⟩,⟨Z1706,Z5020,Z1706,Z1706⟩,⟨(R u109 Z2429 109),(R (R Z5611 u32 32) u96 96),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R (R u62 (R Z3194 u54 54) 62) u64 64),(R Z7025 u116 116),(R (R u62 (R Z3194 u54 54) 62) u64 64),(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3259 u95 95) u125 125),(R Z7168 u116 116),(R u1 Z16 1)⟩,⟨(R u1 Z828 1),Z4251,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1755,Z5067,Z1755,Z1755⟩,⟨Z2463,(R (R Z5639 u32 32) u96 96),Z2463,Z2463⟩⟩,⟨⟨Z292,Z3517,(R (R Z7499 u82 82) u116 116),Z292⟩,⟨(R (R Z1021 u92 92) u116 116),Z4658,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1963,Z5262,Z1963,Z1963⟩,⟨Z2659,Z5796,Z2659,Z2659⟩⟩,⟨⟨Z456,Z3707,(R Z7846 u116 116),Z456⟩,⟨Z1182,(R (R (R Z4828 u32 32) u76 76) u96 96),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5376,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2852,Z6110,Z2852,Z2852⟩⟩,⟨⟨Z655,Z3873,Z655,Z655⟩,⟨Z1458,Z4945,Z1458,Z1458⟩,⟨(R u100 Z2279 100),(R (R Z5514 u32 32) u96 96),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6886,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,(R Z7225 u116 116),(R u1 Z37 1)⟩,⟨Z921,Z4350,Z921,Z921⟩,⟨(R u100 Z1799 100),(R (R Z5123 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2505,Z5712,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z316 7),Z3551,(R Z7541 u82 82),(R u7 Z316 7)⟩,⟨Z1064,(R Z4741 u76 76),Z1064,Z1064⟩,⟨(R u7 Z1996 7),Z5297,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2684,Z5843,Z2684,Z2684⟩⟩,⟨⟨Z500,Z3758,Z500,Z500⟩,⟨Z1231,(R Z4861 u76 76),Z1231,Z1231⟩,⟨Z2183,Z5408,Z2183,Z2183⟩,⟨Z2872,(R Z6197 u95 95),Z2872,Z2872⟩⟩,⟨⟨Z691,Z3935,Z691,Z691⟩,⟨(R u62 Z1520 62),Z4972,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5557,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u57 Z3034 57),Z6920,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3384,Z7337,(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R (R Z4447 u32 32) u96 96),Z961,Z961⟩,⟨(R (R u100 Z1867 100) u116 116),Z5184,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2560,Z5742,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z338 7),Z3606,Z7639,(R u7 Z338 7)⟩,⟨(R Z1098 u54 54),(R Z4766 u76 76),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2055 u36 36),Z5322,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2761,Z5861,Z2761,Z2761⟩⟩,⟨⟨Z548,Z3799,Z548,Z548⟩,⟨(R (R Z1337 u89 89) u92 92),(R Z4887 u76 76),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2222,(R (R Z5438 u32 32) u96 96),Z2222,Z2222⟩,⟨Z2914,(R Z6597 u95 95),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z720 7),(R Z4039 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5002,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2393 126),Z5584,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R Z3118 u116 116),Z6977,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3455,(R Z7453 u95 95),(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,Z4539,Z980,Z980⟩,⟨Z1924,Z5221,Z1924,Z1924⟩,⟨Z2616,Z5772,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z370 71),Z3661,(R Z7778 u95 95),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R Z4798 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,(R (R Z5345 u32 32) u96 96),Z2076,Z2076⟩,⟨(R u126 Z2818 126),(R Z6023 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z599,Z3829,Z599,Z599⟩,⟨(R u28 Z1397 28),Z4919,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2245,Z5471,Z2245,Z2245⟩,⟨(R u57 Z2943 57),(R Z6793 u82 82),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z776,Z4167,Z776,Z776⟩,⟨Z1731,Z5028,Z1731,Z1731⟩,⟨Z2434,(R (R Z5615 u32 32) u96 96),Z2434,Z2434⟩,⟨(R u126 Z3203 126),Z7038,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3291 126),Z7189,(R u65 Z21 65)⟩,⟨(R (R Z859 u82 82) u89 89),Z4274,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1763,(R (R Z5089 u32 32) u96 96),Z1763,Z1763⟩,⟨(R Z2477 u64 64),(R (R Z5643 u32 32) u96 96),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R Z296 u69 69),Z3524,(R (R Z7510 u82 82) u116 116),(R Z296 u69 69)⟩,⟨Z1032,Z4682,Z1032,Z1032⟩,⟨Z1974,Z5267,Z1974,Z1974⟩,⟨(R Z2663 u116 116),Z5801,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z476,Z3713,Z476,Z476⟩,⟨(R Z1204 u32 32),(R (R (R Z4833 u32 32) u76 76) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2147,Z5380,Z2147,Z2147⟩,⟨Z2856,Z6126,Z2856,Z2856⟩⟩,⟨⟨Z664,Z3877,Z664,Z664⟩,⟨Z1470,Z4949,Z1470,Z1470⟩,⟨(R u109 Z2323 109),(R (R Z5518 u32 32) u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6890,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3337,(R Z7261 u95 95),(R u1 Z42 1)⟩,⟨Z940,(R (R Z4371 u32 32) u96 96),Z940,Z940⟩,⟨(R u100 Z1845 100),Z5138,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2512 57),Z5716,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3569,(R (R Z7566 u82 82) u116 116),(R u71 Z321 71)⟩,⟨(R Z1074 u69 69),(R Z4747 u76 76),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2012 71),Z5302,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2719,Z5847,Z2719,Z2719⟩⟩,⟨⟨Z517,Z3763,Z517,Z517⟩,⟨(R u57 Z1239 57),(R Z4865 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,Z5414,Z2188,Z2188⟩,⟨Z2876,Z6298,Z2876,Z2876⟩⟩,⟨⟨Z700,Z3959,Z700,Z700⟩,⟨(R u126 Z1544 126),Z4977,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 Z2364 62),Z5568,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u121 Z3048 121),Z6931,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3390,(R Z7405 u82 82),(R u71 (R u65 Z125 65) 71)⟩,⟨Z968,(R (R Z4455 u32 32) u96 96),Z968,Z968⟩,⟨Z1871,Z5190,Z1871,Z1871⟩,⟨Z2576,Z5749,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z342 7),Z3612,(R Z7656 u95 95),(R u7 Z342 7)⟩,⟨Z1104,(R Z4774 u76 76),Z1104,Z1104⟩,⟨Z2059,(R (R Z5327 u32 32) u96 96),Z2059,Z2059⟩,⟨(R Z2769 u125 125),Z5867,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z553,Z3805,Z553,Z553⟩,⟨(R u28 Z1344 28),(R Z4894 u76 76),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2232,(R (R Z5442 u32 32) u96 96),Z2232,Z2232⟩,⟨(R Z2926 u116 116),Z6719,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4070 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z5008,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2407,(R (R Z5601 u32 32) u96 96),Z2407,Z2407⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6983 u95 95),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨Z247,Z3471,(R Z7458 u95 95),Z247⟩,⟨(R u28 Z984 28),Z4562,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1931,(R (R Z5236 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2623,Z5777,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),Z3670,(R (R Z7789 u95 95) u116 116),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R Z4804 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),(R (R Z5349 u32 32) u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2827,Z6034,Z2827,Z2827⟩⟩,⟨⟨(R Z623 u45 45),Z3837,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u28 Z1404 28),Z4927,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2252,Z5480,Z2252,Z2252⟩,⟨(R u57 Z2947 57),Z6812,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z788,Z4199,Z788,Z788⟩,⟨(R Z1738 u36 36),Z5039,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u109 Z2439 109),(R (R Z5620 u32 32) u96 96),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R u126 Z3207 126),Z7078,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3231,(R (R Z7093 u82 82) u116 116),(R u1 Z6 1)⟩,⟨(R Z808 u96 96),Z4227,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1744,Z5049,Z1744,Z1744⟩,⟨Z2446,(R (R Z5632 u32 32) u96 96),Z2446,Z2446⟩⟩,⟨⟨Z270,Z3491,Z7483,Z270⟩,⟨Z989,Z4575,Z989,Z989⟩,⟨(R Z1948 u54 54),(R (R Z5242 u32 32) u96 96),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2637,Z5782,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z428 65),Z3677,(R (R Z7796 u95 95) u116 116),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R Z4812 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5367,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2839,(R Z6066 u95 95),Z2839,Z2839⟩⟩,⟨⟨(R u109 Z638 109),Z3859,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R u28 Z1415 28) u32 32),Z4935,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R Z2267 u36 36),Z5501,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u121 Z2955 121),(R Z6830 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3304 126),Z7198,(R u65 Z27 65)⟩,⟨Z877,Z4302,Z877,Z877⟩,⟨(R Z1788 u36 36),Z5113,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2489,(R (R Z5648 u32 32) u96 96),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z305 7),Z3533,(R Z7521 u82 82),(R u7 Z305 7)⟩,⟨Z1051,Z4694,Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z5273,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2670,Z5810,Z2670,Z2670⟩⟩,⟨⟨(R Z487 u76 76),Z3722,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1215,(R Z4849 u76 76),Z1215,Z1215⟩,⟨Z2160,Z5398,Z2160,Z2160⟩,⟨Z2862,Z6151,Z2862,Z2862⟩⟩,⟨⟨Z678,Z3882,Z678,Z678⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),Z4955,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,⟨(R u109 Z2334 109),Z5544,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u57 Z3021 57),Z6896,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3355,Z7303,(R u65 Z65 65)⟩,⟨Z945,(R (R Z4431 u32 32) u96 96),Z945,Z945⟩,⟨(R u100 Z1853 100),Z5159,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2542 121),Z5734,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3586,(R Z7599 u95 95),(R u71 Z330 71)⟩,⟨Z1079,(R (R (R Z4755 u32 32) u76 76) u96 96),Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z5310,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2744 u54 54),Z5852,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z538,Z3782,Z538,Z538⟩,⟨(R u28 Z1291 28),(R Z4871 u76 76),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2198,Z5427,Z2198,Z2198⟩,⟨Z2888,Z6334,Z2888,Z2888⟩⟩,⟨⟨Z705,(R (R (R Z3998 u32 32) u76 76) u96 96),Z705,Z705⟩,⟨Z1568,(R (R Z4984 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5575,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨(R u121 Z3059 121),(R Z6947 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3428,Z7428,(R Z163 u36 36)⟩,⟨Z973,(R (R Z4462 u32 32) u96 96),Z973,Z973⟩,⟨Z1900,Z5204,Z1900,Z1900⟩,⟨(R Z2586 u54 54),Z5757,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u71 Z363 71),Z3635,(R Z7676 u116 116),(R u71 Z363 71)⟩,⟨(R Z1123 u82 82),(R Z4789 u76 76),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R u100 Z2069 100),Z5336,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z2806 126),Z5954,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u28 Z558 28),Z3822,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1387,(R Z4901 u76 76),Z1387,Z1387⟩,⟨Z2237,Z5462,Z2237,Z2237⟩,⟨(R u57 Z2933 57),Z6749,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4099,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5017,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2426,(R (R Z5607 u32 32) u96 96),Z2426,Z2426⟩,⟨(R u62 Z3183 62),(R Z7001 u95 95),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3242,Z7158,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4243,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1752 100),Z5054,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2456,(R (R Z5636 u32 32) u96 96),Z2456,Z2456⟩⟩,⟨⟨Z289,Z3503,(R (R Z7492 u82 82) u95 95),Z289⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z4619,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨Z1952,(R (R Z5246 u32 32) u96 96),Z1952,Z1952⟩,⟨Z2656,Z5786,Z2656,Z2656⟩⟩,⟨⟨Z450,Z3691,(R Z7830 u116 116),Z450⟩,⟨(R u71 Z1167 71),(R Z4824 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5372,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2849,Z6090,Z2849,Z2849⟩⟩,⟨⟨Z652,Z3863,Z652,Z652⟩,⟨Z1448,(R (R Z4939 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u100 Z2273 100),(R (R Z5510 u32 32) u96 96),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2965,(R (R Z6854 u95 95) u116 116),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R Z7206 u82 82) u95 95),(R (R u65 Z34 65) u69 69)⟩,⟨Z885,(R (R Z4318 u32 32) u96 96),Z885,Z885⟩,⟨(R u100 Z1794 100),(R (R Z5120 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2502,(R (R Z5652 u32 32) u96 96),Z2502,Z2502⟩⟩,⟨⟨(R u7 Z310 7),Z3547,(R (R Z7535 u82 82) u95 95),(R u7 Z310 7)⟩,⟨Z1058,Z4718,Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z5283,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2677,Z5839,Z2677,Z2677⟩⟩,⟨⟨Z491,Z3754,Z491,Z491⟩,⟨Z1227,(R Z4856 u76 76),Z1227,Z1227⟩,⟨Z2166,Z5404,Z2166,Z2166⟩,⟨Z2866,Z6166,Z2866,Z2866⟩⟩,⟨⟨Z684,Z3886,Z684,Z684⟩,⟨(R u62 Z1510 62),Z4965,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5549,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u57 Z3031 57),Z6900,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3373,Z7326,(R Z87 u82 82)⟩,⟨Z952,(R (R Z4442 u32 32) u96 96),Z952,Z952⟩,⟨(R u100 Z1862 100),Z5178,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2550 121),Z5738,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z334,Z3594,(R Z7630 u116 116),Z334⟩,⟨Z1087,(R Z4763 u76 76),Z1087,Z1087⟩,⟨Z2044,Z5317,Z2044,Z2044⟩,⟨Z2755,Z5858,Z2755,Z2755⟩⟩,⟨⟨(R Z544 u76 76),Z3789,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1302 28),(R Z4883 u76 76),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2212,(R (R Z5434 u32 32) u96 96),Z2212,Z2212⟩,⟨(R (R Z2902 u54 54) u64 64),Z6430,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4027 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1579,(R (R Z4988 u32 32) u96 96),Z1579,Z1579⟩,⟨(R u126 Z2388 126),Z5580,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u28 Z3091 28),Z6965,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3446,Z7440,(R u100 Z183 100)⟩,⟨Z977,Z4525,Z977,Z977⟩,⟨(R u109 Z1911 109),Z5212,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2611 u82 82),Z5769,(R Z2611 u82 82),(R Z2611 u82 82)⟩⟩,⟨⟨(R u71 Z367 71),Z3647,(R Z7772 u95 95),(R u71 Z367 71)⟩,⟨(R Z1127 u82 82),(R Z4794 u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u100 Z2073 100),(R (R Z5341 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2813 126),(R Z5994 u95 95),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z564,Z3826,Z564,Z564⟩,⟨(R (R Z1391 u89 89) u92 92),Z4911,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2241,Z5467,Z2241,Z2241⟩,⟨(R u57 Z2939 57),Z6767,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z765,Z4114,Z765,Z765⟩,⟨Z1712,Z5024,Z1712,Z1712⟩,⟨(R u109 Z2430 109),(R (R Z5612 u32 32) u96 96),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R u126 Z3200 126),Z7026,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3260 u95 95) u125 125),(R Z7172 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4254,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z5070,Z1756,Z1756⟩,⟨Z2469,(R (R Z5640 u32 32) u96 96),Z2469,Z2469⟩⟩,⟨⟨Z293,Z3519,(R Z7506 u82 82),Z293⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z4659,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨Z1971,Z5263,Z1971,Z1971⟩,⟨(R Z2660 u116 116),Z5798,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z459,Z3708,(R Z7849 u116 116),Z459⟩,⟨Z1189,(R (R (R Z4829 u32 32) u76 76) u96 96),Z1189,Z1189⟩,⟨Z2136,Z5377,Z2136,Z2136⟩,⟨Z2853,Z6111,Z2853,Z2853⟩⟩,⟨⟨Z656,Z3874,Z656,Z656⟩,⟨Z1459,Z4946,Z1459,Z1459⟩,⟨(R u100 Z2282 100),(R (R Z5515 u32 32) u96 96),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6887 u82 82),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R Z7239 u95 95),(R u1 Z38 1)⟩,⟨Z926,Z4359,Z926,Z926⟩,⟨Z1805,(R (R Z5124 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2506,Z5713,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z317 7),Z3564,(R Z7545 u82 82),(R u7 Z317 7)⟩,⟨(R Z1070 u69 69),(R Z4744 u76 76),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1997 7),Z5298,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2689 u36 36),Z5844,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z503,Z3759,Z503,Z503⟩,⟨(R Z1232 u96 96),(R Z4862 u76 76),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2185,Z5409,Z2185,Z2185⟩,⟨Z2873,(R Z6198 u95 95),Z2873,Z2873⟩⟩,⟨⟨Z692,Z3939,Z692,Z692⟩,⟨(R u126 Z1533 126),Z4973,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2348,Z5558,Z2348,Z2348⟩,⟨(R u121 Z3045 121),Z6925,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3385,(R Z7366 u95 95),(R u7 (R u1 Z100 1) 7)⟩,⟨Z964,(R (R Z4450 u32 32) u96 96),Z964,Z964⟩,⟨(R (R u100 Z1868 100) u116 116),Z5185,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2563,Z5745,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z339 7),Z3609,(R Z7641 u116 116),(R u7 Z339 7)⟩,⟨(R Z1100 u54 54),(R Z4768 u76 76),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2056 u36 36),Z5323,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2764,Z5862,Z2764,Z2764⟩⟩,⟨⟨(R u28 Z549 28),Z3800,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),(R Z4888 u76 76),(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨Z2224,(R (R Z5439 u32 32) u96 96),Z2224,Z2224⟩,⟨Z2920,Z6690,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z722 7),Z4055,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5005,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),Z5586,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6978,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3456,(R Z7454 u95 95),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z981 28),Z4541,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1925,(R (R Z5222 u32 32) u96 96),Z1925,Z1925⟩,⟨Z2619,Z5773,Z2619,Z2619⟩⟩,⟨⟨Z386,Z3663,(R Z7783 u95 95),Z386⟩,⟨(R u7 Z1135 7),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2080,(R (R Z5346 u32 32) u96 96),Z2080,Z2080⟩,⟨Z2821,Z6029,Z2821,Z2821⟩⟩,⟨⟨Z602,Z3830,Z602,Z602⟩,⟨(R u28 Z1398 28),Z4922,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2246,Z5472,Z2246,Z2246⟩,⟨(R u57 Z2944 57),(R Z6800 u82 82),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z779 u32 32),Z4177,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1734 u36 36),Z5036,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2435,(R (R Z5616 u32 32) u96 96),Z2435,Z2435⟩,⟨(R u126 Z3204 126),(R Z7044 u95 95),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3292 126),Z7191,(R u65 Z22 65)⟩,⟨Z866,Z4278,Z866,Z866⟩,⟨Z1765,Z5093,Z1765,Z1765⟩,⟨(R Z2479 u64 64),(R (R Z5644 u32 32) u96 96),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z297 u69 69),Z3527,(R (R Z7513 u82 82) u95 95),(R Z297 u69 69)⟩,⟨Z1044,Z4683,Z1044,Z1044⟩,⟨Z1975,Z5268,Z1975,Z1975⟩,⟨(R Z2664 u116 116),Z5803,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z483,Z3715,Z483,Z483⟩,⟨Z1205,(R (R (R Z4834 u32 32) u76 76) u96 96),Z1205,Z1205⟩,⟨Z2151,Z5381,Z2151,Z2151⟩,⟨Z2857,(R Z6134 u95 95),Z2857,Z2857⟩⟩,⟨⟨Z669,Z3878,Z669,Z669⟩,⟨Z1472,Z4950,Z1472,Z1472⟩,⟨(R u109 Z2325 109),(R (R Z5519 u32 32) u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6892 u95 95),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3341,(R Z7262 u95 95),(R u1 Z43 1)⟩,⟨Z941,Z4399,Z941,Z941⟩,⟨(R u100 Z1846 100),Z5141,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2518 57),Z5719,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3570,Z7582,(R u71 Z322 71)⟩,⟨(R Z1075 u69 69),(R Z4749 u76 76),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2013 71),Z5305,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2735,Z5848,Z2735,Z2735⟩⟩,⟨⟨Z518,Z3775,Z518,Z518⟩,⟨(R u57 Z1242 57),(R Z4866 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z5415,Z2189,Z2189⟩,⟨Z2877,(R Z6313 u95 95),Z2877,Z2877⟩⟩,⟨⟨Z701,(R Z3979 u76 76),Z701,Z701⟩,⟨(R u126 Z1545 126),Z4978,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u62 Z2365 62),Z5569,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u121 Z3055 121),(R Z6932 u82 82),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3422,(R Z7407 u82 82),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R Z4457 u32 32) u96 96),Z969,Z969⟩,⟨(R Z1893 u45 45),(R (R Z5195 u32 32) u96 96),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2581 u54 54),Z5752,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z343 7),Z3613,(R (R Z7658 u95 95) u116 116),(R u7 Z343 7)⟩,⟨Z1105,(R Z4777 u76 76),Z1105,Z1105⟩,⟨(R u100 Z2061 100),Z5330,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2770 u125 125),Z5868,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u28 Z554 28),Z3806,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1346 28),(R Z4895 u76 76),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2233,Z5454,Z2233,Z2233⟩,⟨(R Z2927 u116 116),Z6731,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4071 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z5010,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2411,(R (R Z5602 u32 32) u96 96),Z2411,Z2411⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6986,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩⟩,⟨⟨⟨Z265,Z3472,(R (R Z7459 u95 95) u116 116),Z265⟩,⟨(R u28 Z985 28),Z4563,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1935,(R (R Z5237 u32 32) u96 96),Z1935,Z1935⟩,⟨Z2625,Z5778,Z2625,Z2625⟩⟩,⟨⟨(R u65 Z415 65),Z3671,(R Z7791 u95 95),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),(R Z4806 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),(R (R Z5350 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2830,Z6041,Z2830,Z2830⟩⟩,⟨⟨(R Z625 u45 45),Z3839,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1408 28),Z4928,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2254,Z5490,Z2254,Z2254⟩,⟨(R u57 Z2948 57),Z6814,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z799,(R (R Z4203 u32 32) u96 96),Z799,Z799⟩,⟨(R u100 Z1739 100),Z5040,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u109 Z2440 109),(R (R Z5621 u32 32) u96 96),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨(R u126 Z3208 126),(R Z7080 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3232 u64 64),Z7101,(R u1 Z7 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z4231,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1749 100),Z5050,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2452,(R (R Z5633 u32 32) u96 96),Z2452,Z2452⟩⟩,⟨⟨Z272,Z3498,(R Z7484 u116 116),Z272⟩,⟨(R u28 Z990 28),Z4579,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1949 u54 54),(R (R Z5243 u32 32) u96 96),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2651,Z5783,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z431 65),Z3679,(R Z7815 u116 116),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5368,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2840,(R Z6067 u95 95),Z2840,Z2840⟩⟩,⟨⟨(R u109 Z641 109),Z3860,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R u28 Z1416 28) u32 32),Z4936,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨Z2269,Z5502,Z2269,Z2269⟩,⟨(R u121 Z2956 121),Z6833,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3315 u96 96),Z7199,(R u65 Z31 65)⟩,⟨Z879,Z4306,Z879,Z879⟩,⟨(R Z1789 u36 36),(R (R Z5116 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2493,(R (R Z5649 u32 32) u96 96),Z2493,Z2493⟩⟩,⟨⟨(R u7 Z306 7),Z3534,(R (R Z7531 u82 82) u95 95),(R u7 Z306 7)⟩,⟨Z1053,Z4710,Z1053,Z1053⟩,⟨(R u7 Z1986 7),Z5275,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2671,Z5812,Z2671,Z2671⟩⟩,⟨⟨(R Z488 u76 76),Z3732,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1220,(R Z4850 u76 76),Z1220,Z1220⟩,⟨Z2161,Z5399,Z2161,Z2161⟩,⟨Z2863,Z6155,Z2863,Z2863⟩⟩,⟨⟨Z679,Z3883,Z679,Z679⟩,⟨Z1500,Z4956,Z1500,Z1500⟩,⟨(R u109 Z2336 109),Z5546,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u57 Z3022 57),Z6897,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R Z7308 u82 82),(R u65 Z66 65)⟩,⟨Z947,(R (R Z4434 u32 32) u96 96),Z947,Z947⟩,⟨(R u100 Z1855 100),Z5163,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2544 121),Z5735,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3589,(R (R Z7603 u95 95) u116 116),(R u71 Z331 71)⟩,⟨Z1081,(R Z4759 u76 76),Z1081,Z1081⟩,⟨(R u71 Z2022 71),Z5312,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2745,Z5854,Z2745,Z2745⟩⟩,⟨⟨(R Z540 u76 76),Z3784,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1293,(R Z4873 u76 76),Z1293,Z1293⟩,⟨Z2200,Z5430,Z2200,Z2200⟩,⟨Z2897,Z6338,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z3999 u32 32) u76 76) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u32 32),(R (R Z4985 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5576,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨(R u121 Z3060 121),(R Z6953 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3430,Z7430,(R Z164 u36 36)⟩,⟨Z974,(R (R Z4463 u32 32) u96 96),Z974,Z974⟩,⟨(R u109 Z1902 109),Z5206,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2607 u116 116),Z5759,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3642,(R Z7728 u116 116),(R u71 Z364 71)⟩,⟨(R Z1124 u82 82),(R Z4790 u76 76),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z2070,Z5337,Z2070,Z2070⟩,⟨(R u126 Z2807 126),Z5958,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u28 Z560 28),Z3823,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1388 u89 89) u92 92) u95 95),(R Z4903 u76 76),(R (R (R Z1388 u89 89) u92 92) u95 95),(R (R (R Z1388 u89 89) u92 92) u95 95)⟩,⟨Z2238,Z5463,Z2238,Z2238⟩,⟨(R u57 Z2936 57),(R Z6755 u95 95),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z754 u95 95),Z4106,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1703 65),Z5018,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2427 u45 45),(R (R Z5608 u32 32) u96 96),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R u62 Z3189 62),(R Z7005 u95 95),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3254,Z7163,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z4247,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1753 100),Z5056,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2459,(R (R Z5637 u32 32) u96 96),Z2459,Z2459⟩⟩,⟨⟨Z290,Z3505,(R Z7495 u82 82),Z290⟩,⟨(R (R Z1019 u82 82) u116 116),Z4651,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,⟨Z1954,Z5258,Z1954,Z1954⟩,⟨Z2657,Z5787,Z2657,Z2657⟩⟩,⟨⟨Z452,Z3694,Z7831,Z452⟩,⟨(R u71 Z1171 71),(R Z4825 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z5373,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2850,Z6098,Z2850,Z2850⟩⟩,⟨⟨Z653,Z3866,Z653,Z653⟩,⟨Z1449,Z4941,Z1449,Z1449⟩,⟨Z2274,(R (R Z5511 u32 32) u96 96),Z2274,Z2274⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6884,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨Z35,Z3322,(R (R Z7213 u82 82) u116 116),Z35⟩,⟨Z888,(R (R Z4319 u32 32) u96 96),Z888,Z888⟩,⟨(R u100 Z1796 100),(R (R Z5121 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2503,Z5710,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z314 7),Z3548,(R (R (R Z7537 u82 82) u95 95) u116 116),(R u7 Z314 7)⟩,⟨Z1060,Z4723,Z1060,Z1060⟩,⟨(R u7 Z1993 7),Z5294,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2679,Z5840,Z2679,Z2679⟩⟩,⟨⟨(R Z492 u76 76),Z3755,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1229 u96 96),(R Z4858 u76 76),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2171,Z5406,Z2171,Z2171⟩,⟨Z2868,Z6174,Z2868,Z2868⟩⟩,⟨⟨Z686,Z3899,Z686,Z686⟩,⟨(R u62 Z1518 62),(R (R Z4966 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5550,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u57 Z3032 57),(R Z6908 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z7332,Z88⟩,⟨Z954,(R (R Z4443 u32 32) u96 96),Z954,Z954⟩,⟨(R (R u100 Z1865 100) u116 116),Z5180,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u121 Z2551 121),Z5739,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3595,Z7631,(R u7 Z335 7)⟩,⟨Z1088,(R Z4764 u76 76),Z1088,Z1088⟩,⟨(R Z2052 u36 36),Z5320,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2757,Z5859,Z2757,Z2757⟩⟩,⟨⟨Z545,Z3793,Z545,Z545⟩,⟨Z1313,(R Z4884 u76 76),Z1313,Z1313⟩,⟨Z2219,(R (R Z5436 u32 32) u96 96),Z2219,Z2219⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6582 u95 95),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4030 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R (R Z4989 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u126 Z2390 126),Z5582,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3092 u64 64),Z6974,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3451,Z7441,(R u100 Z186 100)⟩,⟨(R u28 Z978 28),Z4527,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u109 Z1914 109),Z5216,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z2612 u82 82) u116 116),Z5770,(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3649,(R (R Z7774 u95 95) u116 116),(R u71 Z368 71)⟩,⟨(R Z1128 u82 82),(R Z4795 u76 76),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u100 Z2074 100),(R (R Z5342 u32 32) u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z2815 126),Z6002,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u28 Z565 28),Z3827,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1393 u89 89) u95 95),Z4914,(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,⟨Z2242,Z5468,Z2242,Z2242⟩,⟨(R u57 Z2940 57),(R Z6784 u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z771,Z4123,Z771,Z771⟩,⟨Z1720,Z5025,Z1720,Z1720⟩,⟨(R u109 Z2431 109),(R (R Z5613 u32 32) u96 96),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R u126 Z3201 126),Z7027,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3261 u95 95) u125 125),(R Z7179 u95 95),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z4262 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,(R (R Z5075 u32 32) u96 96),Z1757,Z1757⟩,⟨Z2472,(R (R Z5641 u32 32) u96 96),Z2472,Z2472⟩⟩,⟨⟨(R Z294 u69 69),Z3521,(R Z7508 u82 82),(R Z294 u69 69)⟩,⟨Z1023,Z4667,Z1023,Z1023⟩,⟨Z1972,Z5264,Z1972,Z1972⟩,⟨(R Z2661 u116 116),Z5799,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z472,Z3710,(R Z7852 u116 116),Z472⟩,⟨Z1195,(R (R (R Z4831 u32 32) u76 76) u96 96),Z1195,Z1195⟩,⟨Z2138,Z5378,Z2138,Z2138⟩,⟨Z2854,(R Z6114 u82 82),Z2854,Z2854⟩⟩,⟨⟨Z657,Z3875,Z657,Z657⟩,⟨Z1461,Z4947,Z1461,Z1461⟩,⟨(R u100 Z2285 100),(R (R Z5516 u32 32) u96 96),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6888,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,(R Z7257 u95 95),(R u1 Z39 1)⟩,⟨Z935,(R (R Z4369 u32 32) u96 96),Z935,Z935⟩,⟨Z1808,(R (R Z5125 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2507,Z5714,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z319 71),Z3566,(R Z7560 u82 82),(R u71 Z319 71)⟩,⟨(R Z1072 u69 69),(R Z4745 u76 76),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2007 71),Z5299,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2690 u36 36),Z5845,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z514,Z3760,Z514,Z514⟩,⟨(R Z1233 u96 96),(R Z4863 u76 76),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2186,Z5411,Z2186,Z2186⟩,⟨Z2874,(R Z6199 u95 95),Z2874,Z2874⟩⟩,⟨⟨Z695,Z3947,Z695,Z695⟩,⟨(R u126 Z1535 126),Z4975,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2360 62),Z5566,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u121 Z3046 121),Z6926,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3386,(R Z7367 u95 95),(R u7 (R u1 Z101 1) 7)⟩,⟨Z966,(R (R Z4451 u32 32) u96 96),Z966,Z966⟩,⟨(R (R u100 Z1869 100) u116 116),Z5188,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2564,Z5746,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z340 7),Z3610,Z7642,(R u7 Z340 7)⟩,⟨(R Z1101 u54 54),(R (R (R Z4771 u32 32) u76 76) u96 96),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u100 Z2057 100),Z5324,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z2766 u125 125),Z5864,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z551,Z3801,Z551,Z551⟩,⟨Z1341,(R Z4891 u76 76),Z1341,Z1341⟩,⟨Z2226,(R (R Z5440 u32 32) u96 96),Z2226,Z2226⟩,⟨Z2924,(R Z6695 u116 116),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z723 7),Z4058,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),Z5006,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2401,(R (R Z5598 u32 32) u96 96),Z2401,Z2401⟩,⟨(R Z3120 u92 92),Z6979,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3458,(R Z7456 u95 95),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,Z4543,Z982,Z982⟩,⟨Z1926,Z5233,Z1926,Z1926⟩,⟨Z2620,Z5774,Z2620,Z2620⟩⟩,⟨⟨Z387,Z3665,(R Z7787 u95 95),Z387⟩,⟨(R u7 Z1137 7),(R Z4802 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R (R Z5347 u32 32) u96 96),Z2083,Z2083⟩,⟨Z2825,Z6030,Z2825,Z2825⟩⟩,⟨⟨Z605,Z3833,Z605,Z605⟩,⟨(R u28 Z1402 28),(R (R Z4924 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2248,Z5476,Z2248,Z2248⟩,⟨(R u57 Z2945 57),(R Z6802 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z780,Z4179,Z780,Z780⟩,⟨(R Z1735 u36 36),Z5037,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2437,(R (R Z5618 u32 32) u96 96),Z2437,Z2437⟩,⟨(R u126 Z3205 126),Z7064,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3293 126),(R Z7193 u95 95),(R u65 Z23 65)⟩,⟨Z869,Z4286,Z869,Z869⟩,⟨Z1779,Z5100,Z1779,Z1779⟩,⟨(R Z2480 u64 64),(R (R Z5645 u32 32) u96 96),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R Z298 u69 69),Z3528,(R Z7516 u82 82),(R Z298 u69 69)⟩,⟨Z1046,Z4687,Z1046,Z1046⟩,⟨Z1976,Z5270,Z1976,Z1976⟩,⟨Z2665,Z5804,Z2665,Z2665⟩⟩,⟨⟨Z484,Z3716,Z484,Z484⟩,⟨(R Z1207 u32 32),(R (R (R Z4835 u32 32) u76 76) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2154,Z5386,Z2154,Z2154⟩,⟨Z2858,Z6138,Z2858,Z2858⟩⟩,⟨⟨Z675,Z3879,Z675,Z675⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),Z4951,(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩,⟨(R u109 Z2326 109),(R (R Z5520 u32 32) u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3018,Z6893,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R (R Z7263 u95 95) u116 116),(R u1 Z45 1)⟩,⟨Z942,Z4411,Z942,Z942⟩,⟨(R u100 Z1848 100),Z5150,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2535 121),Z5722,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3581,Z7584,(R u71 Z327 71)⟩,⟨Z1076,(R Z4750 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z5306,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2740 u54 54),Z5849,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z519,Z3776,Z519,Z519⟩,⟨(R u57 Z1248 57),(R Z4867 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2190,Z5416,Z2190,Z2190⟩,⟨Z2878,(R Z6314 u95 95),Z2878,Z2878⟩⟩,⟨⟨Z702,(R Z3983 u76 76),Z702,Z702⟩,⟨(R u126 Z1546 126),(R (R Z4980 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2367 62),Z5570,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u121 Z3056 121),Z6934,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3424,(R (R Z7409 u82 82) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z970,(R (R Z4458 u32 32) u96 96),Z970,Z970⟩,⟨Z1894,Z5197,Z1894,Z1894⟩,⟨(R Z2582 u54 54),Z5754,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z344 7),Z3620,(R Z7659 u95 95),(R u7 Z344 7)⟩,⟨Z1110,(R Z4782 u76 76),Z1110,Z1110⟩,⟨(R u100 Z2062 100),Z5333,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2771 u125 125),Z5869,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z555,Z3808,Z555,Z555⟩,⟨(R u28 Z1347 28),(R Z4896 u76 76),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2234,Z5457,Z2234,Z2234⟩,⟨Z2928,Z6733,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z740 71),Z4082,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z5014,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2420,(R (R Z5603 u32 32) u96 96),Z2420,Z2420⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6988,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨Z267,Z3473,(R Z7460 u95 95),Z267⟩,⟨Z986,Z4566,Z986,Z986⟩,⟨Z1937,(R (R Z5238 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2632,Z5779,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z418 65),Z3672,(R (R Z7792 u95 95) u116 116),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R Z4807 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),(R (R Z5351 u32 32) u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2833,Z6042,Z2833,Z2833⟩⟩,⟨⟨(R u109 Z629 109),Z3840,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 Z1409 28),Z4931,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2255,Z5494,Z2255,Z2255⟩,⟨(R u121 Z2949 121),Z6815,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4211,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1740 100),Z5043,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u109 Z2441 109),(R (R Z5622 u32 32) u96 96),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R u126 Z3209 126),Z7081,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41149 ok41149)
