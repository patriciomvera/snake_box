import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 7969930299621600002122) (lf 57349)) (node (lf 401447) (lf 8633995055385167888428) (lf 401447) (lf 401447)) (node (lf 44535388921925) (lf 16107044954) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803303) (lf 909804095509102604) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017446539126980612) (lf 1008892087766876188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 9150539922645040398388) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 1130522263121756172) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 8560054944608236683286) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537312403) (lf 14228217940) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 8634112154473037873206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843417) (lf 1130507971215212582) (lf 1843417) (lf 1843417)) (node (lf 8121147497) (lf 8781587012478017601562) (lf 8121147497) (lf 8121147497))) (node (node (lf 33537319477269) (lf 102265050841116) (lf 33537319477269) (lf 33537319477269)) (node (lf 14295801989) (lf 8855491109851092566092) (lf 14295801989) (lf 14295801989)) (node (lf 15772459235) (lf 8559919828922833928200) (lf 15772459235) (lf 15772459235)) (node (lf 3293455) (lf 8560199068592405823526) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 10920940892388130586632) (lf 11543461932) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 8707854109071898083468) (lf 128658162139236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 129207851638955) (lf 7305703363693911605260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647185) (lf 819754097556504628) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 8634103146174271488052) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1130494776001740822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958563) (lf 7969903249436533407766) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 15033524320) (lf 1237015) (lf 1237015)) (node (lf 1432179320012783646) (lf 8265105217603160948794) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6241869853) (lf 1130517867088445482) (lf 6241869853) (lf 6241869853)) (node (lf 1007709) (lf 972885277557686304) (lf 1007709) (lf 1007709))) (node (node (lf 6375612447) (lf 963856088204754972) (lf 6375612447) (lf 6375612447)) (node (lf 14430101703) (lf 8634085149367948017748) (lf 14430101703) (lf 14430101703)) (node (lf 130307766132901) (lf 8560027915313891016712) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211553) (lf 7969885246033140170794) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 137999850315814) (lf 13893198023) (lf 13893198023)) (node (lf 7315497005) (lf 8560289126291302236172) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 100064886997046) (lf 3288473613) (lf 3288473613)) (node (lf 4228309015) (lf 7822338321638029361206) (lf 4228309015) (lf 4228309015)) (node (lf 122609976533143) (lf 1130507970409906202) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 891797393312579610) (lf 2023635) (lf 2023635))) (node (node (lf 14563844233) (lf 16644137080) (lf 14563844233) (lf 14563844233)) (node (lf 5033730115) (lf 9150639005135377612858) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393756454942) (lf 1130531062570352702) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 17249018081) (lf 1071978764487606304) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625756950164884652048) (lf 8855473069064303984668) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15638143173) (lf 1008923970718351446) (lf 15638143173) (lf 15638143173)) (node (lf 108203214755541699262988326) (lf 8560145008904202862600) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522869) (lf 8560226095687728234544) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1188959098322862084) (lf 3219847) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062946280693907620) (lf 8855274923874838855732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206735) (lf 1130522262853320712) (lf 15101206735) (lf 15101206735)) (node (lf 132507192090855) (lf 8560181044298291658772) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812127763) (lf 12483387450) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220062870) (lf 8265105215404137693238) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 138002668584992) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007221) (lf 7674638252865355120666) (lf 2007221) (lf 2007221))) (node (node (lf 85232590957989897477251082) (lf 8633886960198017777692) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042021443) (lf 117661435084876) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600452128) (lf 1130522267685158992) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3514795) (lf 8781695104366632828964) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436549) (lf 9150395803058917769260) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 8855491115348650704982) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076843046387410583718) (lf 8191029985643268849676) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 8781587035567761784900) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 8560262138778398425162) (lf 155659)) (node (lf 860199) (lf 7896161321232462676012) (lf 860199) (lf 860199)) (node (lf 100344827939109294114947140) (lf 9150621011627589025888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712016101) (lf 1044912086343483404) (lf 16712016101) (lf 16712016101))) (node (node (lf 112711552868493) (lf 1116978478823964700) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 8486466143189543338036) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 1130488178797658132) (lf 14430134467) (lf 14430134467)) (node (lf 13577312604388730732592) (lf 8191210135125922136086) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136283283) (lf 14362402902) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372998078634) (lf 128655075131446) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 51133398212635) (lf 1130517866820010022) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854497302812360920) (lf 8560289133987883630618) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127663780156267462668) (lf 8486421093999130017820) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907840311429) (lf 131955086458956) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442819) (lf 6124994647185017716744) (lf 15772442819) (lf 15772442819)) (node (lf 3277077) (lf 8560226090190170095654) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3506533) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 8855464070661142249516) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 8855491124144743727206) (lf 6376005711) (lf 6376005711)) (node (lf 9224435015574619766954) (lf 7674737324360576057356) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1187979) (lf 1008905281906409524) (lf 1187979) (lf 1187979)) (node (lf 3557187605) (lf 8855473082258443518004) (lf 3557187605) (lf 3557187605)) (node (lf 52232775720983) (lf 1130512368188047382) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007715) (lf 8191291199919214952470) (lf 1007715) (lf 1007715))) (node (node (lf 10256777044239291965446) (lf 15301959780) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819325087) (lf 1008908577555562554) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1130534359763107882) (lf 6241820749) (lf 6241820749)) (node (lf 892989) (lf 972886377069330464) (lf 892989) (lf 892989))) (node (node (lf 4228112407) (lf 1008892084881145884) (lf 4228112407) (lf 4228112407)) (node (lf 8486466157489704943750) (lf 9150611997831264501844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229092) (lf 7010510420318724866056) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309863) (lf 7969930282029413957674) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8412535051706494795828) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 138002266234954) (lf 16040714439) (lf 16040714439)) (node (lf 15906726061) (lf 6051225691885624573972) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957257) (lf 1080963975456096310) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161703) (lf 8855355989767643299894) (lf 65425170161703) (lf 65425170161703)) (node (lf 8191327264458147414166) (lf 1130517866014703642) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056371) (lf 1044919782924877850) (lf 2056371) (lf 2056371))) (node (node (lf 118757323341960) (lf 8264916049926136627228) (lf 118757323341960) (lf 118757323341960)) (node (lf 13356277955) (lf 136351925076026) (lf 13356277955) (lf 13356277955)) (node (lf 123160269275294) (lf 1130534361507938372) (lf 123160269275294) (lf 123160269275294)) (node (lf 2105569) (lf 8560036937906308562980) (lf 2105569) (lf 2105569))) (node (node (lf 2885984291) (lf 128653330300956) (lf 2885984291) (lf 2885984291)) (node (lf 14564335753) (lf 1117010363385856086) (lf 14564335753) (lf 14564335753)) (node (lf 131407277777095) (lf 8560289124092278980616) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522875) (lf 8781623053369664536624) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 918833286070501428) (lf 3288719403) (lf 3288719403)) (node (lf 16174948557) (lf 1130484879725854732) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913796814) (lf 7674539171474529533974) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14161191059) (lf 1053954472319729740) (lf 14161191059) (lf 14161191059)) (node (lf 991287) (lf 1008906378532306998) (lf 991287) (lf 991287)) (node (lf 136904298930391) (lf 1130494776941264932) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 7674728324857902694426) (lf 8121147447) (lf 8121147447))) (node (node (lf 6862900449933387776138) (lf 6863008536317934354460) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11953868503918561476612) (lf 13690945612) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1013431976714764496) (lf 1103509466550960216) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227913) (lf 7453277330577507614758) (lf 3227913) (lf 3227913))) (node (node (lf 125356406513796) (lf 7822239236948668891180) (lf 125356406513796) (lf 125356406513796)) (node (lf 99740291233317385788735498) (lf 131955757547606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243941) (lf 6272586616372495335436) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342667) (lf 8781695121958818873412) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 8560262142076933308496) (lf 548899)) (node (lf 7046832165) (lf 9150539918246993887276) (lf 7046832165) (lf 7046832165)) (node (lf 114912724082829) (lf 9150666047623862812768) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030211084331) (lf 8560027917512914272268) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 112711552966797) (lf 918828891312324652) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 1080962874132348980) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1130507970007253012) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507191877809) (lf 7674728322658879438870) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925125) (lf 131950724382810) (lf 12147925125) (lf 12147925125)) (node (lf 4094124085) (lf 8633995063081749282874) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961290) (lf 1103509463195516966) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410180968664) (lf 792724797103849504) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 120956816408724) (lf 7896161312436369653788) (lf 120956816408724) (lf 120956816408724)) (node (lf 12027664488512300269574) (lf 8855401042256591503444) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 59930162274341) (lf 8559982879317617229832) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277079) (lf 8560289140584953397286) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 8855473077860397006892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 131956831289446) (lf 7449731147) (lf 7449731147)) (node (lf 7315742821) (lf 8560199054298754662412) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695883) (lf 1116991672963498036) (lf 1695883) (lf 1695883)) (node (lf 93091568025196665124454420) (lf 128654940913716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 1130525562327777302) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 8560262110191096102934) (lf 811059) (lf 811059))) (node (node (lf 12282224791) (lf 15435874315) (lf 12282224791) (lf 12282224791)) (node (lf 17248542897) (lf 9150593969139103825978) (lf 17248542897) (lf 17248542897)) (node (lf 15101305037) (lf 1130517867491098672) (lf 15101305037) (lf 15101305037)) (node (lf 2056429) (lf 1044946171204288544) (lf 2056429) (lf 2056429))) (node (node (lf 12819095707) (lf 10469720092) (lf 12819095707) (lf 12819095707)) (node (lf 14564335815) (lf 9150621005030519259220) (lf 14564335815) (lf 14564335815)) (node (lf 1892455) (lf 8191102041038283653128) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 8560145030894435418160) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 90673421238059478307602444) (lf 9150404814656219037748) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192781) (lf 137997836353544) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 738671705165398036) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940489) (lf 918836587893719098) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 954863182601158710) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1130534358689366042) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 7305676349792728727578) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50029859676187) (lf 94568469331996) (lf 50029859676187) (lf 50029859676187)) (node (lf 13624729795) (lf 8634031101774372962380) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051153) (lf 1130525565549002822) (lf 53332690051153) (lf 53332690051153)) (node (lf 3219847) (lf 7969786163542802956324) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 6862999537914772619308) (lf 1351717) (lf 1351717)) (node (lf 972891882010476680) (lf 8855446079352376918102) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407143526567) (lf 6124985642184786214924) (lf 131407143526567) (lf 131407143526567)) (node (lf 3547567) (lf 8560181067388035842110) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 8855355988668131672116) (lf 3154468903) (lf 3154468903)) (node (lf 16175079633) (lf 1130493675819008012) (lf 16175079633) (lf 16175079633)) (node (lf 131957436235982) (lf 936831191234117654) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013756563) (lf 963886877818667092) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399019) (lf 1116992771199811638) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885015) (lf 1130514568150859812) (lf 16711885015) (lf 16711885015)) (node (lf 16712130791) (lf 7969885237237047148570) (lf 16712130791) (lf 16712130791))) (node (node (lf 837756402512576650) (lf 8633895967397272535068) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369543875) (lf 8634103159368411021388) (lf 15369543875) (lf 15369543875)) (node (lf 1153045214430691536) (lf 1130531064717836382) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195149) (lf 8781442903887011250214) (lf 3195149) (lf 3195149))) (node (node (lf 12215181446) (lf 100067101294636) (lf 12215181446) (lf 12215181446)) (node (lf 129206509461699) (lf 15033172058) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121032807) (lf 7674539165976971395084) (lf 8121032807) (lf 8121032807)) (node (lf 3178833) (lf 8781560015069509140550) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 8560289168072744091736) (lf 1597573)) (node (lf 401417) (lf 117659287601196) (lf 401417) (lf 401417)) (node (lf 8117504253868195217548) (lf 9150621013826612281444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 109412288176133265261609034) (lf 7305676342096147333132) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7527046286980976582794) (lf 1035922481624170540) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282405043) (lf 8634085131775761973300) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400518164) (lf 1130534358286712852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445818464107210014896) (lf 7674737329858134196246) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117108525670533) (lf 1138778) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074909) (lf 8265096210403906191418) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 1130500274902138922) (lf 1810525) (lf 1810525)) (node (lf 1007675) (lf 1044931877552914464) (lf 1007675) (lf 1007675))) (node (node (lf 1302559) (lf 8486457122796149047324) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1117009263874228308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076771388835266596) (lf 1071931485487104008) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244315) (lf 7969786166841337839658) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 4630814725) (lf 4630814725)) (node (lf 128654404575370) (lf 9150638997438796218412) (lf 128654404575370) (lf 128654404575370)) (node (lf 14027448523) (lf 136355146301546) (lf 14027448523) (lf 14027448523)) (node (lf 7584194637) (lf 8781587004781436207116) (lf 7584194637) (lf 7584194637))) (node (node (lf 927828394321723526) (lf 12080734260) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1098977826827436180) (lf 7822257256844736544822) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881991) (lf 1130493676758532122) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056437) (lf 738675003700281370) (lf 2056437) (lf 2056437))) (node (node (lf 7896026205551422750854) (lf 1117024658312331376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17181425840) (lf 8634112156672061128762) (lf 17181425840) (lf 17181425840)) (node (lf 14832738461) (lf 1130512370872401982) (lf 14832738461) (lf 14832738461)) (node (lf 2105565) (lf 1071971067906097184) (lf 2105565) (lf 2105565))) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 15637995657) (lf 128657088397396) (lf 15637995657) (lf 15637995657)) (node (lf 61029808365639) (lf 7453277314084833198088) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309873) (lf 8560181059691454447664) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 7896044232040197341236) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716465226540220432) (lf 1130500272620437512) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856929895) (lf 8560036929110215540756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027202705) (lf 1053944576446644282) (lf 14027202705) (lf 14027202705)) (node (lf 855784546461073558) (lf 8634031089679745056822) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769431) (lf 138000520839200) (lf 66526963769431) (lf 66526963769431)) (node (lf 958517) (lf 8191120065332397817882) (lf 958517) (lf 958517))) (node (node (lf 50031738740763) (lf 7896017197248293535772) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 8265105227498765598796) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 1130522267282505802) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 8560172045895129923620) (lf 3318163) (lf 3318163))) (node (node (lf 55528894341157) (lf 8264952087519248678956) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874766004360) (lf 125358687682646) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 135805189808295) (lf 7231799293808627335180) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 8781541999571487998020) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155085) (lf 837755301926486044) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 954862083089530932) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 1071939182068498454) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801122323) (lf 1053958870366240852) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576115739) (lf 123157516910646) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885013) (lf 1130531060825522212) (lf 16711885013) (lf 16711885013)) (node (lf 16577781943) (lf 7969903251635556663322) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537319477275) (lf 8264979100320919928860) (lf 33537319477275) (lf 33537319477275)) (node (lf 14295867589) (lf 8634112166567665778764) (lf 14295867589) (lf 14295867589)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323)) (node (lf 3162383) (lf 8560172046994641551398) (lf 3162383) (lf 3162383))) (node (node (lf 3288653861) (lf 9150422824656682041388) (lf 3288653861) (lf 3288653861)) (node (lf 1053955576194228362) (lf 15435874394) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8121098345) (lf 747674506507845644) (lf 8121098345) (lf 8121098345)) (node (lf 3342673) (lf 8781587036667273412678) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 8191291228506517274698) (lf 155653)) (node (lf 3288653833) (lf 8855355984270085161004) (lf 3288653833) (lf 3288653833)) (node (lf 44535388921869) (lf 16643981402) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145191) (lf 936825693675978764) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017453136398098442) (lf 1035913685531148316) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879686289) (lf 116560312827956) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 1130525561656688652) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992464) (lf 7674638250666331865110) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 1008923973604081750) (lf 12147925139) (lf 12147925139)) (node (lf 94905178115550791936065562) (lf 8855473083357955145782) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711950553) (lf 1130511269750145062) (lf 16711950553) (lf 16711950553)) (node (lf 8121032793) (lf 8191327230915257237530) (lf 8121032793) (lf 8121032793))) (node (node (lf 33537319477261) (lf 7822338307344378200092) (lf 33537319477261) (lf 33537319477261)) (node (lf 15369543813) (lf 9150639015030982262860) (lf 15369543813) (lf 15369543813)) (node (lf 15369789635) (lf 5682263782215928414216) (lf 15369789635) (lf 15369789635)) (node (lf 3326223) (lf 8781559997477323096102) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3391845) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9150666049822886068324) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234498250) (lf 7969786150348663422988) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 385055) (lf 918833289358835764) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 8855464075059188760628) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 1130496975025029142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007735) (lf 8191264178321450680342) (lf 1007735) (lf 1007735))) (node (node (lf 10256632915856606773254) (lf 1053967666459263076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1432179319744348190) (lf 8412679170193105797178) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6510321749) (lf 1130522265135022122) (lf 6510321749) (lf 6510321749)) (node (lf 1007677) (lf 999906875724562464) (lf 1007677) (lf 1007677))) (node (node (lf 2080595991) (lf 8265105201110486532124) (lf 2080595991) (lf 2080595991)) (node (lf 15503843527) (lf 8855446078252865290324) (lf 15503843527) (lf 15503843527)) (node (lf 128108474179749) (lf 8781388844198808289288) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244321) (lf 8560181056392919564330) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 7527091336166825705524) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 138000118751274) (lf 14966972619) (lf 14966972619)) (node (lf 16175177963) (lf 8781650055176219508748) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957261) (lf 1008906381418037302) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 8265060179407863906358) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068439) (lf 1130511268944838682) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023603) (lf 936833390257373210) (lf 2023603) (lf 2023603))) (node (node (lf 10067542152) (lf 6641602571436743295004) (lf 10067542152) (lf 10067542152)) (node (lf 5033746499) (lf 128655343566906) (lf 5033746499) (lf 5033746499)) (node (lf 12913148743045081579550) (lf 1130534361105285182) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 2105593) (lf 1071984262045827104) (lf 2105593) (lf 2105593))) (node (node (lf 10625756950164884652048) (lf 9150620974244193681436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564237449) (lf 1026938369496268886) (lf 14564237449) (lf 14564237449)) (node (lf 128108608643271) (lf 7674737322161552801800) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227961) (lf 8781587024572645507120) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1122437) (lf 3375485) (lf 1122437) (lf 1122437)) (node (lf 1062946280693907596) (lf 9150422829054728552500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174948559) (lf 1130525561388253192) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090831) (lf 8560199058696801173524) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10134659219) (lf 954875280517398604) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 8412679167994082541622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 138003608223776) (lf 14564384981) (lf 14564384981)) (node (lf 2023543) (lf 7969786158045244817434) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 8855247889082935050268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 1008918473160212556) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944727638820388896) (lf 1130525566220091472) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3383707) (lf 6494019617145101828134) (lf 3383707) (lf 3383707))) (node (node (lf 98967590576260) (lf 98967589650476) (lf 98967590576260) (lf 98967590576260)) (node (lf 58829979607107) (lf 9150639020528540401750) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870068535266164902) (lf 8559964867118130970636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195211) (lf 8191327254005001420868) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 8781623067663315697738) (lf 548875)) (node (lf 7046750217) (lf 8265096202707324796972) (lf 7046750217) (lf 7046750217)) (node (lf 100344827939107644646129676) (lf 126458870415456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712081641) (lf 1071933684510359564) (lf 16712081641) (lf 16712081641))) (node (node (lf 95118293049477) (lf 10470121500) (lf 95118293049477) (lf 95118293049477)) (node (lf 131953275011216) (lf 9150548929844295155764) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134419) (lf 137998641659924) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 8560145016600784257046) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537312389) (lf 123154631229530) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078618) (lf 9150666024534118629430) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909905947) (lf 1130522264866586662) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153058410315284712) (lf 8781650062872800903194) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86322065875085) (lf 8633995046589074866204) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 136353133035596) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 8559964864919107715080) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 8781587019075087368230) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 9150611975841031946284) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 9150639029324633423974) (lf 7449747535) (lf 7449747535)) (node (lf 9224444022773874507946) (lf 8560181039900245147660) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1302673) (lf 1026919680415924276) (lf 1302673) (lf 1302673)) (node (lf 4094074917) (lf 9150620987438333214772) (lf 4094074917) (lf 4094074917)) (node (lf 48934106488855) (lf 1130514567211335702) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007699) (lf 8560226081394077073430) (lf 1007699) (lf 1007699))) (node (node (lf 84023517546408279781031942) (lf 1053968765970890854) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292319) (lf 1053944574500356154) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 1130507971886301232) (lf 6241820701) (lf 6241820701)) (node (lf 761917) (lf 999907975236206624) (lf 761917) (lf 761917))) (node (node (lf 6375596055) (lf 1035913683048022044) (lf 6375596055) (lf 6375596055)) (node (lf 14027382981) (lf 125358553464916) (lf 14027382981) (lf 14027382981)) (node (lf 9003056068993060733092) (lf 7453232278088559411208) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408169) (lf 8560226092389193351210) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 8486322028001467220020) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1130480481410842632) (lf 16040845519) (lf 16040845519)) (node (lf 16175177957) (lf 6125012668180596998164) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 1116992772475125814) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 9150503894947532996662) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 1130522264061280282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859795) (lf 1071941381091754010) (lf 1859795) (lf 1859795))) (node (node (lf 14496743560) (lf 8486276978811053899804) (lf 14496743560) (lf 14496743560)) (node (lf 13624713411) (lf 7896161338824648720460) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926440472734) (lf 1130514570432561222) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162371) (lf 8781397866791225835556) (lf 3162371) (lf 3162371))) (node (node (lf 2886000675) (lf 9150666010240467468316) (lf 2886000675) (lf 2886000675)) (node (lf 15638077577) (lf 14362034262) (lf 15638077577) (lf 15638077577)) (node (lf 131407277777063) (lf 8781650052977196253192) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244351) (lf 8560289146082511536176) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 8265060178308352278580) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 1130485979237498892) (lf 14027432081) (lf 14027432081)) (node (lf 131957436268774) (lf 8559982887014198624278) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10403111059) (lf 1080976070084001868) (lf 10403111059) (lf 10403111059)) (node (lf 991285) (lf 1035927976699183158) (lf 991285) (lf 991285)) (node (lf 15101272279) (lf 1130496975964553252) (lf 15101272279) (lf 15101272279)) (node (lf 7986798679) (lf 8781532969282489057306) (lf 7986798679) (lf 7986798679))) (node (node (lf 711654513434574986) (lf 7527091322972686172188) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11953940561512599404548) (lf 8855446073854818779212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214564942040) (lf 1044953869060997208) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260681) (lf 7969786164642314584102) (lf 3260681) (lf 3260681))) (node (node (lf 3691372583) (lf 8264961094718503436332) (lf 3691372583) (lf 3691372583)) (node (lf 113813212455107) (lf 136353804124246) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047274597) (lf 7010456379322219577356) (lf 7047274597) (lf 7047274597)) (node (lf 3391821) (lf 7674755370644922777670) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 8781623070961850581072) (lf 77978150488493595035746308)) (node (lf 303113) (lf 116559775957036) (lf 303113) (lf 303113)) (node (lf 121509793849485) (lf 131956428636256) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076801099) (lf 8191102043237306908684) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 6346382602072256233604) (lf 954857688331354156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 1116991671688183860) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 1130512368053829652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506789224625) (lf 7969876227838769135638) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295408773) (lf 136348502523994) (lf 14295408773) (lf 14295408773)) (node (lf 4094124077) (lf 9150503897146556252218) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 1044926381270302758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 1044926379994693664) (lf 2056315) (lf 2056315))) (node (node (lf 120956816408716) (lf 954848888949997596) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736546106338197510) (lf 9150548947436481200212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304280644) (lf 747672307484590088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 8781650069469870669862) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 9150620983040286703660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 136354877866086) (lf 6375989319) (lf 6375989319)) (node (lf 7315742797) (lf 7969930265536739541004) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302663) (lf 12080021511) (lf 1302663) (lf 1302663)) (node (lf 99517816152213) (lf 9150666023434607001652) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1130531059885998102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 8560289131788860375062) (lf 679987) (lf 679987))) (node (node (lf 14429708439) (lf 1080992562758418538) (lf 14429708439) (lf 14429708439)) (node (lf 1556656) (lf 123157785346106) (lf 1556656) (lf 1556656)) (node (lf 15101304989) (lf 1130525564072607792) (lf 15101304989) (lf 15101304989)) (node (lf 2056413) (lf 1071967769371164704) (lf 2056413) (lf 2056413))) (node (node (lf 14966579355) (lf 8412724189696705167388) (lf 14966579355) (lf 14966579355)) (node (lf 15638077639) (lf 126458065109076) (lf 15638077639) (lf 15638077639)) (node (lf 61029942616135) (lf 8560036922513145774088) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391789) (lf 7674737344151785357360) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 100067638165556) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418129) (lf 1130493675550572552) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676909) (lf 747678904554356756) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 102263910252602) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 8265096208204882935862) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 137999715434528) (lf 1777753) (lf 1777753)) (node (lf 991349) (lf 7453250302382673575962) (lf 991349) (lf 991349))) (node (node (lf 32437539397651) (lf 6862999529118679597084) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161600707) (lf 8855392030659290234956) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051105) (lf 1130531063107223622) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227907) (lf 8560081973902582349860) (lf 3227907) (lf 3227907))) (node (node (lf 3557138469) (lf 7527082324569524437036) (lf 3557138469) (lf 3557138469)) (node (lf 1044949476048404616) (lf 9150593984532266614870) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 127008828350631) (lf 7010429357724455305228) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178821) (lf 8560226103384309628990) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1269899) (lf 128652189450247) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 9150503893848021368884) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 1130494775330652172) (lf 15101206673) (lf 15101206673)) (node (lf 131407344877774) (lf 972859988789952534) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14161240211) (lf 116557561413716) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 12214550582) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272277) (lf 1130517866685792292) (lf 15101272277) (lf 15101272277)) (node (lf 16712130775) (lf 8560181047596826542106) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 8855464088253328293964) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 1071978764957499486) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 8191210143922015158310) (lf 3244301) (lf 3244301))) (node (node (lf 15436406918) (lf 7822257251347178405932) (lf 15436406918) (lf 15436406918)) (node (lf 1053955576194228418) (lf 1117018059967332442) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66528037642341) (lf 7969687071156861091852) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211601) (lf 7969930297422576746566) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 8781650096957661364312) (lf 1138823)) (node (lf 860209) (lf 1035922479141044268) (lf 860209) (lf 860209)) (node (lf 8707800064226900869260) (lf 126459138850916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133265261609002) (lf 7453250294686092181516) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7527046286980775231620) (lf 1053936880133685292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550840499) (lf 8855446060660679245876) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406084) (lf 1130488178931875862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107209818288) (lf 7969885235038023893014) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117110136348821) (lf 1080987065200279648) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 8855392020763685584954) (lf 4094009373) (lf 4094009373)) (node (lf 6510321755) (lf 1130507971483648042) (lf 6510321755) (lf 6510321755)) (node (lf 2056427) (lf 1071953475719790624) (lf 2056427) (lf 2056427))) (node (node (lf 2214846491) (lf 8855392004271011168284) (lf 2214846491) (lf 2214846491)) (node (lf 13893165251) (lf 14227816532) (lf 13893165251) (lf 13893165251)) (node (lf 107598678076773038304034852) (lf 6125057697579801018376) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277083) (lf 8560081977201117233194) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578930204810) (lf 128654404042796) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14027448519) (lf 136355548954736) (lf 14027448519) (lf 14027448519)) (node (lf 7584194605) (lf 8191327223218675843084) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 837769595577647158) (lf 1187857) (lf 1187857)) (node (lf 134152566636692) (lf 7896044233139708969014) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610110881943) (lf 1130494776270176282) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007251) (lf 747682203089240090) (lf 2007251) (lf 2007251))) (node (node (lf 10134659209) (lf 16643981319) (lf 10134659209) (lf 10134659209)) (node (lf 2097328) (lf 9150620990736868098106) (lf 2097328) (lf 2097328)) (node (lf 1008927826794610844) (lf 1130514569895690302) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 1941725) (lf 999917870841004064) (lf 1941725) (lf 1941725))) (node (node (lf 999903581552459926) (lf 123155772080156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564335813) (lf 9150666041026793046100) (lf 14564335813) (lf 14564335813)) (node (lf 65428391780423) (lf 7969786148149640167432) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375413) (lf 8781541988576371720240) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 8264979113515059462196) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487312) (lf 1130512367248523272) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856929871) (lf 8191147083631627206676) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 936845489248239752) (lf 1053944576715079738) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1107989974220161190) (lf 8855392018564662329398) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 138001460477984) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040053) (lf 8560054946807259938842) (lf 2040053) (lf 2040053))) (node (node (lf 50031738707987) (lf 810733700873879580) (lf 50031738707987) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 8634040108973627719756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 1130525565817438282) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 8191327236412815376420) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 8486313016404165951532) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 8855473100950141190230) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 7305586270103599759372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 7969903274725300846660) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42334217805837) (lf 918820095219302428) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 8265096207105371308084) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1130512367516958732) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 8560027923010472411158) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 1080980468130512980) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 8486529194683838267446) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777877) (lf 1130534359360454692) (lf 1777877) (lf 1777877)) (node (lf 16577650871) (lf 7969930273233320935450) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 8633913981795782049820) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609413) (lf 8855473095452583051340) (lf 15369609413) (lf 15369609413)) (node (lf 6913024067) (lf 5682227753418909384712) (lf 6913024067) (lf 6913024067)) (node (lf 3211535) (lf 7453376409769309945894) (lf 3211535) (lf 3211535))) (node (node (lf 319525) (lf 102266124582956) (lf 319525) (lf 319525)) (node (lf 1053954476615417994) (lf 1117021358502264922) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404901) (lf 855760899175350284) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375445) (lf 8560262136579375169606) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 8560226109981379395658) (lf 286725)) (node (lf 7046832167) (lf 9150503889449974857772) (lf 7046832167) (lf 7046832167)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016103) (lf 972854491231813644) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293082253) (lf 1053928084040663068) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 963869282344288308) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510992432) (lf 8191147084731138834454) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295408787) (lf 1080981567642140758) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276699) (lf 126456051843126) (lf 105015911276699) (lf 105015911276699)) (node (lf 2040025) (lf 1130512369261789222) (lf 2040025) (lf 2040025)) (node (lf 13872496543863466164312) (lf 8560262112390119358490) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 51129505521677) (lf 918820091930968092) (lf 51129505521677) (lf 51129505521677)) (node (lf 125908377247941) (lf 128656551526476) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 666607513789169672) (lf 15772475619) (lf 15772475619)) (node (lf 3195157) (lf 7969930279830390702118) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 123156845821996) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 131956697071716) (lf 5436465227) (lf 5436465227)) (node (lf 9224444023324234498218) (lf 8191147079233580695564) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 647215) (lf 954862086377865268) (lf 647215) (lf 647215)) (node (lf 1482805) (lf 9150611980239078457396) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130500273559961622) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 8560199059796312801302) (lf 974947) (lf 974947))) (node (node (lf 10256777031044682629126) (lf 1080989264223535204) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732412989545260630046) (lf 9150548933142830039098) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321741) (lf 1130525563669954602) (lf 6510321741) (lf 6510321741)) (node (lf 958525) (lf 1071964470836232224) (lf 958525) (lf 958525))) (node (node (lf 4228112411) (lf 8412679153700431380508) (lf 4228112411) (lf 4228112411)) (node (lf 15503909063) (lf 9150593983432754987092) (lf 15503909063) (lf 15503909063)) (node (lf 130307497435301) (lf 6272640657369000624136) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277089) (lf 8781541985277836836906) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 7822239241346715402292) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 138000521404464) (lf 16040714443) (lf 16040714443)) (node (lf 15906726117) (lf 8781695091172493295628) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731785) (lf 1026920779927552054) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 8412634131997808754742) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116066455) (lf 1130512368456482842) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056419) (lf 972862187813208090) (lf 2056419) (lf 2056419))) (node (node (lf 118757323341960) (lf 6715389547731715719196) (lf 118757323341960) (lf 118757323341960)) (node (lf 5570617411) (lf 9150666026733141884986) (lf 5570617411) (lf 5570617411)) (node (lf 123160269340878) (lf 1130512371275055172) (lf 123160269340878) (lf 123160269340878)) (node (lf 17248952545) (lf 6494001601647080685604) (lf 17248952545) (lf 17248952545))) (node (node (lf 1297089471455674384) (lf 126454307012636) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15637979273) (lf 1053959967663145046) (lf 15637979273) (lf 15637979273)) (node (lf 128108608643239) (lf 8560181037701221892104) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359035) (lf 8191327243009885143088) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187977) (lf 3391869) (lf 1187977) (lf 1187977)) (node (lf 1062944631225090188) (lf 102266661453876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 1130531058946473992) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 8560226080294565445652) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403094675) (lf 112159514902604) (lf 10403094675) (lf 10403094675)) (node (lf 450613) (lf 8855401025763917086774) (lf 450613) (lf 450613)) (node (lf 14564384981) (lf 138004279394336) (lf 14564384981) (lf 14564384981)) (node (lf 8121147495) (lf 8560081968405024210970) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008792731) (lf 9150395794262824747036) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412128261) (lf 1080976068271882316) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025212113) (lf 1130531063778312272) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178761) (lf 8560054953404329705510) (lf 3178761) (lf 3178761))) (node (node (lf 125356406571173) (lf 6863008545114027376684) (lf 125356406571173) (lf 125356406571173)) (node (lf 99739700883462732043010058) (lf 128657222615126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 6051225687487578062860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244363) (lf 8781623064364780814404) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 8781695125257353756746) (lf 286739)) (node (lf 401445) (lf 8634031084182186917932) (lf 401445) (lf 401445)) (node (lf 100344827939109294114897932) (lf 9150639026026098540640) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621465828) (lf 7969732107153134878732) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112710479093893) (lf 819749699509993516) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (node (lf 963886882651390098) (lf 1130494775867523092) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 132507192074449) (lf 7305793441184017317910) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147990677) (lf 125353654517850) (lf 12147990677) (lf 12147990677)) (node (lf 1126004372998013082) (lf 131953610063926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232909840411) (lf 1130525563401519142) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058410315284696) (lf 8781695098869074690074) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121506572230805) (lf 9150503880653881835548) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670172895966150788) (lf 8412679184486756958292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930430971973) (lf 693629111553441800) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211543) (lf 8191327237512327004198) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 125355869110316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 128658296356966) (lf 5302214727) (lf 5302214727)) (node (lf 1941613) (lf 8781541968785162420236) (lf 1941613) (lf 1941613))) (node (node (lf 1695889) (lf 1053941278180196404) (lf 1695889) (lf 1695889)) (node (lf 4094074901) (lf 126455917625396) (lf 4094074901) (lf 4094074901)) (node (lf 52232641470535) (lf 1130517865746268182) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007667) (lf 8781587010278994346006) (lf 1007667) (lf 1007667))) (node (node (lf 12282159251) (lf 1080990363735162982) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309471) (lf 1116994970223067194) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241755165) (lf 1130512369932877872) (lf 6241755165) (lf 6241755165)) (node (lf 14020074998952721350716) (lf 1044943972181000224) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 6375858207) (lf 1053928081825939484) (lf 6375858207) (lf 6375858207)) (node (lf 14564253893) (lf 8634112170965712289876) (lf 14564253893) (lf 14564253893)) (node (lf 9003074083391570215076) (lf 7674593206973476683784) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457321) (lf 8560262121186212380714) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 8633895980591412068404) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297862) (lf 1130485978969063432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177933) (lf 7010456383720266088468) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436088337) (lf 12214919222) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 112162400469046) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076770979996205891734) (lf 1130525562596212762) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 8191102050933888303130) (lf 1859763) (lf 1859763))) (node (node (lf 14496727176) (lf 8855211860285916020764) (lf 14496727176) (lf 14496727176)) (node (lf 14161584323) (lf 954875277229064268) (lf 14161584323) (lf 14161584323)) (node (lf 122609909481630) (lf 1130517868967493702) (lf 122609909481630) (lf 122609909481630)) (node (lf 3187075) (lf 7969759141945038684196) (lf 3187075) (lf 3187075))) (node (node (lf 3422904355) (lf 131951865233436) (lf 3422904355) (lf 3422904355)) (node (lf 15638143113) (lf 8412724221582542372950) (lf 15638143113) (lf 15638143113)) (node (lf 135805324288167) (lf 8781695088973470040072) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277119) (lf 8781650074967428808752) (lf 3277119) (lf 3277119)))) (node (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 8412634130898297126964) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353741) (lf 1130488178260787212) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796814) (lf 8781343815899115896854) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013723795) (lf 1117004867103031372) (lf 12013723795) (lf 12013723795)) (node (lf 171531867439156) (lf 1053942375477100598) (lf 171531867439156) (lf 171531867439156)) (node (lf 16711885015) (lf 1130507971080994852) (lf 16711885015) (lf 16711885015)) (node (lf 7986798647) (lf 7453376403172240179226) (lf 7986798647) (lf 7986798647))) (node (node (lf 837756402579759242) (lf 7822239228152575868956) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 13758931139) (lf 9150593979034708475980) (lf 13758931139) (lf 13758931139)) (node (lf 1153045214564942032) (lf 1130531064315183192) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326217) (lf 8191147093527231856678) (lf 3326217) (lf 3326217))) (node (node (lf 6912663591) (lf 8855256905078282829868) (lf 6912663591) (lf 6912663591)) (node (lf 129206509478091) (lf 1053965465221333082) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 7305604284502109274124) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457357) (lf 8191264204709729747014) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 8781650092559614853200) (lf 1138821)) (node (lf 860197) (lf 8265105209906579554348) (lf 860197) (lf 860197)) (node (lf 114912724033677) (lf 136354475212896) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076801067) (lf 8560036924712169029644) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7526974222789667537028) (lf 94567328858156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691405347) (lf 12080332852) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726248130400632852) (lf 1130514567077117972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419117745) (lf 8560172038198548529174) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14295670933) (lf 136348770959450) (lf 14295670933) (lf 14295670933)) (node (lf 4094124061) (lf 112162668904506) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 1130531060959739942) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007723) (lf 891809487940616224) (lf 1007723) (lf 1007723))) (node (node (lf 990878240020267148) (lf 8265096193911231774748) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 117661971955796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 107598678076773038304280612) (lf 999873890375434248) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 8781695105466144456742) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 126455380754476) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 9150666053121420951658) (lf 7449731143) (lf 7449731143)) (node (lf 7315742765) (lf 8191291194421656813580) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695879) (lf 12080701492) (lf 1695879) (lf 1695879)) (node (lf 134152566751396) (lf 131953475846196) (lf 134152566751396) (lf 134152566751396)) (node (lf 103367511432038939215151126) (lf 1130534358420930582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 8781650060673777647638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429905047) (lf 1117021359777448042) (lf 14429905047) (lf 14429905047)) (node (lf 17181425840) (lf 9150611983537613340730) (lf 17181425840) (lf 17181425840)) (node (lf 14832804045) (lf 1130531061630828592) (lf 14832804045) (lf 14832804045)) (node (lf 2105589) (lf 999913472794427424) (lf 2105589) (lf 2105589))) (node (node (lf 12819095703) (lf 8486511165991677591580) (lf 12819095703) (lf 12819095703)) (node (lf 14027382921) (lf 8855491114249139077204) (lf 14027382921) (lf 14027382921)) (node (lf 61029942616103) (lf 8781397851398063046664) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457325) (lf 7969885249331675054128) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 7527109350565335220276) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192721) (lf 1130494775062216712) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906480301) (lf 855765297221861396) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 1008908580441292858) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322647) (lf 8412670160794827784246) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 137999849668640) (lf 53332287348821) (lf 53332287348821)) (node (lf 958565) (lf 7674611231267590848538) (lf 958565) (lf 958565))) (node (node (lf 50029725442067) (lf 7527082315773431414812) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235342531) (lf 9150539935839179931724) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 1130534361642156102) (lf 53332690018385) (lf 53332690018385)) (node (lf 3252619) (lf 8191210142822503530532) (lf 3252619) (lf 3252619))) (node (node (lf 6778363941) (lf 7822230229749414133804) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874094915720) (lf 123159664394326) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 135805726941351) (lf 7453151215494289850380) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195205) (lf 8560262132181328658494) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1400971) (lf 774704907143184412) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 112162266251316) (lf 7449468971) (lf 7449468971)) (node (lf 16174948497) (lf 1130496974353940492) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 999881586956828694) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1008922874092453972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064422427) (lf 8634085132875273601078) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930389) (lf 1130525563267301412) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130743) (lf 8781541976481743814682) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 7822257242551085383708) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 9150611993433217990732) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 1130534363252768862) (lf 6913040483) (lf 6913040483)) (node (lf 3260685) (lf 8560145025396877279270) (lf 3260685) (lf 3260685))) (node (node (lf 126456052375686) (lf 8486340038001930223660) (lf 126456052375686) (lf 126456052375686)) (node (lf 927853687049044106) (lf 15301640282) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584161893) (lf 8781343810401557757964) (lf 7584161893) (lf 7584161893)) (node (lf 3244369) (lf 8191291226307494019142) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 8781695132953935151192) (lf 1204359)) (node (lf 7046832137) (lf 1080958476085837868) (lf 7046832137) (lf 7046832137)) (node (lf 8707854109071898132620) (lf 8855491123045232099428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288167125515646877738) (lf 7969759128750899150860) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 253969) (lf 1080958477897957420) (lf 253969) (lf 253969)) (node (lf 12148170899) (lf 9150593965840568942644) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 137998775877654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818463007429755056) (lf 8560181045397803286550) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117110136283269) (lf 1117015862219309152) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 9150539925943575281722) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 1130512369530224682) (lf 6241869909) (lf 6241869909)) (node (lf 2056379) (lf 909834881834975264) (lf 2056379) (lf 2056379))) (node (node (lf 2214846487) (lf 9150539909450900865052) (lf 2214846487) (lf 2214846487)) (node (lf 14430036163) (lf 8412724220483030745172) (lf 14430036163) (lf 14430036163)) (node (lf 128108474425509) (lf 6493992579054663139336) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490077) (lf 7305793452179133595690) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578930204810) (lf 9150666019036560490540) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14966989007) (lf 137999045009434) (lf 14966989007) (lf 14966989007)) (node (lf 7315693645) (lf 8560262104693537964044) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140957193) (lf 918834388870463542) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 8633913996089433210934) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1130496975293464602) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 792718200034033690) (lf 2056439) (lf 2056439))) (node (node (lf 14563860629) (lf 16644104312) (lf 14563860629) (lf 14563860629)) (node (lf 1597507) (lf 126456320278586) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1130517868430622782) (lf 1826911) (lf 1826911)) (node (lf 1153058959936815324) (lf 1044953867785797664) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 53328528793629) (lf 9150611967044938924060) (lf 53328528793629) (lf 53328528793629)) (node (lf 15638077637) (lf 131955623329876) (lf 15638077637) (lf 15638077637)) (node (lf 61029808136231) (lf 8560081958509419560968) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391797) (lf 8560199074089963962416) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 8486340042399976734772) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078771728) (lf 1130514566271811592) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13503521126143398363182) (lf 8560081965106489327636) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 1080966174479351866) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 116560447045686) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549304248956297302) (lf 138001997414432) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2007269) (lf 8781415875692177211418) (lf 2007269) (lf 2007269))) (node (node (lf 85231410240267290920763402) (lf 8264952078723155656732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 8855401037858544992332) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1130531063375659082) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 8560262117887677497380) (lf 3449251) (lf 3449251))) (node (node (lf 125906229502117) (lf 8633886968994110799916) (lf 125906229502117) (lf 125906229502117)) (node (lf 50033081294923) (lf 9150621006130030886998) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266394278) (lf 7453160222693544607756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 7969930296323065118788) (lf 3260743) (lf 3260743)))) (node (node (node (lf 80999653353768227677749252) (lf 954848892238331932) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 8486457135990288580660) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1130514566540247052) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 8191102048734865047574) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801122309) (lf 1117009265149542484) (lf 46732801122309) (lf 46732801122309)) (node (lf 32439015923739) (lf 8855464076158700388406) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 1130496976098770982) (lf 16711885013) (lf 16711885013)) (node (lf 1117028512710705334) (lf 8191291202118238208026) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 33537051025429) (lf 8855274910680699322396) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758931077) (lf 9150621000632472748108) (lf 13758931077) (lf 13758931077)) (node (lf 6913024035) (lf 630578716770140168) (lf 6913024035) (lf 6913024035)) (node (lf 3244303) (lf 8191246172719034187814) (lf 3244303) (lf 3244303))) (node (node (lf 2617548809) (lf 8412634126500250615852) (lf 2617548809) (lf 2617548809)) (node (lf 1053955576127045770) (lf 15704342618) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835916005) (lf 882782497342226444) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391829) (lf 8781623065464292442182) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 8781587038866296668234) (lf 548869)) (node (lf 319497) (lf 112161729380396) (lf 319497) (lf 319497)) (node (lf 44535388872717) (lf 125359358771296) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 999876089398689804) (lf 16175145189) (lf 16175145189))) (node (node (lf 112710479126669) (lf 1080949681804935196) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 8265105214304626065460) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 1130485979774369812) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510795824) (lf 8560081966206000955414) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516339626131) (lf 1117010364661170262) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015911211163) (lf 9150639002936354357302) (lf 105015911211163) (lf 105015911211163)) (node (lf 52233044189211) (lf 1130514568285077542) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905775456473) (lf 8781623041275036631066) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663781805736280084) (lf 8265060165114212745244) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747289221) (lf 9150666036628746534988) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 8559955857719852957704) (lf 15504007363) (lf 15504007363)) (node (lf 3227925) (lf 8191291208715307974694) (lf 3227925) (lf 3227925)))) (node (node (node (lf 873778601320824964) (lf 3457381) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 58827026571307) (lf 8634103141776224976940) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 136354743648356) (lf 5436465223) (lf 5436465223)) (node (lf 9224444023324234301610) (lf 8560081960708442816524) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81605370723245044590002182) (lf 98965375369268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4094074931) (lf 125356405981236) (lf 4094074931) (lf 4094074931)) (node (lf 52232775721031) (lf 1130507970141470742) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 7969930271034297679894) (lf 974931) (lf 974931))) (node (node (lf 10256777044238822162438) (lf 15301640203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819325111) (lf 117660227125306) (lf 12819325111) (lf 12819325111)) (node (lf 6510321693) (lf 1130531061228175402) (lf 6510321693) (lf 6510321693)) (node (lf 893021) (lf 936857579513495584) (lf 893021) (lf 893021))) (node (node (lf 6375596059) (lf 117658213859356) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 123159530176596) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 6494001586253917896712) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 7969903260431649685546) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3506545) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 7896026217641687826484) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972615) (lf 138001460928574) (lf 14966972615) (lf 14966972615)) (node (lf 15906726093) (lf 8559964871516177481748) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288473609) (lf 1053942377691824182) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 8486421108292781178934) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1130514567479771162) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056403) (lf 999883785980084250) (lf 2056403) (lf 2056403))) (node (node (lf 14496743572) (lf 7822194192156302082076) (lf 14496743572) (lf 14496743572)) (node (lf 6644359235) (lf 131953878499386) (lf 6644359235) (lf 6644359235)) (node (lf 123160269340830) (lf 1130525565414785092) (lf 123160269340830) (lf 123160269340830)) (node (lf 2105585) (lf 8191102056431446442020) (lf 2105585) (lf 2105585))) (node (node (lf 1297089471455658000) (lf 9150638988642703196188) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 15638143185) (lf 1080981565830021206) (lf 15638143185) (lf 15638143185)) (node (lf 135805726957799) (lf 8560226073697495678984) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506491) (lf 8560262124484747264048) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 7822338320538517733428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206733) (lf 1130534357481406472) (lf 15101206733) (lf 15101206733)) (node (lf 131407411994831) (lf 8781650059574266019860) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013707411) (lf 1026932874555457612) (lf 12013707411) (lf 12013707411)) (node (lf 8120623157) (lf 117659958689846) (lf 8120623157) (lf 8120623157)) (node (lf 15101272279) (lf 138004682096672) (lf 15101272279) (lf 15101272279)) (node (lf 8121147479) (lf 7305793443383040573466) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 98966515908636) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042021381) (lf 1117004865827717196) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179345) (lf 1130534362313244752) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211529) (lf 8781415882289246978086) (lf 3211529) (lf 3211529))) (node (node (lf 125355869642884) (lf 7527091331768779194412) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 9150666042126304673878) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 6125012663782550487052) (lf 1908841) (lf 1908841)) (node (lf 3260747) (lf 8781650085962545086532) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 8191327260602071187536) (lf 548883)) (node (lf 3288637449) (lf 8855392013067104190508) (lf 3288637449) (lf 3288637449)) (node (lf 114912724082885) (lf 128657893703776) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030211084363) (lf 8191093036038052151308) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112711552835717) (lf 837764098019508268) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 1008905279020679220) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1130496974890811412) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 7453367393773962166294) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295474325) (lf 128652189450330) (lf 14295474325) (lf 14295474325)) (node (lf 1126002723126591642) (lf 136351656640566) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 50033349713947) (lf 1044926380867649574) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531563521933528) (lf 999889283538255904) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86321998758028) (lf 112160655638556) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 8634040113371674230868) (lf 1630279) (lf 1630279)) (node (lf 59930430971941) (lf 6125012661583527231496) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227927) (lf 8560262118987189125158) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 8634112148975479734316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 9150666050922397696102) (lf 6375989323) (lf 6375989323)) (node (lf 7584194667) (lf 7969903243938975268876) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302667) (lf 1080962875944468532) (lf 1302667) (lf 1302667)) (node (lf 3557072917) (lf 8855491096656953032756) (lf 3557072917) (lf 3557072917)) (node (lf 65427317907527) (lf 1130522263792844822) (lf 65427317907527) (lf 65427317907527)) (node (lf 811091) (lf 8191327228716233981974) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 15436144742) (lf 14429642899) (lf 14429642899)) (node (lf 105015844192414) (lf 12482986042) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305045) (lf 1130514568956166192) (lf 15101305045) (lf 15101305045)) (node (lf 2105595) (lf 936859778536783904) (lf 2105595) (lf 2105595))) (node (node (lf 10671579287) (lf 1116978477548650524) (lf 10671579287) (lf 10671579287)) (node (lf 13356277897) (lf 8855473099850629562452) (lf 13356277897) (lf 13356277897)) (node (lf 9003074085041038983332) (lf 7969741112153366380552) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195179) (lf 8781650071668893925418) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3506547) (lf 73735) (lf 73735)) (node (lf 90673421238057828838834188) (lf 8855256909476329340980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1130488177992351752) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 7969687075554907602964) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 12214951990) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 7896161326730020814902) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 1130531060154433562) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1728691) (lf 8560036932408750424090) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 8265096220299510841420) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1130522267014070342) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 8560054952304818077732) (lf 3195139) (lf 3195139))) (node (node (lf 6644129827) (lf 136349911810076) (lf 6644129827) (lf 6644129827)) (node (lf 1044953874766020804) (lf 8634085150467459645526) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 128108608413863) (lf 6051198665889813790732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 8781695110963702595632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8633995059783214399540) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 137998104789004) (lf 132505178579089) (lf 132505178579089)) (node (lf 131957436268750) (lf 891795194289324054) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 14161207443) (lf 13691347020) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1080963973643976758) (lf 1531963) (lf 1531963)) (node (lf 1777879) (lf 1130512369127571492) (lf 1777879) (lf 1777879)) (node (lf 7986667575) (lf 7674737332057157451802) (lf 7986667575) (lf 7986667575))) (node (node (lf 837755303000948874) (lf 8264961085922410414108) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14295802051) (lf 123158993305676) (lf 14295802051) (lf 14295802051)) (node (lf 1153045214564909264) (lf 1130534362850115672) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178765) (lf 8560081975002093977638) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120685952352403462) (lf 9150404810258172526636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 1117015860944044122) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584161895) (lf 7453178237092054122508) (lf 7584161895) (lf 7584161895)) (node (lf 3490125) (lf 8560199086184591867974) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8781695128555888640080) (lf 1204357)) (node (lf 7046733833) (lf 9150548925446248644652) (lf 7046733833) (lf 7046733833)) (node (lf 8707854109071898132676) (lf 8855473108646722584676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076604459) (lf 8781397853597086302220) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 1026915282369413164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405331) (lf 8486511179185817124916) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 1130525562193559572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464107210014928) (lf 7453376400973216923670) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 99516339626117) (lf 1106010) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074925) (lf 7896161328929044070458) (lf 4094074925) (lf 4094074925)) (node (lf 104576584816600607743361050) (lf 1130534359494672422) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 999895880608120864) (lf 1007707) (lf 1007707))) (node (node (lf 120956816359564) (lf 8412670146501176623132) (lf 120956816359564) (lf 120956816359564)) (node (lf 12027736550504854511622) (lf 1008922871206723668) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 107598678058756990325784612) (lf 1044909887320227848) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195163) (lf 7305703380186586021930) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 4630683653) (lf 4630683653)) (node (lf 102266125508746) (lf 8855491092258906521644) (lf 102266125508746) (lf 102266125508746)) (node (lf 7449862223) (lf 131957099724906) (lf 7449862223) (lf 7449862223)) (node (lf 7584194661) (lf 8560226075896518934540) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695903) (lf 12080021515) (lf 1695903) (lf 1695903)) (node (lf 134152566751380) (lf 136351522422836) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441748119) (lf 137999044313114) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023669) (lf 8781695096670051434518) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145171) (lf 15704612970) (lf 118209782145171) (lf 118209782145171)) (node (lf 2097342) (lf 125356808634426) (lf 2097342) (lf 2097342)) (node (lf 14832803997) (lf 1130534360165761072) (lf 14832803997) (lf 14832803997)) (node (lf 2105581) (lf 1044949469739221024) (lf 2105581) (lf 2105581))) (node (node (lf 14966579351) (lf 8855446047466539712540) (lf 14966579351) (lf 14966579351)) (node (lf 15638143175) (lf 9150639019429028773972) (lf 15638143175) (lf 15638143175)) (node (lf 57731273252903) (lf 6494019600652427411464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 8191246178216592326704) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 7822257255745224917044) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 1130496974085505032) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1957999) (lf 1044916484389994516) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 1035930178205564986) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 8486457137089800208438) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 138000118136864) (lf 66526426882133) (lf 66526426882133)) (node (lf 958549) (lf 7969759136447480545306) (lf 958549) (lf 958549))) (node (node (lf 50031738724379) (lf 7822230220953321111580) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 116561923440716) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 1130517869235929162) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260675) (lf 8191237164420267802660) (lf 3260675) (lf 3260675))) (node (node (lf 6778429477) (lf 7896017206044386557996) (lf 6778429477) (lf 6778429477)) (node (lf 1044953874766020744) (lf 8486529212276024311894) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 131407143297191) (lf 675616912067182604) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 7674737355146901635140) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1663115) (lf 819740903416971292) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 7896161325630509187124) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906966672) (lf 1130500272888872972) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946257) (lf 1044917583901622294) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 1035944471856726100) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 8855446061760190873654) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 1044925281758674980) (lf 15101272277) (lf 15101272277)) (node (lf 16577781975) (lf 7674755346455666966554) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 837755298638151708) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 125358016593996) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1130534363923857512) (lf 7181475939) (lf 7181475939)) (node (lf 3326221) (lf 8191237165519779430438) (lf 3326221) (lf 3326221))) (node (node (lf 126456052375686) (lf 8855274919476792344620) (lf 126456052375686) (lf 126456052375686)) (node (lf 8634004080183119200394) (lf 1053968763756265562) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121032805) (lf 738667307118886924) (lf 8121032805) (lf 8121032805)) (node (lf 3260753) (lf 8560226107782356140102) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 860169) (lf 1116987273641672748) (lf 860169) (lf 860169)) (node (lf 8707854107422429315212) (lf 9150639028225121796196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411765419) (lf 8560054939110678544396) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385041) (lf 1116987274916986924) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 123157382692916) (lf 12550856883) (lf 12550856883)) (node (lf 9002984002601856041108) (lf 1130493676490096662) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974965) (lf 7674755344256643710998) (lf 974965) (lf 974965))) (node (node (lf 7822230220957683957892) (lf 15033491552) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11732412989545260630046) (lf 116560715481146) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869901) (lf 1130514568553513002) (lf 6241869901) (lf 6241869901)) (node (lf 1007725) (lf 936856480001851424) (lf 1007725) (lf 1007725))) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 8486511196778003169364) (lf 15503777987) (lf 15503777987)) (node (lf 125909316706469) (lf 8191093033839028895752) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178785) (lf 7674737340853250474026) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (node (lf 128655344099466) (lf 131952938975276) (lf 128655344099466) (lf 128655344099466)) (node (lf 16040730831) (lf 16845283360) (lf 16040730831) (lf 16040730831)) (node (lf 7315693613) (lf 8781623033578455236620) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 954863185889493046) (lf 2214731789) (lf 2214731789)) (node (lf 4228309031) (lf 102266795671606) (lf 4228309031) (lf 4228309031)) (node (lf 135804250415255) (lf 1130500273828397082) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 855768595756744730) (lf 2023651) (lf 2023651))) (node (node (lf 14563860617) (lf 16643981323) (lf 14563860617) (lf 14563860617)) (node (lf 4765294659) (lf 8855491099955487916090) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 1130525565012131902) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018097) (lf 1044957166320730144) (lf 17249018097) (lf 17249018097))) (node (node (lf 1297054836638056464) (lf 125354795368476) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14027366537) (lf 136353669906516) (lf 14027366537) (lf 14027366537)) (node (lf 108203214782563847118798886) (lf 8781442887394336833544) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 7969930285327948841008) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 8633913994989921583156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448525) (lf 1130517864806744072) (lf 14027448525) (lf 14027448525)) (node (lf 13503516619794991923246) (lf 7453367392674450538516) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812111379) (lf 1116994971498381370) (lf 1812111379) (lf 1812111379)) (node (lf 1107986125593821334) (lf 963870381855916086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549304248956297300) (lf 138002265882656) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2007253) (lf 7305703371390492999706) (lf 2007253) (lf 2007253))) (node (node (lf 85232590831888008332066826) (lf 8486313007608072929308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412128323) (lf 9150548943038434689100) (lf 46734412128323) (lf 46734412128323)) (node (lf 12986944728738600517664) (lf 1130534361910591562) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3482023) (lf 8560289139485441769508) (lf 3482023) (lf 3482023))) (node (node (lf 125905692565637) (lf 8855247897879028072492) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 126458199326806) (lf 58829979623499) (lf 58829979623499)) (node (lf 8781695141208057757862) (lf 7674521151578461880332) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293511) (lf 8191291225207982391364) (lf 3293511) (lf 3293511)))) (node (node (node (lf 81000833945388945089052676) (lf 85771235835932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703085) (lf 8855392017465150701620) (lf 7583703085) (lf 7583703085)) (node (lf 5704933395) (lf 1130517865075179532) (lf 5704933395) (lf 5704933395)) (node (lf 62129722695761) (lf 8560036930209727168534) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182836931262867980292) (lf 14228185172) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665770) (lf 125356540198966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711950553) (lf 1130500274633703462) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 8560226083593100328986) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 9150422815860589019164) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674949) (lf 126457528238156) (lf 15369674949) (lf 15369674949)) (node (lf 15504023779) (lf 6124949611188743929864) (lf 15504023779) (lf 15504023779)) (node (lf 3260687) (lf 8191264187117543702566) (lf 3260687) (lf 3260687))) (node (node (lf 7046750245) (lf 8486421102795223040044) (lf 7046750245) (lf 7046750245)) (node (lf 1679437) (lf 1117024657037197402) (lf 1679437) (lf 1679437)) (node (lf 15638257893) (lf 891789696731185164) (lf 15638257893) (lf 15638257893)) (node (lf 3424597) (lf 8781650087062056714310) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p33990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14341f4509b80e6426a862d0631aa1430e3c78122a177037407090ab197942c607087b8a15f000c091509f9aee029a3dcc7b9014d425e428878e9aef1e3c6b7c8510ef91ee63bf905d02451d662588bc48503029c33e878105021d643dc4d499a9233340d58c9a9a93068c0d38cb09933185c655475180d601b465e441580a242c215ad0970ec900e60e4806d082a10446a48d5f00720d0400940018d921ae4000874d056a339c84f8cfb0e621b1c36286bd042a084c6bb8c6707960f141dc83cd1ace410c6a485ad1aaa35bc0668427067e156c3a882d1196a13342558a8703ae2f323a8c05500b607d42d881c507261e6c3cf474d800242ea112c1a302450006000822504b61f9a000c74d015e00023a6cc8519ce02fc0348733218234a400080b3037206d40d88d75196a33440c9817701c2014469b909f0e3642bc05382711a2e07c415e81230f1a1d443cb815d04562722000c22519ce3214120871d065e0af4000817302ee42d46684001817e427c03481bf0f3e1e843a687510f161dc403e8001000600c401481231932319c09d8cb4a1831c7438d823ea177345c0fd8cfaa16f1cc438e871b2167098c84cc075047d1f9e397833a8f37217c3eb4755884e01540d380a70ef21df43a687550fe21f6c22b853f07211d7626884b117c908963ae90a71a5201b4673909f213202ac05781b9036a06c46ba8cb519a234dc84a80e1044a02fc06280cd190a319c6b3803b012e0ffc20884151abe3524286834102be0f943cd883b0fcd0896028806d0e3a1c6c85780a7044a089c5a150af81c2014485750a3819642ea84ccce70e5e426485b833aa13342cc84c82d11a2e1cbc851833b01ae081c63350a3a14e34a43ae90bf216642641688d1704e2014c673909f146a01b485190bca17f1ccc38e871b00e201cc0c98885045221e285ec0b9084642ee0df80a72173425c3cf50a399ce28d405f80c5019a32146338d6700e200ec8515099a1660af4673909f0e5e32d4028833b2132048c3c5874d0f3e42dc0df80bb017e03140668c8518ce359c038803b051611a404b50b782e642d4668909502ee034c64250b58e3a05b6039816ca12b42540bb8071190942ce38e832e946b1b2435e805900b60b7c51a50b181c2029c857c7790ef61df43a687510eaa1e7c3cb878f0382057c29f8124a15706c48474785837e03fc3d088610f091d763ae8a2d0d921ae485582b5056e42b602481e6a15707944f181d719f542a64388848a14f1c7438d8075047542960bb8874a14702e422f8096a14310441fc509981ba038484c483590ce20d284dc71d2135427e0cc871d033606746688cb5213b01cc84dc0eb02e1425e42f8778a12b05cc0ba817719323214845c043012534de38d8433085e28fe6aa90631abd28d638e80b3065d287638e8a1b81560cba4ffc05b03e11d763ae872f0d7a1ae438586090eb9210e02d81f28ebb27fc3ae8a408ec71a143afc75f10851d7669b871b1476179c26983cd0c0e17fc6338a3f146a18bc37285790e0a214c42b87630eba20b442085bf04061a124ffcd370e621cbc36286b90b4e42544ff8a1b07761a5a4ffcd770d721cc436285a70d7a17b44ff83ad0bb5286e38d889d146e28741bd83712116280a4ffc71b113228bc50d837b06e2422c4ff50958d8a1ae439885a7113e287c38d8a3906f60dc484a4d379a6e425a84cd08f19a1425e84b86091481425e398872f0e361b1435e86b90b4e1c241bd83711472287c44f9095940a422e1fd83df1abd34de6b7908b1a2e1c0c6bb86070402081c69b8c672127035c14550918e661b1c35c837f0935423e38e908d80e605c2845cd6f0e0635dc844c05b0bfe07ca843c6df06f214d424d5077a0ee1f12842c4f90e191d863b0885ca10704d416f418782ae061a3dec8670f794206086907b8dc20a6415b45618e5a158483d8864a0e71bd4839481b8abe1b5c23d881b0ffe125283fc04503cd41f608686db05360ada83dc867103141e636f848309ca14dc087849ca0ef21c43dd50758dbe0a6c08a82b689db1bcc27690738e8641c636d870c909b213435a47ff90b21ffa300c6db0c021bc438547c79026207c3e3506f8ff6202e438880aa0db14cc0c9506b8d6a203c42c884c900f21c440347bf90b21efa834c2890171021e29c80870325419e36e85a70e76126a832c30f047301d411c506380ee11041a883fca0c31b8415a47118e821c42187c71d061d417e3ee905d90761e4282dc29b0569416605880b5004d415e31b90558daa166c829c72d104a21644345051889602e2827c7430e211c3e378870e88b7109422d504d8a621082815cb8b20562902825c6db0e21412638d871d1685411e3eb904590be1fc2267c103004d132626786c10991410e39787330ae1151e62e850d18c5103e03b834b081d15162a380b70a89103e207843907e94106244848b0d9e1aec15a903f83c2009a81ec6550d8e1aec81dc5390e7940e628f871707be18cc81bc511206b1cb4405903390e2218a818c8551047219c411502f849a40b639687b5108a21aa815c6550a621cf2814c6cf0d8206bc0d882dca04f1c5c28f83df0a2d409628d8512a047118423980b897a303cc0b54b9197222e8c26b8bd09723136426d8b90a04312142438026a03f146c38b853f09021442204c6390a4a1022382c6d30e09) (ReplayFast.packedGroup 6 0x454e19e9152a2db02dc38d916ca34b1b1435e871b196a179430b90631955468e13e8338a34302bc38d871d039608fc651519985f60c828bbc71b086210d48bb5195863a44b2883c6171a35196e103865aa1f706e466d484b90ce212c35a47cb83960bec349c2410459196e66a8199009e031432d81b9040e343487f87e70d26345c3e58aef99fa08f41098ce88f97441c13a80a70ef21df442f88510f3e1e3c87d4693816e1c6c337868f043e345232dc0c5231e066402791992342080c32d8cc11a5603848ad913d0f1605cc0bb885f18f21d9403090e9005a33b232dc1992332468410180c5015e013c397871b0e3a09dc0fe820b0cb608ec34980e122b644f43c7817302ee21443e58339063e0bec63a90e919d51a4e8c7871b015e1c7411d8751033202ac027913b197e333c65e828b03961a4c3478cc919a210ac30b80a721de1df488881ee8cb746848cc81fd0406048436486bd05c6463c05b86c50e36196c89d8cbf197208f465e82850cde3344894861720c643bc2f28b048cb70664062827703fa02dc027872f0e3601ac070915b227a1e443c7883b10a21dfc3e58339050a029c18f866f05f6055c8ca8aed0cb62bba8d0d1990242463c0dd8199009e32ec68080e122b6468489e878f18e605cc0ba8851191a1f2c64591a319fa09cc17d831ea3330b0c8cc51a3a2de095c67f820f19d146868c78cbb00d603140cc80af009e1c6c38e8177037e467c3d282fb107633f43ba823b048200a403e519f81c201ac0ae87998f321e5c42888610f1e1e84092919d8382466e252854f0a8946661608d00a32f00a40bb807ca32b34a411e8cfaa327013c03051918ab212c4590518f836244d28c6c0b70e3610b42188d511aea462e2eb8672a3131e840df50ff8e3643fa8c3c27b1a51461605b80af009e1c6c678906307fa33bc19e84b10721460e1608d1aa303175c8be8cef042e354a0f9c5b103e545fe2ac845ca2fb02dc38d85cb0ce545ee21b8d36a2f333943478ce6a2ef337c8318cdc99a7335c11e8cd2a2eb1a4c14550b9814e42e40e251738e3a44ba8b8c7db07211f863e787e0a2df01c438d871d04aa08ea8b6c68f0cdd45ae87180a6a2d31dec0535045814e11748228778a2cf066485a90f6a2cb01d4860423d8e361c7403a82530479457e0278cd518e603140df802922be1e928b1c04903c5458617d815ca2bf018441d876aa2bb442c3b9515b81c2048a8acc51b090214fc28951558a7e301a8a4d08f01ca065a89dd13b0b9e44fe02f909b0d921af40a1911f05b944f602780c5033a06fc0918c89a12e1e8a2e7d149191244ec39986c90d7a1cbc36385cf028204ec6658cb719360b74195875d199a44dc26683a1076a44fa89bc7330e5e44dc2a2475d8e661af4397871b0d8e44f22e7d13b057a1af438d86c7189e44d41958a35196e081c10f8cbb199e0b440f98c9b21ee16c42e785cb198a334421a91550eba33328aac04f22aa129409491578f2220ec3ee8396a2ab031402785450a9a153c22181c5198e1e8c1a1915390a245463ed8392a29f12942a28ccca29b1fe43e78776a2931cbc19d873301ee45240c882af19721c6c874914b98d22722874c07101a6096c874514981ee1b2435c82b70e362ac23adc75b0ff1451e396885510ce21923d6c8450f590ad605382b500c1451639787330ad61af436384cb0e36328466a8d0d1a1612a42ab8bcea2870d0c1c851418d2219ba3b0c761100544ee89d90f4a27f15c42a4513d8aae12a429e84cb0ad62f3a406c867101944ee38d913b05d230e289dc71b126e2ff435c86c90d7a1cbc38e82e50e1a2ac42788503056e2f942a28c0f0206043429f816f1999215e42c8856a273330484d8ca6a26f153421e85708ffb219c3fe51358e5e0cda899c3fd1a7544c669d84311a8544be0d8832ea25b1cbc19a509b835e426a895c0730e3a00a40158c79192203940c5816ea25332f430b8cc68a8f151c627512784fa1f9a892c0e121f9448e21f80b8a1ff10cc21790fea243034486f511f81ca42aa645c0ab015e422a634cc8b223e31a40ba8c6ca23f05fc0bb8c889917322c65b817b18dd4476301869ca237337c0ce8caaa1ef43dc64d819b193944660cc8cd70336067465e909b1945445e38d8d1f20c6347288ac71b07f210441ff802900fd444e0e585bd03dd444642887a6a21f048c651510d8f46442e4288768a2131c6c62e906318b5441e38e871b00ce01b4882c23f19f943ee87d80510e36049425281c50a9e151468684b10a7e34145fe90632207185c68351018e3610c421a90ff9a0e418c68250fd80a2029c6bb812aa1f7037407090fa8f8b21c43e250fba15632ea87cc0b7065d104638d807720c60fe463d84111a9943de0ce81a3196d43d638d8b08a1e7341c2de8d4aa1e321843b850ef8e3632ec66385bd20c63312819c6b50e5a40cc42450ed9a9a43246b150a98b2a1ad48548820a1d719645fe50e9808a024a873c8610f5d35be6b787a6a193111c86450e5833605dc053807f21c71de442f876ea1c3011c04b50df80e200ec04950dd8e3a2cf2850c4392141436e21884351a9543663f0875b814e1d6c3c150d78efa029a86ac0a707261df4869c8510fb5434602980551a09433e1a18392a14301c438d90a0a19b0d0c2588398a19716f41c950c989821532863c6170686)) (q (ReplayFast.packedGroup 6 0x5d4647431f863e463c8b28751236606640279157230e029c3bd88610f2e474417d8163238b003c8e251d182e6463c8b28751236606640279157230e029c3bc885f0eca1f9c66b817718ea43a4675802d00c1473e1ff8456a39b328c6358c9f19161a4e0e48692a397013c092431fa2ae46cc8c791650ea206640279187014e1dfc41d87cd02ae0c7a8e4c55916650c7e2a99165230e0664059831ea38f12bc819431f863e07c28e2d18f0aa645943a891b30332013c8ab9187014e1dfc41d87cd0efa21443ed80b30726470e2d881f5063f0af418f51c18d8e14f435e838f09a21c745978b270a1a12c465551bfa2ca463c8ded13b237744a466851b98c2e0fa28dbc199037d26c628689b0a30f09cc8c351b58efa21443ed833d009e07cc1c951b3a2ae0e3c8b2918f0332013c21a8433084e32946688d29000235d46b390a11a8606dc64282fb19ce32d40bb919ea2af0e3c3f38553016e02bc02f871b0cde45f43489157085a109c6ab91b187fa0d2c1e951578fce02dc38d866f0d2219d433985b10aa645f48c791650ea20664057804f22ae087c6938d6504e6029c8d6877d08b221441ff87db07f20e4c1a18d5ca35f09cc66b51ad8e361fd43fc88510f9e1f6c3c18393014e0cf41a1827323530ff468f50458ab241128abc55322fa463c8ab821f199d455e05b871b0ce616c42a9917d0332087c6a081b5037232cc8ab8d70a34b43ec671515781c2013c25891570249465e30b8b42a3170c6c81951538e36462a899c27305f6003c008816307c608ca88ac273233143fe8318d5aa1b712c487e50c3a2ca346c8c78751016e02bc027871b005a0724009822f067a185c8994d3581c233a642890c2994b436c6aa842d1abd1d6e69f81b7194d196e3bc80a68aa71cbc32d81b506721d6c66a80c5231e32ec0358ce90332013c6528d0d21fe029c3bc885f0fe202dc38d85530cde19d4348917f1a111d6e3ad8553194a080c1058d3322da35c2695c0c7019233643488ce099f334d42e48d2c8eb734ac05b871b0aa619bc32b8ca5231e080c0fe820b22a645e467c8d35018a1a343ad84291a611d6e8c7855322f201ac32b80b70e3619bc8a98ce90332013c3ad9114a2f332fc8b68ccea2a745e466c5115816e1c6c2a9866f0cea329467c8d350d1a45fc6984cf9816e1c6c33786730e661b1435e872f0e3a45b434885e119f215b46b29063047a15646ae8d270a1a2ca617d8b289a57154c32d81b5040634aa865d0631a7133a62a9865b036a33a413b826b1a5734ac8b6820b1a8133a62a9865b036a3404139826d19fa33fc8b6823d1a2a085c67445538cb606d42a98cd399a609e413d8d0099a7345c13b8d428aa746a432d81b5194a02bc38d871d0aa6345c6738d431aea334c69bc23f1a51334e8c78cd100d606640278d37014e1dec43087af0f2e02dc05580af0e360bec0e5822d048242540ae8161001e000c2868d5f20c60fe46aa83ff21ca321485087551acd154e8d4865b036a32948c7871b0aa6343469f8ccd19a6349417d90cb086210d4862d0c51ab5432e6698d250396463c666806b033202dc057804f0e36029c3bd877d10c221443d787db0466185c6ad906307fa354419e90ca99a702bc86045538cb606d43978339086e46a48c78199016e02bc027871b0aa644ec65d8cd30ea232f489480a70c2e418c1fe877d21de454c6624cd3a31e31c611e81fd1971154e88a855319aa07f46694553886e46a40cc804f00d6029c3be88510fb644548d2877f107620543bc885f0ede463c057871b0e3a154c8d68c710a1a347c11d916f0482465c63e4c71833215042ab855918e2347469183b11a4131c68c7873322de08f40c989b102ee07f463851ad8e66341c67e850d22de064c63981771361154e21b91a90332013c03580a70efa21443ed9115234a1dfc41d88150ef621843f1865b036a1b1435e87130e3a0e3c2f291ad18823404683850d06860fa459785430a822fe42bc860f05f20bcc25784ad0aa640ca8d6c4370332013c03580a70ef2217c3b780af0e361c742de91ad047645bc11e824103fa465c63851ad9a3e14345fc51a5816e02bc027871b0e3a0f6c1fe833d047e33f48659116a22b10dc8d48199009e01ac053877f10761f343be88510fb61de442f876f0cb606d405b80af0e36469483183f907fa0ffc19e91ad0696113c85091af1a0646c463d81772229340e0358d0318e600bc0bb807ea363013c86551af809e46ba8d6c0af016e1c6c32d81b5086e0664027806b014e1dfc41d87cd234a0ff419e90630efa21443ed91ad235f33548658cdca35b196c38d80af016e06d421b8199009e01ac053877f10761f348d283f907fe1de442f87f1233234f42ac8456a34b066438d9199234a34ea8d3c71b0e3a469c66d51ab8c2e2caa8d4c65b036a32948c7871b0e3a031406380bd019232dc66d8ce319ce33646378ce122de428466b91a799be0bec30b850d1655196e32d82071941469628691a18c2e2ff2652c65b231e1b2435e871d037206dc1718ca71936328410181fd194a327c11e8ca305f646840f68abea343196c0db8ca1040632941058cb322da463c64d81b9194e07f464f823d19460bec8d0806b04ee32740628199009e1c748d391a51679469e65a86c50d7a1c6c38e823316721ebc2f2886120c61dec6558431014d) (ReplayFast.packedGroup 6 0x1dec43087970fc644d40da800122c2057c00780e11952328c83191b91955458638d917720c61f9c8b0918f22ca1d440cc804f014e1dec43087e30ef2217c3b280392306337c8c091b8a3071c6c8318173231e45943a88199009e029c3bd88610fc61de442f876500721f9c0bb9181237231f4874821319e14606027917d800e01828bbc17302a61f9c66e817718f643a41098ceea2c305cc8b28cd722af05dc63a90e9042633aa84ac71d19f70bec5974c9999ce350c84a82fb0482058c006822c8f331e0c053475b85f606ee38d871d232d0556658850d195500e60a98553033202dc38d81bb037206dc01c87b10eb6321c0e4906322a644c417d8c8b0f320552645ccb5086232aa3ccc04f233d07260db81b902a6463c8b287510332013c66e8ca9039203843cc4c87a2ca34748a990fa8f631ec413982751a72454c6a147b1a2ca346c68e9153230d1d6e01c81bb036e06e40a9918f0aa645943a88199016e013c38d80a70ef621843cb87af0392418c8a987530eb6057400680e10466326465a475b837600e43a9877d10a21e3c3bc885f0f3e06e429e819902b60bec3ad47538ef2217c3cf9165236d07266548d1d1a7203848b04039990e105401c8155a2ee339a01cd16502a643ec052815702e61f9c8c78751016e02ac027817502ee00e421584310822325463e90e9191633c4120802d039208b43d888510ed2018201cc177014a05540ab871b0e3a28fc84a8c85084a0f841ee824104b6359c588823119f600e43d888510ea543ee88b84311a51321e0dd81b922ca105464390c3a30e478a643c1bb037206dc20a815702e6054c3f3918f22ca1d440cc80ab015e013c38d80a70ef21dec3be885f10c221443cf87970f5e1f8c3c78c910d26418c6438ce721f6337c899861707ce08c41ff807b048202646374c8782aa055c0b981b70fce463c8b28751033205d40bb8c87239612942a2854f0389321e6438c6b21d24732349c17319ba05d40bb8c9318f643a4645869319dd32468c791650ea2066402780a70efa21443c78ca32306456a20ac17302a61f9c2a980b70e3619cc8a98cdd02ee31ec87491808377054c3f3918f0aa645943a88199009e0c7c64f8c91037644540008275014e1de442f879f218610540df8ce2882b430c2a9916502a60c7c8c78c910376445400082750fce327c3a881990e3614348ab906319be1054655515782a6463c8b287510332337420a8ca8a187463c2a991650ea21f9c0a98c9f0332013c18f8c91037644540008275014e1dec43087af0e3605cc0ab9157218635428abc15702e6463c2a991650ea21f9c0a98c9f0332013c18f8c91037644540008275014e1df4428878f0fb61dec43087af0e3614348ab906319be32ac0ba8177192a31f48748c8b048246128abc50d02aa055c0cc80b70e661cbc38e8cdd1952352c8e58177082214fc227856d166544562a98153016e45f48a9821f1aa532462a987e702a6327c8b28c90a18f013c8ea4c9f816e1c6c64f917b1aa2463487f4c9f8e3619bc8a986911aa210a46a64c91863e06d46488273231e1d440cc804f014e1dfc41d87cd193d430e671906302ea05dc6ad8c971906185c64582410461327e88a8c90947f1c6c51f4c918e3634e469f90630a1a34ea18fd1170a1a34920a9d18f22ca1d440cc804f22ae46cc0a98cd1197a471413a80a682a7054c38e8b2f02a6431c18f8199009e324464f81b921f6467c6534c9fa18e46cc8ab918f22ca1d440cc804f0376000464f80a704ea46740708ca2993f324486180e123c1324686391b322ae055464881b9233a327a0a9c153218e0c7c8d99157231e45943a88199009e479c8f480a723ca0e3c35e86c709a206ec8ef8000a3d3463c8b287510332013c3bc877b10be21843b2879702be000e0018060a3cf054c863831f2366455c8c791650ea20664027815b2186029c8ce91e58372478e68d82751a8546768b2918f033202dc057804f0e3606ec000827519463494258850d2396347c3c883fd10760cf43ee83908eb743ec3ad919d2395430e3be88510f1e1de442f879f218e0c7c0cc81bf2185478686391b30aa602dc05980af0e3632c428691b51955431e18f91b322ae463c8b287510332013c09081b50eb6346c6a18275014e1dec43087e323c2431c69d51e1a31e154c8b2875123660664027831f22ae350c68d8275014e02dc05980af0e3646d20a9c15702a632440dc9157192200040da838f22ca1af436384d1193e477e13a91dd994634948edc4b11795327e64881b50fce05cc18f91b3231e45943a88199009e029c3be88510f1e430c0bb8c9f239612c48eccc8321d2084c67a4c9f98d643a41098c9ea187066402791a5193a33b62588124992305cc18f91b322ae1f9c8c791650ea206640278d1b1a86336c13a817502ee029c6488c790ef643a4645886119da09043a787af21850c7e8d99157231e45943a88199009e461c053831f2389475e38e8b2f05f6328c69284b10a8546168c791650ea208b411881c919f633d430b9184a3ab029c3bf883b0f9a0c828e9c2dd03e147168d991570aa602dc05980af0e3646fc8dad1b507f90c7e8c791650ea246cc0cc804f22ae461c053877910be1e7c18f91b7063e463c8b28751236606640279157230e029c3bd88610f2e0bec8e2815ca36f46dc66b51d199ae))) (q (q (ReplayFast.packedGroup 6 0x35c2237c5531ac611bc8b28d251a8e1c6c33985b10aa6356c01c871d233a34fc197911d232e433e212804f219d467638d86730b621094064806b009e09cc053877b0efa218442887970f5e1f6c89990e1232f35448a985c91a1a082c6b850e1809e0e4a237c5531ab6358c05880ad089235448708d3f218234942378d478336338a237c71d00720cbc2a98d5b06861094064846f00d6013c38d911d072616c433586751a8e09a469991518d1e087c6b84d47884a029c3bc877b10be21843f887af1a8d447615e8d5b084a0324035804f0fb61f74428883b0efa1e4405382711a1a4456168915b02a943862a984491aa20d0c05680b1084a0324237806b009e1c6c0d290c11a4a09cc05387790ef61df442f886110a21fc43d787db072616c433586751a8f11641ff83df0802100c1188d47190609048704c77818e02f463b4d5d809e4542697c0a70ef2217c64cc7f108b1154e28680390e36154c21f866f0d221a3446a8d2f043a357246ac71b1931154e01c87330e5e1cc438d91150cde19cc2a9807707f20ff400f834b0172447421045538e364454339866f08de154c28680390e661cbc38e8d3b1aae465c8c4856d19be156446a51978e5e1cc434e8d2f0b96080c6835189946a41a288ac46f0aa6143422484451a9644548e05161840634ba2a9c7550aa5326603b83fd003e42ea3aac43f0e3646222a9c0390e661cbc398871b0aa609cc64c807720c611141fc83fd0cde19cc1ff801f00320cf41a58755017132662a9827322c214340d3846f00d6013c38d81551aae03840648429014e1de43bd877d10be218442887f10f2e1ebc3ed87a702ba326433786730cea16c48c18d4b22a6341c16381cb03dd32666ab8429016202d405684491a96422c64c822c8aa7143438d8c910aa601dc222801f07f9458638d9161087e46263378691232942ee38d807721760fe28b0c05908de00e4399872f0e621c6c2a9827322c201dc831844507f20ff405c866f0ce60ffc00c833d06961d56210808901a61a742e585fb03ce1d548c2cd05040634b23aac75519e607f468451618a1a069c035804f0e36355c0648429014e1de43be885f10a21fc43ed91610cde19cc33a85b12306352c8a985c92309460e21480c9009e117429f8396a2c301ac2868d570192069c0278429014e1df442887db0ef621843d787970ef2217c3b28059016202b42248d4b211608b464c800302b9422e027801103960e4c0f98d06993305cc3998731048232640498099008e105a64cc7330e621c7420e8c7d00f62c5264ac173015a02c40ba8177192a422c63e45538a1a45942a9911688df055c0ad918308de32c401c871d231234fc19782bd227a338a237d161087e00e438d866f193201dc1fc83fd08de463600f80b8a2c31cc438d8c9900ee11141fc873307fa0d2c210801f22c1326664c850d2306056c0ab80390e3a055469d832f057a44f466f4c998a1a1c6c38e82fb1932006c00f80b5047e46a28c1c0390e3a460c8c48d3f065e0b441038d0ca3131c6c38e82fb213234928c2cd5d0416341a8c1c059193200e4286871b222a01dc22280b90cde0a243f3516180721cbc33780b90ce64476069911ca22b00e438e8d3b065e0b4467850bb88de02e2695c0d30fcd33c61038d0699331c6c38e82fb1932426418f4c9985f6154e219850d00d6013c38d8c99089e10fc8b28d1f19ae154c03b83f9018a00a41ff90e504da054c3374c998a1a00e439987310e361c746488077088a0fe41fe83ff067a0d2c210807919321d5464fc23f0aa51d5603580c90ea9326638d871d04da02e411f80d31a31324638d871d2132347a059c1fd19e100e638d80b7231e00e406380bd019202cc65f8c6d199242848a091be990b1c6c33791531a5a1a446a647598d8e1af41c784d123b91d4e64190a11ac51a4e64290a11acd154e6928c751a4214348508d1e82a734643488d20816700e406480c500be33840a98cdd016606d420ac3b10295054e01c80c5017a31bc0648ce12142337c8b28cd702a6339c30b86bd0e361b1c1c780b3063a06d40dc91a5193a13442868758816700e406280bd18de032467090a10aa6459466b815319ce02cc36486bd234e338c0db91d282a700e406280b70e3634ac33740398aa6463c05b871b02a600e4662906322a646fa0e4d1a11a75058617d8162807300e40a9918f0aa645943a88199016e013c38d871d193e06e40db87b1082a1a4c0e490630ea605843cb88610ef642ec053416182be058407082fb194d1d4e05b855302a606e43d8918f22ca1d440cc804f21f61d4c0534693882a327c0dc803902a602dc38d871d19221a4c64c9063217733ec8984c999aaa3374652842b02ee1042349cc91082a02dc2a98153193e06e43d881b700721f9c8c791650ea20664055804f0e36029c3bc877b10be21843b287970f5e1f8c64c869320c642ec070816305f634ec8be91b8a177329c655913323711a4e69c82fb0d25324620a80b70aa6054c64f81b90f6206dc8b290fb1921105605b8553193e454c20a81c8993f00e40a9918f0aa645943a88199016e445464f87b1036a000413a8cd7194642ec8b0815f22ef1e5c4309188a2c3154c8b28c9f222a02dc0a987b1000209d466b87e722af05cc8ab4c9fa22a154c3f38153193e00e48c791650ea20664027871b014e) (ReplayFast.packedGroup 6 0xe42a483f907b6445c21384671a41346603b871b0e3a08fc01c84430a92153c03b871b07fa0cf41fc83ff07b6013c88b91a50fae1f6c42f88510fe21df422b80a71a4234cc8c34c77838631dc68c9185086a459487d51859a3209ec0d281c300d600e402780a70efa1dfc428883b0fb61e3c3e6918522ca347c1918d1d2192111c8a18ca286470d0c19191a58072013c8634323a2ca016c13d843d1a42433c2d88322a30b34640e191651a05458601c804f1a0a43242238ca12287153407084a5024944568b08d06a18f15342528390a1771ccc39784470a9a152405c84b901b215c2681c27b00d6069402780a70efa21443ed80391a3e33f48428d1d2192111c6818ca2a10b00e402783430b7a0e6486784a51a42357621e854c9a33070c63b8cfe9a07153407082c7094a43f267fd1651a5131de0d2806b0072013c38d844b0a92153c681916522a619bc68e8cff0cea31dc3eb87db10be21443f8877d08ba029c13681529a0700e4623916519fa080c68c4cff99fe459468e4cff885a324263bc03908961534252804f22863242623c44b188b15342a487538e661b1435e872f0e3619bc33986910d1e17842a9c4b90ae111be070831f858e43f20e1c71b08de070c18f90631aa2154c3a987811a7e351c61fcd7504ea10d40358039009e1c74053877d10a21e3c1038d0d065e0af416888d5a2b632c23c0c75300d6069417d87808ea702f406487528f031c6c8318d751aa210d413a804f014e1dfc41d87cd0641197e8e190e08aa7070c18f91151a490c7e0e1831f018a338a192c5bd16710c7e23781c31aea356c218806b029e00e4027871d063e34fc8b28d2504ea081c686832f057a0b446a490b102a90c7e23781c31aea45943ad8d24838700e42a9840f0fce11bc8bd806b034e0c7c2a983250cbe350c13a804f014e1df4428878f0fb61de442f87f100721c7464f81c30f0234f419782bd05a220f68ad8cac8f0300e464f871b20c61ccc397871d168646a4285c077009e1c6c28386590f01141e03b804f0e3631120e1c03900d6069c13a804f014e1de442f879f0a0e142c0ab82fd05ea070c0df83468387013c053877910be1e7c38d906311aa013c053877910be1fc43be88510fb601dc38d81c30b7616e432e878188ba116429f83ff07220cf41fd465d8d721af4389872f0e36196433b90330da61b5c61c90851771070e02780a70ef2217c3cf877d10a21f6c3c08817107a1c4c32e83970a7e070c61f465f834e01ac17d805b00ee00e432f80bb018a032405c843919c111ae23580b8988b43841cb833d0a7e473c1fd465fa2f609cc86343258aa600e4192840f818a031c0648c77068f327c6704325863e11bc1928d4304ea1af438d855320c61b142f2807722f6069c035804f014e1de43be885f10a21dbc3d38c47230a0d1c85d90a1081e10e41fc83fd07fe0cf46ae85bd1a0633521a3d17b00d6069c6a18275009e029c3c08817107a1df442887db0ef2217c3f885070a161c4c38e8cff0b7a460c59e865f040618bc17e82f5188a0d1a67fc21919fd311e237917b00d6069c18f83251a8609d402780a70efa21443d3877910be1fc435e871b0aa6418c36285e500721ccc397871d193e46946238b3d168619648d391a999ba15b48e451a78b7a45fc66a4c4780d6069c13a804f014e1de442f879f0a0e142c0ab82fd05ea311c8cc51a5a1763532623c77910be1e7c62388d591aa467e2ac8cdca33306fc66a4c478f02205c41e877d10a21e9c3ed82750072013c389871d039616f432e81ef188e463615e832e993f01dc38d8c9ea17709d401c804f0e3a342469e81cb0b7a0cbc15e81ee91ab070c66e432588de1af438d855320c61b142f2831f034e01ac01c871d05f609cc1928b3d168619645a388d5231a032485d518da2f6431a46ac43911a91a4e1a580d308410c9619280bd01921a4a192cd1704e645ec02780a70efe20ec3e68324993f10e406c918d07f90c7e38d855320c600e435e871d0d8e327c8cc9165063e346c19782bd05a2328c2688cd701c212c489e8157164d466669b8553222b01dc86050bb9a1216f46a64d438002350a69bc20719f931de63b90a11a61327e2a9846f193e34dc8b2831f0a0e142c8b2917b00d6069c0279187014e1dfc41d87cd21760c868b29187064142ee8b2917b00d6069c0279187014e1e0440b883d0efe20ec3e6877d10a21f6c6948c430e260be4179865d0b62016c191c1f5057a0c8a32ec65f2176197264fc0770e361c7405e80c9193d34de237871b0aa601dc38e8d37047e44528cbc0290101447632c89c4a22b11bc8bd806b034e0c74669804f014e1e0440b883d0efa21443ed86bd0e36154c83186c50bca141c28587130e3a0c7c6218cfd0b7a30b459e865d05f20bcc85dc62f068f013c8708397068e471a69bc0770e361c7469b4325857e0c922a9c46f0a1a357c8b28d1f04ea45ec0d3806b009e154c053868d818a337a2a9c46f0a1a459468f81a70072013c38e877d10a21e3c2a9868d1a75154e3bf883b0f9a154a346c32f057a081c88a8d068aa7357c13a81a7233111be01c871b0aa611bc03b9063088a0fe41fe8d5107fe0cf43468d631a6701dc222871b07fa007c85d866e8d1b109c064871b0cde19cc33a85b108b2411c870446f88de10fc2a9871b0cde1a443468d33043a)) (q (ReplayFast.packedGroup 6 0x217c053879f07c1143e1c7871b0e3a43cc2de8077220914261cb904708b90fce21a838f0e361de43be885f10a21fc43ed845707220e5c1ff833d07e643ca208c00d071e056c3348d43086a070c01c85490a9e1534252806b009e0d0c1c887d70fb6217c428879f0fe21df422b83df209205640ab80a707c309e48cc415b80721c7400681c3088e056c69c832f057a112c6a1842300d6013c66e819b082245941688d1d07c232a2208c1c3088e056c17ec2071a09056e01c871d001a070c21e815b1a7a0cbc15e844b1a86108c035804f19c2066c17e916505a2348465683e184ea42c217ec15b038610f40ddc2071a11056e00681c30896350c1f082750886108c035814f0072013c38e841102b634ec19782d1057a43dc8588caa82b7056c00681c30896350c0dd83e082b710440e18443001a00e438e815702b60bf469d832f057a0b4466f913d19550bf6211806b001a070c2258d4307c209d40278159014e1df442887db0ef2217c3f882f505fa143c2848343219e0e442dc85bb094a15142a7865d08b910460e183e10886104467881c3089600340dd8d42882300340e1844b1a860f8413a8443084601ac01c804f0e3a05640ab80a70ef21df442f88510f3e1f6c3d39199039616f486781ef231a34ea1f0c7e70386110c21180ad0162003401c804f0e3a0f848b28d1f1a360d0c19782bd05a2335c88c8ca301c244f4091817302ee47443c5879118ea010c42f883b012a1fc43ee83ff1a310f8600681c30896350c2218447087a108c035804f0d8a1af42f283e1188210443b8916f19fa09e4842911921b11046399873100f2100c20e8410988343cc86e44118e3a2c521f0c00d0386112c6a18423015a02d4058806b0072013c0ac815708220f843b8916f19fa09e485e8cd68ee3459463a44118386110c64843e180520d0c201807f0ee61dc442888610fb61fcc68c400d838600e436486bd0e361c7418e800d0176031406380bd0192336446c82fb18de01c41f08b391622104466f8cdd19aa0174864865f05c6327467382c70c2e2af259cc43d088e35321f0c00d018a02f40648c6f00e2031c66c88d905f602ec01c83e116220c948508ce09623016c05c43e18386110c1f04325871e1b1435e871b0e3a19a42f28cdf19ce335430b832491b3335c8b78c6e8eb731fc8b78d208cd31b1435e871b23350f8600680c9017a031c0e1843d1a66355c6988c7f22de1d6c690400d838600e400684430a9207348ca42318e5e1cc438d844f085628fc88a866e839b01dc38d83fd0696007c1fc8731193e02e4069904c801b06940e18039009e0034211854d0a9212942a781cd0462352c8648cab01c204943c5885f0f3e0f760e28cde8463070c63b800d039a00e421185490a9e0bec0d2871b0e3a10c421283dd07c22c4411886690eab116c3c5885f19ce1e7c0e24669990a09f433442318e361c7446d88d90072108c18e86c90d7a465432f8ca50462345c86482c705c62af2334c72f0e621c6c337867308da35342e4869c8cbf1b1435e871b0cde19cc85d9184839b0e3c2168427194a1d546ab400d98ee09cc0d281c300d600e402780a70efa21443c7800d039a1d6c6a590c9088e450c65541cd801a31dc139806b034a013c053877d10a21e3c3bc885f0fe2070c01c80110a9a129422d846f22c207341168d4b219232aa237c0390a92153c38d91530ce608cc69685cb043a354a22dc03900221534252804f04620d160708124846709f438d8c850cde19d422e41cd838600e400885490a9e15342528c7704e601ac0d2804f014e1df4428878f0ef621843d7877910be1fc417d853d0e3645840e5823307be08b411881cd068a19a433a845b08e243b465643458406082c67c42319aaa432465a422d834a01ac23741cd8022013c053877910be1fc418e80390d921af438e81cd039e355402e90c921760b8c65a82c71175073e38d866f0d221a3c1058d64839b00e400885490a9e115a008c44708963552006cc7704e601ac0d2804f014e1df442887db0ef6218417d81c30a7a00e438990c70eb63124006854d094a0e443d7879700d6003c008834502ba08cc11685210636184481b400d98ee09cc03581a5009e029c3bd88610f5e431c3ad800d00b61df442887db05f6422c116824100b601ac0d2804f014e1dfc41d87cd0efa21443ed877b10c21e5c32f806b001e057464a8cde801b431c63b827300d6069402780a70ef621843f187af0f2e33c432b86bd071e1b142f282fb04e6069403587130e361c7428785092266185c1f38233167208c4320800d0396073c0e685bb02ba31048c550c783861cbc398871b234e43ec8638d5f089619bc3aa91158ce6172c34e50fba34e43ec88a51a798ee09cc03581a5009e029c3bc885f0fe2070c01c871b234e431c6af844b0cde1d542a486751aae153c22e50c780b631dc139806b034a013c053877d10a21f6c3bd88610f5e1e5c0e19133218e46a60f990cea34f0e3c0e186c50d7a1c6c87d8d5f0896466e3378673230b1a3c2f050fb98ee09cc03581a5009e029c3be88510fb61dec43087af0f2e1de442f87f105f6070c89990c70072013c68c839107be1294119854d0396112c68b50c78072013c8638d33887a112c6b34d19809e0e448cd845698ef06940e1806b0e361c7463b80771a3208fc03b871b0886) (q (ReplayFast.packedGroup 6 0x56c0018423084e10ac21285bb147d000e0018d0102b600340358039009e154c2a685bb094a334c6a188d90ea71b1435e838f0acd154e006806b088e112c2218d391a8634ec2de8343219e32443ec80b390c21f8a001c15b0072000c213842b084a311c51f400382b6113c01c87330e5e000c2a68549188e334c2a980b282c701d405c40b3807215342528c4700d6069402780a70efa21443ed80b30ef621843f187af0f2e1de442f87f10a92153c38d8d051aaa115c1ff81631a9616e603b83f882c700340358753080646e463d916f1a3902ce02781c2800706940ad800d00d6013c223844b0886334c05387790ef61df442f886110a21fc43f187db000634146838d17068616e468c400380d6069402780a70ef621843f187af0f2e112c2238443001a000c6a587cb0ea60f92001c06b034a013c053877b10c21e5c3bc885f0eca003405982fb0006058a059c06b034a013c053877d10a21f6c67f8d030b7a08f486780b282b7056c6208b29040e3402620c71b085210948624b29834a2ca4006806b009e31e466980a70efe20ec40a82071881328636286bd0e361c746aa85e517f22cbc5fe89170cb20bec60082871a3931e600680390e361c74334866f00ba0a1c1038cfb19f90a1e38d871d00ea08ec14380b89653056c006806b009e1c6c0588423165234fc69c81a720c6112469d8cd31a86029c3bc877b10be21843b787e31922001c63c91a11a3531e638d871d22de08ec63c824108060202648d1b907ca346c201916f18f12ca6211815b001a01ac02781a51652334c053877f1076205410381a50846310668685410ab233521f4c00d0e3a341459782fb07d12ca60d28423016201ac38d871d088a11246a58d0504ee029c3bc877b10be21843b787970f5e1f8c3e583e5000e44cc68e916f047631ec12080808f9709dc05680b100d60ffc20084031a8a31ec8b780471a3a1f2c04b4753834a01ac89983e99a3a07f411e8cee82b7003436286bd071e056c33485e507d234042088d4287d30e3c0ad866919a6109c035804f034a0fa405345b9a372100c67e916f18e50fa6213838f0cd21df442887db0ef621843f1877910be1fc43b2800d0e3616e41f4807707f20ff41ff833d08b243ac87043e9884e0e3c006806b2302438487985bd07d2343466a865922fd16e6227872f0e6615b4006871d1aea339c67f85591651070e1c78391072e0cf41a185b921e6357a0adc38f001a1b1435e815b1a7e34040d381c31a86159e2f284118b7a2fe20e1c427001a01ac027871b088a34ec1a181c3219e16c42db866b0d1e35020e1c7d90fb6218442887e30efa0f94053840304e231e48b78d1a82b7109c035804f034a056c66980a70ef621843cb8411094a159c05a800d0072070a2b3c06b034a013c053877f10762054058800d2182475a208c77d10a21f6c3bc885f0eca109c027917d0721056e22281a5084e113c006806b009e1ccc39787310ada056c053827304ee32446868cfd19aa45bc2ac841d18e6100c5b1415b888a02d4213800d0072013c36486bd0e361dec3be886110a21e5c3ed81510722438425285b10cd61a3c0ad8325864a16dc68684b119410c966b884b11965070e36486bd02b7056c16d813882b70694058806b0e361c7406e80e3047e058c0af82fb23a105460d2800d00d6003c1a1816305f63242006c039038600340a880bb018a02f40648cdb18de01c4670843d082105463f38753064a05440e1803902b615242a6805f0e3a310419782d119f2159c0a54cf98e661cbc2a98d4c988309f40ad81510ea60c946428039038615240e6800d22623102624c0e123951d4e3a981c30072056c2a686c90d7a1c74841832e8ea71d4c32b8151001a1c6c69c8c4920c644c23a9c1c30072056c2a4854d001a350c3a987e6897315c425c8d1d195209d48924c418f62310264ac0390d7a1c7436391531a720cbc1688c7789ce1332624ccd3188131162a4854d0e661b2435e872f0e3a0cbc2b884bb05bd31060a881c30072056c2a684a5001a01ac02788d99a72432465380e103461e2e0538d77024916ee01c8c4487c3119c1fc4279867a0d0c2dc8d5682a31f9c1c781c30072056c2a4854d001a01ac02786bd0e3a1b1c0a881cd064a09e46a18ca50a1209d43b880a70b7634ec1f08d568ee3053c38e819b21ee336c32ec2d1065d16ee1a184a5009e1df442891708a1345942a4854d0d7a1c743638d211a360f862b3832f05a2133213cc7330e5e1c6c337869104f10c960ad81c3007215342a4844f0e661cbc13cc4e70ae10566213871b0cde19cc33a85b10a1105461c7815b001a070c0358039009e19a46a1843507c209e41f987db10a21df4053819b02a20d1c66f4151801a0e3c0ad86691a8610d4035803907c209e402781c307e61f6c428877d014e05440ac819b0fae217c3b7814f0e661c6c38e83db064a236403c802900fe0f7c0c9897a87e710d41c780390a9a129402783f3067a0d0c2dc90f3072d16e638d850f80ee0ff213cc27504f2334c67e8d0900ea0364208ca3501710fce21a91a487c300341c7815b0cd2350c21a81c3007215242a7854d094a01ac027841107e60f842de850f04ea029c0cd8cd487c3013c0ad81c30072153425285490a9e00341c786691a8610441f984350d7a1b142f2806b072e43743eb815902ae) (ReplayFast.packedGroup 6 0x1dc8da41cf8efe20ec40a9165001a1f2a0a8c00d02a2073c66d41f3880623920e7c53d0ea905460dd871b0ce616c4337868f0cea459429e838f089e0034035804f00be1ccc397871b0e3a15b40f981cf19ae029c17d81510ee3234c8d841f38ab245fc48591ac8377000c8b2806b0072013c38e81bb063a0cbc3b882bd05a207cc46c80010386245c13a80a70efa21443c7822d088e23568ad8ca8845b013c46a41c380d6013c1168275014e1de43be885f10a21e7c3c7915b038508b6027822d194634d43d148d9809e112c2248d51195233742ac915b07bb32240e241f38376000c01c871d065e0b4415e831d0ee24594006806b009e236400081f315de110c5948275014e1de43bd877d10be2184428879f0fc61f6c3c78b39094a15142a783dd188b0d0c8dc4b398722003c1a1812b19552ca600180390e3a0cbc16882bd22ca335c65180e122ae44f2577cc3f1a4907ce1c7800d00d6013c35e86c70a7a07cc2688275014e1de442f879f179612c40e1c1c3193923660dd800300721c7419782d1057a112c46c8ce31962038489e817302ee476246cc1bb000600e438e832f05a2112c18e877122ca0034035804f0e3607cc46c80a7136208ac5fe49b18e3a2cba46cc4450376000c01c871d065e0b4418e8771009e1df4428878f11b232ac0708cec91b31df442887db0006016c8d442fd850a025a0f9c6c70d7a0e3c268844f0e5e1ccc2b68cd7194615642588bc0837707cc0dd81a505fa111c69c41bb83e645940dd800d0e3623640e4cd1b1a72350c83181c891b345940dd90c300d6013c053877f107620540f9800d0e3a236467d89179a4a111c68e48d9a2ca1f2e38e8b2f0a820bec2ac8cd683e7000c01c81f30f5f06943b841f3a2ca06ec86181f28ed34594692844306471dfc41d87cd0efa21443ed916519fe0c8c68f41f38006016c03581f3009e029c3be88510fb61de442f876522fa43820ddd165001a1c74225844905fa06ec69c8cfb1a390bf60d281a71a7d06ee225916500d6013c17e80a7037601ac02782fd014e112c8b2800d039e1d5622787330e5e15642b68bf085fb459438d844502a216c4335868f05fa0fcc10f8d4087e7003484a42fd8e3611140a885b10cd61a3c10f8d26839f46bc66d41bb9a7e09cc69241518efa21443ed877b10c21e5c86790e102a234ea001c0390d921af438e8003065e0b7c0dd842305fa0fcc33490c9039d0fce000917b086a10c48768c9f194a43246ad42fd8846113c2138c45188106ee0018039146a003438d81bb05fa081c68480d9193e0fa405c8d07000201d4487861719f90bf60dd800300720034399872f089e31142b6820705fa33520ddc3f30376066c2dd843d19c106ee1f981bb040e342421d8d0483770fcc00181bb000200e41038d09193e341c1a1875504ea2bba1f9c769089e000c35e86c90e3a00e419782df001a1ccc39782071a0a335486483f28ed31da40cd820719a91da60dd8003000200341038cd50ea6110c68383430eaa09d467e916f18e605dc8af47558006335401c81bb000202b40588a35001a01ac02780a7217a1dec0bb886118e61f8c8b791b919f91d4e66a844f0e661cbc1f9c56d05fb34342ac8bf0837710fc0dd844b0b7611241f982fc8b77069c6a343f3887e000c3978733089615b435e86c90e3a00e419782df001a013c1038d0d19aa15640e281350f462f0442884a70ed2342c030813d00563232116ccd7038715640e24003801a1c6c00181c31a7a08b421183e922620fcc865422d8006070c69e800d00d600e4027822d1a7e336c21e819b07d2153466983f3094a029c69c877d21922144653878f189108b600181c31a7a036400680390e36069c11683e91a860fcc69c805d20c6159e69d80b90aa71c6c03a9107121d0fce6a187531a010fa638d9140845b000c0e18d3d1a0201ac0278439087610fc69d8d3919a6350c1a185bd21a9070e001800d00721b2435e871b034a070c211822d0a92311c2a783e907c2418c86482e319161d5488082c715e50f8621180390a921c6c65283e11a990fa621180390a921c6c1c78435194a359c1f0c07707c108b6211871b039e45ec6ba8435086243fc65041cf88461c6c334866f20c61a446b1842f1aad070e0d2800300d600e402781cf07d2311c66980a70efa21443ed878f03860fcc8b081cf00060fa40d2806b009e00e46238cd3014e1df442887db0f1e070c1f9877910be1e7c2a4854f0a9a129411685532192071464e455399ba07040fe817302ee33bc8748c7a838700e42a684a5009e070c22d43e9801a1b1435e843d088e112c6998b390ace34220e7c003001a00e41f481cf1a12036448b8411923202e20e7c00307d2073c006871d082233ec1c7805d007216ec2a99165222d16ee6b18d2501b2058a2a9c05d001a00e448c80b9029e1ccc06c80d30eb633840c981771361104600680390d8a1af42f284111941073e38d866f0d22073c68443e98006003438e855319a616ec1f4843b1a122cbc17d8d21047a07f467945bb834a01ac02780a70efe20ec40a800d0d8a1af41c785e50b7634346848d170a862fe425385b31a160f1c68a45bb801a1046208800d0e3a33ec67f4553834a000c035804f088a10fc2248d571a1235341a18277014e1df442887db0726056e38d85b10b6e19ac3478d648007))))) (q (q (q (ReplayFast.packedGroup 6 0x21443f887db230611646668d5b07fe01cc1fc415b818a0324670402b8006112c0508449088a108c05a80b1046609cc03682f90072013c38e80a70efa21443c7802b07c60d1c66481c9213605c40ad8cac87c7000c01c804f0e3a331484d81711952037409182bd03e10d1e0018039009e1c740d68cc71ab6426c0b88cab02b70374676402b846601b4139800308960284211804f014e1dec430874f0892111405882f900560d1c684815b1aad00ae0368003227600e4027871d198a34146a5817103960f8c06e80e5002600ac64943478006112c0508445084602c401c871d035a331c6ad8d0705e7426c0b88cab01ba0b1c86d423385f2000c01c87330e3a0bcc11991651a4232f40a98073216a05c4072834716220f860698196868f000c65e909b19461c74039803902e20394647802b2276013c222844b0892070c6928279068b0f8c191c4b100c20e443cd876485f310fc1f4428780061c6c38e8cc11a3601cc11f423380721c6c11986690cde01741438d3684670bcc00180b1088a112c224823304f2070c050827702b50bce05e80c90eb5056e03784230006013c053877d10a21f6c0d68cc90392056c84d90cd195909e638d871d047e3472119c71b0e3a44120e1c71b0e3a08fc68f41ad800644ec1ef809c814306a40d68cb12136333204ec06f009e1c6c00680a70b621de4335885f0cea3262006c04f00de436486740038fce070c00180c9017a0314050809d017600340358039009e1c741a3832f19c2337c63782bd00e245bc51a80b919ae10ec21f8cdd000231143f288510f1e081c66a82d122b632720e1c0030386031466d422d8b7a2fda0e1c3f3000603148b28cd682a3440c68b40038fce003401c827d0006016c8b281510846054c0e68c87190a45ec1198d43086208b40e14233a2f6003401c871d04660bec1f088d3217507360a98423071e10b421981c3193e0fa465241c39ac6355c0e6854882a7108c213842b084a310451f854922a607346a54151800600e43d781510006459402d827d001a01ac0a78039009e1ccc38d871d02a6070c19782bd05a20bcc642800105f209d4053877d10a21e3c13c80d9193e02e4038890f0326185c43f8cdf02ee31f217cc0391a42335c65180d901c202e489e807102ee31d2179c06b009e06ec0b08275014e1df4428878f04f210ec46a4279809e20f20e1c15302a2000c8b2805b04fa003401c81c3190a0bcc84a827885e734f46a180d9193e159a13ccd21045b036420841c38376425469e843b1a7105860b08d67087635520ddcd21087634720b0c43f089235320a9c15100064594006806b00721c741c78153063a0cbc15e82d102c206ec00081c301c208b4577854d0a12129413a90fc83771c6c33783e90d1e087c6b2416182a6000c01c871d065e0b4415e815122ca0034035804f02c200040e1822d15de10f42218d211aae09d40dd422d871e1af4363853d039f13448ed41c382a6000c01c871d065e0b440a89165001a01ac0278cad1946327c13a8cab0377029c62280b30ef505861c7806b0d7a1c6c363844b087e07242688d21195a26c407084b1178a08ac87e415382a24594006806b0072013c0dd81532186029c3bd88610fc6073c0b0806b009e45940a881bb02a6430c0e1415384fa013c38d866f0ce60fa40a985b11a7a09e413990d4837705448b2806b009e06ec0e490c3014e08b469e843d1a7d08b63bd88610fc605440e4800322ca003403587690ee210f42218d33188a355a0e4c44b087e358a0ddc15122ca00340358039009e06ec86180a70ef621843f181c9039f346c69e8d43193e311469d41c980d6013c0e1c0a7001a1c7467d877f107620543bd88610fc605448b2800d00d600e4389871b0e3a33fc6908c430a86327c5978bfd0a8212bc2568d1f05f20bcc309860f06860f94292903283771c7421f8d3d19f634820a8c00300721ebc0dd844f0006459403580390e661cbc38e8151063a0cbc15e82d10392070c0e78001045a15342a484a5097108b6035804f1a4a08b413a909e839f00e48a98d510a9a32542a441c982a2000c01c871d065e0b440dd86bd0d8e0e3c59481c3039230fc2a68c770a91072638d866f02b245420e1c1511652000c01c871d065e0b4415e831d03764594006871b0386350c4d8866f23120a144878229112905460dd800300b600340358039009e1c6c0a887b1014e1de43be885f10a21fc43c781c9039e0c8c6a18d3f1a72418c85d85531a750c8e8b2805b001a00e438d871d046615342a4845b039a0c8c17d8b2b11a6185c85d8d4a864712940278d1d09820d1465142338e361c746a88d251aea418c17d91ab1ab5073e8a9846f1aa10726035804f0376000c0a887b1014e1de442f87f122ca003438d8233039e0722119c1bb0006454c8cf823282a306ec8b2800d00d600e402781510eaa430c053877b10c21f8c0b08d1b1a8634fc6228549039a34ea0b0c77d10a21f6c3bd88610fc61e5c0019165001a01ac01c804f0ee215342a484a5039a0e44191800f02c11dc6006806b1aea34943c08c451ab51d561c791650e3619bc34781590eaa34fa0acc039009e15342a484a50a9e05623aac44f001a017c38d871d1a4a467417d87711ab505460dd800322ca016c006806b009e1c6c0a890c3014e1dec43087e3039e346c6a18c451a76) (ReplayFast.packedGroup 6 0x940b8402b803a004401c81610055003600e8cd30022000c01c804f0e361c74006854d094a02841ed807707f20ff41ff8025067a0d2c8478cc319a232ec877802f086a0e643eb87d90fbe217c43088170fa61d3c3d4836b06d208fc001913b0c6215dc61e804f0e261d4465e81cb2226004c10581fd05920b1423f90a88143004401c800d0a9a15241c7801d0d7a1b1c015909b18ed003635e801d0d8a0e3c2f28cd30022000c01c804f0e36028400683db00ee0ff4012833d211e33448778435072624c43ed88510efa029c05e815b214231b2006c01d002200e400681610d7a1b141c785e5000600e46648cd1197600b406c85bd00ea24bc05c400d803a000c0508cd3002200e40b080c9071e32940018cd11976331c2de800c82c31ccc38e8232805b000c8de4011802200b405a801d22ca027484d86c90d7a474a0a8cca3227a335a04ec003227600e46648cd1193e44a2016c0030022054405080b1003a44ec01c871b0e3a334c0168161035a426c0b880dd047e06ec30b809d20c6327c6a6409d813a056c21d8d4a835b332421d8cc482a302c4001913b0e361c7421e8d330886355c30b823f1a4100b635e801d0d8a0e3c2f28011000600e4363802d193e359c6648d091ac616f484d8cad09a212c45ef402d8006028400e8cd3016244ec01c86c90d7a1c6c38e802b213605c417180dd047e0274062802d19ce185c66f402d8d7a1b141c785e5039206b2015c0032276334465d8c712251004621180b5016200740018039009e1c6c38e80c900560044050815122ca461c016909b02e203740fb81c307b6418c88b8ca900da029c0e7c1f10efa0af467441c3889e06a61d1844c82a3000c0158011014200746698150802302d40588003227600e400890bb088609e430b8d4a82a3032421180b10072013c38d871d005a426c0b880dd047e02741ed9063222e3414654806d058e1ee204ec423000644ec027809d00da029c3be88510f1e054430b8d07039e32aa0a8c04f196a073c68b409d884602c402781c319fa328c03782c7014e35dc887402d8192108c05880032276013c38d871d198a33448319129198e08f48b7823b00de32e46368241014e00b420190e3010100ae36486bd003a027484d802b016a474a015c71d0e3602c401c8171047e037484d800322761b2435e82e30056110c0a881a9196a32ac0acc617194505468c380c90846000c89d804f02b2072403680a70efa21443c78151009e16f465a81cf858e048a0acc38f0d7a1b142f280c9084600346838159195500ae84d86c90d7a0b8c1c786c50bca1c7438d80b1007205c411f918701ba0094064844f0846000c89d804f014211341fd83ff039e00ac3ac806d014e1de442f87f108b2115c2ac8bf90cb2339a0e7c38f0d7a1b142f28d751a1a32c42de81588057461c06480032276013c01581c900da029c3bc877d10be21443f887db08ae142c29f8cb5063e345a0e4cd290b7a33f2015c38f0d7a1b142f291870192013c0d6806d005506b667e8ca302b30b1c582409d8192108c001913b009e1c4c61e8cd104f645943a88cbd2252185430884430142333405387790efa1dfc42f885110761fc43ed87cd102a142c19085410a860bc417b8551095e12b4819402b814e1de43be885f10a21fc43ed8506803b000c01c87330e3a0be40ad802b198201cc85a8171003a03940d6800322723304895804f0846111422584491a7634fc69c8343064500ae17c800300721ccc38e809d068e027401582f9000607240e7871b02b219ba0e7c71b013a19bc01c866900ba41a20e4c7330e6201cc038807718da10740f98cc682b3016c01c9068813b00ac17c80030d7a1b1c225844902b2027466481c92136073c65641598006112c0508449084602d405882f902b600e4027871d04f233140368273213605c40538ca901ba1df4428878f02460f8c1638d04813b000c2258449088a00ac35e86c7013a331c6ad909b039e32aa04ec15922ca000c22580a1084602d405882f902b600e4027871d013a426c0b880dd03ee16c4867800d0fba09cc41d8d2519461e4467641f78d921af416e81f6813b4594001844b0142108c05680b105f2056c38d8cbd04e6027400683ff0802100c2d88cc318da19ac02382fc82b3000c22580a1088a108c05882f902b600e438e81591a0e070c6638d5b04ee01b417941598006112c050842301621c6c38e8159213608fc192827304ee33f2192c34300de0be40ad804f0e36003405385b10efa19ac428868f0fb60c941c841598006112c050842305f2056c38d8cbb04ee00342d885b70cd61a3c667402b85f2056c00180390e661c740158cc100e642d40b8801d01ca06b40019139198244ac89d804f0846111422584491a7634fc1a28d3880570be40ad800300721ccc38e802b02b20d1e664823380e642d40b8801d01ca06b61f080b882b30be40ad802b000600e4399871d02b206b48a98cc500e642d40b88b1101ca0f820d6c71b05f2056c015800322761ccc398866920c606b40398071198e10741ef88ee835b1c6c17c815b005619a4831805d02b219bc119827300da000c01c804f0cbe028462080a70ef2217c3f88cf10cea0be40ad800322760f7c22c41598e360be40ad802b0cde19d433985b1046609cc0368003009e109c0ac80a1014e06b43bc877d10be)) (q (ReplayFast.packedGroup 6 0x6d438d81550a1a34341168160802344d438e800d065e06e40da8199015e00e4053802b02b207dc008402ba26a003438e832f015e06640da8039014e06e439986bd0d8e089c0c88141099607dc000802b0376185c67e8d23058612a456f41f7807644d438e832f016e02bc50e87330e621c6c17c86690cde0ebc14281f6844f1c7419780af033206d401c80b7143a1c6c87490df050a19bc000861719fa07ec67541598a1a34340dd916d041235c2053d1350e3a0034197827d014e32ec008820922f1029e0068733226a064c053871d065e02bc0cc81b5007202dc38d81590c2e1d343378285044d05660ac8cd6845b338c0bb8c82844f26c41148a20814f44d438e832f037206d4399873107be05542868ce31a1a06ec64182c305f205dc20e896a8073000c6268c550586089a006d165001900b62868d0d03f633d2006c00d0d7a1b2416f8039005a029a0f9c71b17fa412438d81571391029e39981930e3604ec8a54039a26a1af436482df146a44d40da80d700e202e401d87330d8a1b1c09d8191025a009c04a839b06da0d6a016d1350d7a1b2416f81b5146a1ccc3628731032600e4864802d0bca0004008861719fa335c63a8d1d02ee16f444189ab018e0f7c20e898880731ccc0c9800d0d7a1b2416f872f0e6200e465b8ccd002231b417c841d199215b42ac840303e6261a01cc7330326003435e86c905be00e4053822d19c5029e3998193014e08b6286887f03e704ec63440a781621c6c69281bb047e320a01cd1350b76003406b86bd0d920b7c0da8a3500de02e4211803919aa338c66b8c6f00a609c428686170e9a0be422481cd19c23374053840306861e0c1f287cf0fd100e689a85bb001a1af436482df036a28d401c81f28387070c60041f3a26a1af436482df036a28d400680d701721ccc0c9806f0e3a056430b874d05f211240e690d1027631a44bb822b21790566399873119fa31d40bb82091a4e0f2c690841d0806261201cc0d70b7601bc2868d0d1a4a320c029827102ee02fc85e400d80063154006823d03f6314a006c00318aa014c627913518a2066c35e86c905be06d451a82bd00de315c1388273047601c406981f3017200042118039018e42ec0068c5b014e35bc8894039a26a00040018c550d8a1af438d85470072056462d85e5045900e60018c6318a21ccc397871b18be15b401c423b8006314462787330e621c6c0c98c4b047605dc2a38885018e317c20e8403131509ce0018c57189e31440cd87330e36089c30b80710162319c0c98c4b047f19bc0bb8285217e21d211dc00318a2173c399871b0326312c0bb89ac82bf000c6278c510a8e314c62580e1006605dc05f807d02be1dbc119c85f0f29089e0018c5518ae09c430b81f318cd05c6399873102e210720ddc1bb1a4907de20b809683e701bc02980030e361c7417c8c5f001a1094053877d10a21e9c0f981ef039608fc62b41f380061c6c2d8866b0ce61a3c2248c650b6e316a0f8c12d01e9073e1d284cc839b073467080c318dd073606680bf18fd072622385e4838719645fc41bb8c2e35d20b8c3bf083d0586161897082b714042b8415182a243d432c8b0c82b3036421d80b882a31c6c5758b0107be2b1a063c0d9087a02e2030d16b010100e62ac8bec802346ec2e7400d800631440668c5e80071c7401c800d0022031c19782bd05a2000c3f390f700c2110c0b040038e5e0cec0a8800d018e00e438e832f05a20af48b2816100060184225800082a3003406380390e3a0cbc16890f70021028641d878880070044001913b2232185c88d40618e3a01cc01c817101ba42d40b9909b0022018489e81ab19c5018664e81a1196100b6225866880231f9c0068011005a031c01c871d065e0b4415e916500ee018485a8171014205840b980dd088a054413a800080c300e4008800d005a031c64f871d065e0b4415e916500b61c6c8318077000644ec0278cc50ea232f464d81cd00c2029c13a822b19a2070c834866e80c3013c3bc877d10be21443b2878f215e0182016c039081d00460068003227600e438e80c722ca0cbc15e82d1005a056c346815900e642d40b8801102e6037417c81510c2e0002016c00d018e00e438e832f05a245940dd871d005a00e4006913f065d00b638e800d0072000c89d871b005a32f4134822b044e32fc17c81c30cde4624142888e8387332465b8c9b0e661af4397871d0d8e112c2248ccd09a215b48c88cc48377031c39781bb0676028638e8073007205c406e90b502e6003419782d1057a459402d804f02c20544056842300da42f405380a1193906ee00680c700721c7419782d122ca000c663802d0ea2326c0dd8219197d06ee01c800d0e3a0cbc15e8003009e0be465b8cc9084a029c3bc877d10be21443cf878f038a04a42a78559229d06b684d82df22e505660628003196d031e006800300721b2435e871d065e0b7c84d82071975028602781ce813b19f422c402b82b232d200ec4710ae10036006912c802303140638cd8801b000c89d8039009e1c6c38e801d001a330489c8d4300e605c48958025002201b413a86171a760ff421184390886056c69f81ab05690046143800d803a00e439987310e360044006916502c20274016844f00ee0fe41fe869316210036008800300721c6c38e800d005601dc83183fd198a) (ReplayFast.packedGroup 6 0xbf2428c7430e79213e321873c909b15c42b5833b0e960cda424c73f0e7921161f9875f0d1120f62a1883e90771b34178483989460fe241bc6f320e120ce28d855e90631d242b8482d85360c3a413c7fd1046164c3578492904b181c17e481f85360ae240ec29b050d205e37d84d0902b0a643f648138df60b72404c4830591200e1bf82e2803b1d1400e47f987e612742d747f189060c323f7c4f3058d1fb637d813505b91fae3a487e98dc21cf23f1c58105691f7e3a483368fb7127c1fc47d789de132a3eac8190ab91f461bf90668f9f1ffc24a47cd8e8e1cf208cc11905891f2e2c180268f9311bc1fa47c38d6e1cf228bc51d0a2d1f06087830c8f6f0a1419d47b5846a0c823d9c3f505221f1418147b1a28e1c123d7c29b04e51ea642b88368f4f1d2439e451788fa145a3d2c307225d1e7600b81e2810f14e404380b90f3701c40c94797808e02523cad0f10fb11e460bf807c8f1f1b8436e81e88f13161415a47878182101401a808080c30304202803500c11e0e29981968f0338042038f1c8eff00ec04a477d835e03ac0b4477b8caa107a2b7c5010ad315bc39c8568897704e425d814c8ef3030c01a8407010119a63228668800b43c4873800486ab0d5421484331fd50d5680184271fd90d4e1aa83530da11dd614c90608ee30a2c3b4c747066d1d9602c81b501711d76014840723261d6e8ae807e8eb3191c18447578b020bf2347c68f05151d561e681468ea706fc3d1910b23251d4605e80292325069613a90d682bb0bec0d2815c8e9f0ca405c474d8c2a01f23a5c1b9018d1cb601d80d721d2096c14580970662193481d471183724142387c3310e791c36338866f0e171614184470989c6120c84346b9867e0e42331c66301711ad607181388d27112c338468d85aa0b3436846698b020c22285c07d01fe142c3b9465f85220bfa32dc40700fd18ae73183c51cbd18a629a830c8c4f156c0e046258aae12a40e08c890249028639b833a802702840094349869200aa311c01701da0a1c0f1461d867e0e4a30dc43b005508be234869c800b01f4002822e8c33066c30ac775081e06fa1a7c34f069a1b42309c73f20950b861fc84af0ab90b6616c86c305c1018603480608c2302fc872460f89a61d72267c111099d1806214917e8463109411845cf8e8e18022a3c069232d000e00185468b7744a42e745af8e2a18722d6c7150c3516ae38a86188a2b1c5c28a45118e2e14422cbc6d50b2d166636a859882bb01ac0ae408180d20202117c06d045d0e5602a8394872701541c9407d80d201f21f3c06f07cd0e4602a8390872f01541cb41ef80a607ba095c051025504960288124824f0144093412980a204a2091c051024501fe034807e810701a4041440988a21022158c6d90561126636b8498892f1b5c24b44958dae125217fc71905fd145e38b85168a271c5c28945a98e2e4092181c71906050c0638c830089271b5c249459b8daa166a2c9c6d50b25165636a85948b4f2164426456790b220c22a9c85910490fde43383f68aa3219c3f5454390ce1eca2a0c8510f85142e42887868a13217c32d43e190be0f82283c7d10f9113063e887c089731f443db44af903e2072256c81f1025128e40f88028943207c3f7449f903e1e7224ec8451071126e42287ec88ff211441343e390e20f8a237c8711065116e438882c88931f3c40444118f9e1fe2207c83b0f490ff643087d487f721bc39643f990da1cb21fbc8650e590fd6431872c87e721ac39643e990d21cb21f2c84f0d690f8e42486b480271d5c00943e18e96004a112c0e100a208920a8c19b02a10f2638b915887531b6c38843998db61c3a1b4c6db209d0d1e03b83f4813701c404d409780e2025a1a2c6dd0b510ae637082b8864b01dc1fb432380ee0fea190c71b0c4907d602d81f4846f01d411b430b8e3a0c2a18fc6db0e110c3636f849c86131c6c314413980b204e204ac0710129024e0388092813301c404c42fd8dba169a17bc6dd0b5d0bce36e85aa85e31b742d642e38dbe128a164c6df093d0b1e36f849a858b1b7c25042bb8e36189a15bc71b0c550ad638d8622850f1b8415b427b8dc20aea13cc6db0e1509de38e830c84e71c74184423f80e62f420b5c07302d505a6039816882df01cc0b7400d87b6003211ec427188108ee0019108845b1b8482d42278006318a0fbc00318c107ce0018c5c8387000c62d41bb800631620d6c00318ad05c60018c5082c3000c626415f800631920acc241054a078a0a8c06b01be05d40ae405d8b12009a01cc8450f6900b632a8416805701741d440118402081c6dc400da26a1b2435e81ad0e6600448b78193001a07cc2e7400da26a003438e832f016e1c6c00890a7050a19bc0378199036a06e411e916f048200b40ac80010056070a016c00302be3132015d1350e3a003419780b70e36004485382850cde00048b7823d037206d4001854702e205640a8802d19760b0c64d4011801a00440158039226a1c7419781b50e362bb405381b903ee05645fb81ed228a1d4c1e48d0882b31b1435e85dd07721792053c003189a0b0c62a40398022173c89a871d001a0cbc0da81b900061ccc35c86bd0e5e1c6c2a381550a1a34341618abd02ae25c40c8810d0282293438682eb160d00ae00885cf001a1ccc38d819317fa44d438e832f0372))) (q (q (ReplayFast.packedGroup 6 0xb7a631c65305ed18862bf85e08c3f187c31085da856f161415b4c618cce16142ed4c5f86960d1a138c1a301c204aa0f7c27103dd1e0e0c9878301ca423262ec71d0e79316e37287048c370f5430d83d898b313e48434c578aee164a620c7370671126e2bf8c40881b0fcc24d840c98ab0a7408482b88b5719642bc85aa98a70dc41c18026808f011c04d470b80ee01d43854c5181ee09ea627c5531081313637882798e8609e2625c07100ea312632981dd04c9311e3a184fd20e1311630b8f709887201c25a4c418bfe0bf2490c6ed0af240ca461c9211186250261ecc3d1bbe10046ec4c3d880610147484bd19d120b0c7b94b118e860cda583cde10586384a577c45105c124863a18920935b26b42af492389fe41c2274c4e9106d11b6298846c924302bc48cc32f066d232e251849287cb128c1f248c78a721072451c6411145231627d830c91870ba446748c18d9a4182236c64d08d9225e03b80750c7a18cc44b8669113522fe0388075050a22a245ec6f7039d1fc629784e10fe122ee72881771b9d11b603b807108da1072456c5770b29228e03b80750c6a18fc45148a78bea1652288c3df0a21201623e849489e31304402401b803600840578139115a229c2788940915b1d0c4a048a7815e008409c801b114d22a632782628ec71d8c1f948a7906e25023e4c7c90b59229638c831315dd006e00d80af065e21da451c8e90cd2239a450c71907ed223644689330c76226a446c62f0c6a227243bc739066d151e2fb8594893f127c31b86311265127e491862f124906260c4888c80370084057801b09de04e200dc01b093d06265838e5502f637ea00dc0af004204e40c487f1003622ec2a387490ae215ac29e82e910ed22365888ebe90ef1b4c38c8877117e0c54290815708fa144c25683f9003a119c46486391179151e0578021027206243f8801b11760ba443b8c3d02ae01c40398e4f1d8a05fc6f94189815e0cbc0c4449f85d223020c4c3370e6e06243a489208313006c45d8189022a24644458157016201dc03a80730e8e240438684db05763c1c77c8ed70c2e24da0c4c8b9015e008409c801b002a047c24182c701ee22ec0c482e711810626369851b05ce062217ac029232645742a3418985220c4438c807100ea21dc0ab837906fe22f4462863d07f20fa424f87bf03120ac403d81d104ca223200dcc4111961b4c01080af17a204e483c88bb0e3202c400d807700e201d4039808717ee063c0c980f7021a146445188bf1142230c45e88c108fa0c4426d849509460bd41fc88c70c7a19a446248a38da61c6403b807505261ba417388a5114622a4453847d09b612543fd84a307c60bd42b9830911590bd638c807700ea01cc31983df1f4e3be417a83f8988301c40398c3f8e76064a61ec8bf09b6230a5fbc07100e641b2465c021015e2f4409c807100e6063c0c9810d0e7220dc46582e511611d863b0849497db01c4039818e97a301c4039813d031d2f16054828a96731d7c1f947cf8f9e0fa2599c83909252cae369870510aa2ca641183f70d52165245dc8bb015e008409c84ed05d2237a588ce4d02fe37aa583c17502ee374a580c047012d2bbe31a822907ea1f1417f4aed81b211da575c1db022209ea56fc0d304aa025a183c1b1060e05a2563c253046d2af655e8dbd040e3dba55ec21b040208646d94a4d8c6e245a51fc5770b3128d60b180b900e60c3a50ec40300fd26c630b83e6935b12bc1fc49ab8c8e0c824c5c0f121191e2e028878a9313013401349858b0e25de37c86d081130a0c32a808904c525c60d780eb02712526069809692630c9c14f8272910b14e40488196910714042b5486f90de17e42fa8aa490df2acc2fb8aa28d6f1adc37a886e8e571cac19d46b78d6e21c6282836890db299418b89fa8d6f22143a183370dea0cbc0dc8883021e1adc436887101ee1bcc3058609164e2ccc58f8a65166e075c49848858d6e2214485c3191301221635b886d14c90ea628183a88d6f21b418a83110d6e043c4b3484d8a5e2132395c74b0ae11ade4368311062a259c438886d0e860c4407b86f5066e0cec19780b70372220c52983110626278c149827d0e861bcc37882850ce22a343718a9f150622142bc872b0e521afc35b86bd11aa2ac455a88010ff6192415a85ef0ebe202c39e83db0d1214e480f845116d1221639587250e4611ec1f187fb11aa2a7a40dc72b09aa206a436c88506360c544fd86f310e2045436190610e86221418a886d163e07440ee833b01ee1ca41428931164617ac485891692631cac39488d5168e2cdc40085f508fe245e2ba859492171cac41484a3164e235623d84d5092921b637a8885062a1d0c19b832f037206d44368b32910b1d0c361906103a20454435887101ee1bd437986e3066e0cec19781b9036a21b44c08313134e23544ca896f129211ec14981dd050a26cc4db85ef1109235646a899e91b3116c41048d586261cac392872308f613544a88973092a077414987fb137e15d41f1486d8a0621b41d448858e521c943918575215121c637886c310e20c54442886b138922161888aac9107140c43fc5330ad521c63788b3c90df1d0c19b832f036a14140a3486d8ade0f2c0a5486b821a0a1a434c115050d219e297873c90cb14bc3d348638a5e0b1a430c0e502d1217e16388598d96) (ReplayFast.packedGroup 6 0x18e431d8a00944f307431d8637144d307660e863f146d433608782e2a19728ec31f8c20a13f0c5c0ec909ea193432428f851b16d943265f7852516cd431e3df86b10561431618b8a40a1870c5c4a750c1847209ca85fcc030a36305285ec04301a6024a85dd0bb17de14844dc50bb8a36149c4d750b594d6147c54750af821e0b12854ca950a362a7a4adc95b12ba1484547495b8a36149c4ad50a78dbe193429a85e28f631b4c3d8509f87d216663df85530562427c2cc45fb8c9615fc2fd82fca1431bdc368509f86ba03dc16249bba13e2dbc29689baa13f1494293898ea137426c535852d12b9426e292852712a942565cd851f16ad423e11c908b865209ca568cad10a362b4a530c64f14c1264e4c9851b0a4226524c9cb970a4e264a842cc571197232c414506f8a6605ac187506d88f62f224d4c52b1351419e1738afea0c718f41b18b329353147429189a8a0b714742948b68a0a3053c111830e93d70b9c4f5504f86c6209a824c2e713e1411e0a781909f4f0c5c7d35037855240ca812c51d0a462a3a5b1c51d0a52148c5b150038a3a148c5f84dd99bb22ac27f6c4db0f9d3e9e0ec8d6e88171c542054f7388e215ba205c52908153c76291896e9df3136c54b4ec585ee0e240134ebf8d9a4192599c6d716653a2611c89309aa335441584e63a0d20cea250c6f7074a131a205c3630c661b5c1fc83e90ff212842a9840b0492330270bc1ed1c2d397e2fd85df196e27fa5e6c4d709b62f324fec63113f9395631a863313a5393e23886969c9b0a7c193830a96e32dc431f863d14012dc6513864116e127f631a863313f9384e03d83f90942102a700c1e305e1261e30383449307261c70089830a4a2652700c5270a5a2d3a4c3c5290a4614ac4c34dfb808a0252415c99d0a5a2d52359c8291056130425182b10d66125a6f9c0d5012937ae2bf85fb0689378662982fc9bb30bac61c473f8e7e182c8254839907212626e9c6f70bb5373e1a8844106492f0e23e847b178536f626b89a2979f135c5e74db9836205aa6b7c7150aee18c43d4d0530b2916ae2d587a91add363628784390841046629a83870231361636986d515491f5640687d49b0700640f440b588f6169a00fc01f016935f624480269af704d467640b5816a143a4bdc31514c925864bd89609af307ec2df4d77892e35d625188289ae3122c0134d6f8bda316a6b1c37b0935357e16e8d55835e03ac0b54d518d6612526a3c5f30d09351618c89ce9a8711143374d418946125a69fc319138934f619682dc9a77009c1518d3989161b4269bc47d0a2e41bc2494d3585d22b5240bc48b026e205a697c0cf1a5d212636d884899a333440a548518db62142699c659176534c638286e7151934b60ef82f09a5311a4303837b07a5349e4e580fb1775349636986d71501328e2bf85ff068929861428ca292f30c4418c897892f70c4418c897a92c7258c18a8a609a4718bc6114d1f90aa1c1268ec0fb138d242e188890a9a37051c1e181429a2f0f1c68b4d198946235268bc3b10bbd3436072811e9a1712742d547f98e2a18c43fc47b386221eca3fcc5770ff11ece38c87b29a1330d431b8c1e9a0f1ba45294d0580560f3a52fc4db09aa2a2a4b0ca5f062a2582557c71515612a865578aa10c5e2a8a557c6370c622aba3c1c5330f0512ee0db84ba8c4b0684312460f8242183a453c637114d33063188cc0830f0c540c3465b8186196a681c0d922e91e460188790845f1934117475d81861d72300c0cd0c0108c621182308fdf14bc3f74d01836605aa63cc53918f129363a387b6947f18c451f465d836a19722d5c62f0b5517a62f48a4c91ab148c46a4cbd80d601b48b28cbc99ff1c748c7816c8fc719143f14cfd8b8a210a274c74109d1225e320889699f71c644704cf9836608fa67ac4510ab933ce36c871906220fca127c1d9049d33c614f82da914f075c4534cef89c60b1a676c4ef099133ae2f581d50c7e245a674c01703d1339e31b859299b7217462d4cd98b0219141a24cd78d9e0b7a66ac03f03c5334e14d830a872b0cfc1ca4cd18d6a0532667c0d50131331e2258cc3837215220f7c1cb03dd2c9e024811e934f269c18a8b2699830d8c51f4b7396e6330431c863716e133065b98c1d0c7a2e025b9c62f0c6618c45b94a0d941a18ec5da4cbf86320c6c4f04cbb8a5e0c32375c6eb0dce30ca65cc637149a16542bb8b78996f1be42bf85da996b0c3c1299064994f2ec41b18b7c994b156c22e477f81a21dfa0c3c521030d328e3a3869a99430c3c1974c9f8886152264cc6470b120fbc15a4c958c7a164a649c47707a1324629c8196991f147423e8492991b05fc3a6c0bf0e99322e24686d0991343c403e4c8784ae024a3b7c0c501c21dba0f9c00d03e5201628e88048edf05dc3b740098fba434c82e90d700120492642c5770c62165263ec57f0689317636586bf099907e60fc8db28c2309bc03586108bc71d1c62e45df8bc61afc2ef476f80d200a403f87730ede425c28481eb024531e632a809108411d9e3b38d851af205dc6c147678ece35f40bd8d8c8ecf05fc0ba8d7a87fb192c17e402f805e464c1b583fd0ecd1bce2828c7484f31bcc13c4c7788f6124a63ac05900ae052a639c2191ed931c637a827883f307e46de4c6d8ca60774633c83b20c1319602d80590532)) (q (ReplayFast.packedGroup 6 0xb945878931064e088c199827d049927f61d283ce935b1bec841492180f23052456c4890b0e4282424c2390f5d1fe631f863114711c9603c8bbe8e47202c2d445178bee102a27ed0f70daa13f42bb8a3917f6143618b903489fb143418b90fd09fa27ba286c3e907f21c8c25683c915e113f6391880e88171c1481888ac816b07648a5407980f2007c6038079016a41f454c8e8905ca2bd2153c3a50bbd02d62768e890aee18c438a807920fa1b545f88a25153e0a9c18b83e9016a0d968018ba6855b41443fc42a795f22f543928a9e811b0234648428f8aa617a2123c365182501e627682471d12007c0b982ef00f241f48688bd917ea30845168aa715fe120429f851b0c6a1b6414783f51242202c60d83c90de226b46238baa80f30a9c123801f00f202d629b82ac80f3434436a8e8902e61c7417785af00f221244fe83f5101613f436a85af07d20fd44058577016a204428b847d081626b481c8b60881714fc2868a1908162d8203cc5af21a21b540b98a2707ea202c03c84fd97fa2f945dc83c90a7e26b203cc6d50b5e0fcc01c83f510160fa43a181730aee13f405a833b04fa204423e85a92072053c4d68a1916c2076429c8078935b0fa43ff83f71032135446a89ad0aba05440cd80cd22ed20465ca8add0e4b1204391c28f0dde169a2d7c5230a362e6a27ec5770daa0fa405a853f143228ec7d340b597962bcc5cd828f0dde02d224ec60b10e10a9e36a824720fa2abc5468ab10c622a5488490a909020fd41f4903910161ffc53a83c90a72450c823424789da007c123907d145a0c5c55342479d12288483e82a70e4a1c8c5148577048e0c5c50c8a0713e212041ef828f0dde41ac80f42478aee1ca454689e314ea0f7c80f880f1022154c24e85af048e28fc660835d219a2a0a153d07d145214e4510907d0a8a007c8a382a7055b311c36084fc854f15dc8a78e8903ca0a9c5468a8309aa14147ad42a78e4a1c8c18b82ad054e286450989f111aa120437783e4a29f07548a5c1d713c5451e29f9109062e2862510d07d1441212629c88489477179c4384a2194420c5c54a4a2994762ac2513ca270c5e18d43188a28a28b30041e48be8a06b40d41e44ad18a462b4227ec10f09fa0c3203cc25100f2064a8a1c0f7021e235454148498c9a212253cc5230a3629e2627cc4f0d1145062bc86ed0cb216fe0f685bea27f0e6c1ad4c5786f24392235c45f08d52dc624b8d7518ad27f64fe8b70a27b0d4c0154d6f8daa35ba89dc363210944e626584cd088e1522899c0ad0a95211e423855ca26302dc23b502789120e741ad401fa04e007c895c29b10d5409e30488709d7f110c2dc4dd384fe1a126a1c4890da134de21c85b897031ffc5c08494972f202c2894b8181ee0a1a423c4af108d1f5632c8b7e8a2f0f245b08b9717290f861c182f286cb1964605435f86f6105a14bc5250a46299a14ac4430649007e1f08a9507c2007c55b40ff8afe395200fc01f07c2445c6928a9f155e29bc558902709b603fc53a83df156a11443ea8a8d0b562ab41d2857f0bfe374c3378d43087e13bc80040ff89b611f40b9864b0c0e3a2452183df116a22cc45b88b914a63afc374814f0a2e34dc407835d06ca0d7c3ff8b810027125414b8295002603fa521c2e91485409e88b8a82904b192c4124ebf8c0e192c8328ebf0546314a5a6c6f716992e0675f82fd029e15cc835902687c3007c1758c03218a0f823e9c3a507ad0f861f0911714de1b6487b90e707f211f42568c39182a44ac0a79065051a0a7c5c583df2072407c29e8beb161e13bc4908b8118650f8688b8bbe86d70f843e9836aa25b15fc1794e55874a374a5c0c3a50dee2e042634deb8c9637aa5b1c64b05ed2d361d285e094df2d8c5a649dd9caa29bc4ee45178a2e29d41ef8ab08b5311f42d4512b8a2e2e2c1ef8c38972f11f48134b4d972e149428d8b4c972f2d3c28f8b96a2531a9c59949778dba15fc4bb50d18e2a434266dc4a319b52836506862f0c6a283a892c27f0499341e683870497df148c28e8beea2371b94556401f86f6007a69bc51d1a6d43ee87d8272a1ff146c5cc4e01832225c40a34d8d80b2015c0a4401f8ca2380429c8d8d21fe015c02c801f082e052c0a183c703163afa700c0190b06380287fc5390ca23634038808d21fd446637486e51609445e1bf90e4950b2a4c26c8a84a22b15e432c85aca2271ba43738a46a21f046c1435109952a14fc546510785d2293a882c0d30515440e4b8814294df1904537430b8a4a146c5344277861609dc03a90faa20301cc03a8276a1ff43ec013816720c943f650f83c9142d43ee1518026832b01cc0388194a1ef1c5c38a8bfa9b1b363420f50f58dce1ba457050f38e2a2ba486e8ac321df0fd4405902695df149457750cd8a6e4332876c3c921d7053c08781909407120c67747d58a7e1f5480f4a01940218cc31a862f140542c602890b0a19f433c31a862f1479439e87386330c6a2812873ca390c822e0a872c537021e13ec1714cf1864e33c275fcebf05f9438e39b8336a1c30dfc2fd4d638ca2358a86fc2e715e54376574851f1585436e1738af8a1b30a7c86050cd89fa4332868c71717f931363028c4c873318141cc50cf986a18ec51c4b818d9e419251bc1d920a928065008b810c8228da60ec327066d28ee18b8a3a9403) (q (ReplayFast.packedGroup 6 0x1604190509586fe194c24d48b5a12a0bac45a50958de624f2841c7dd20ba0492484c6fb12111f0629b87c099eb149467a507d82ae0f22151c53705451d4e06287529cfb0b0415f8e7c91b31b3435f82de8b8323642e047618ec21c1234cc64f0e8e0a1434c506d8a0a41ca835c6f918c91ed632487b49b0b0dfc24d4d078bae210a50fd07b03d10d5629e83549353190c68349938122287a3c8c9a9132508c605f879082a7054c21382308deb1b646c242ad8dea0ab2426c00122691dbe028876e8f7301443dc441b8e922132004c0510011106620d873b0831419e01f8026a0b70e9427783d696531b545945051850602e24f7c5ed13dd412627b856aa08f19cc34b4c35a08e30d431c8b82a08f18bc3198b86a07342641325035816e19ba20fc07100ee107a09bc13705bd2af65498abca0072f94607853f17f93f3609682de9f4f034404b430b861642d27ccc58306ee0bf2472c51d0a5223927add103031d3d4636686bf05b93d360cf874c9d1317543684e638df21782711c4872119387633090989c0315142264277804e059c13b4dc589120d6a002c00522d1350e37d8d4293d71bac4f54a8f94f6323c547410783c2041a4c2c29913090936114824c8377449c0dd4d398e321c545a14b2f8e2e1c645974d2586ee12141624d078cc20c82660c6f71a71311e0398075061d310e6218ba50a4a2d52621c5230a522db24c3c64b130d2e5e03b8b9697f72fec7cc8e2304923d425fdcbfb0486092c70e4bfb9c1a09147a64bf18e7a45240c94aab8b020d145558bc9809a0bf232dc0350cb52f1e114902e973706c484648539792214c5f14b998326065c88f9134972f0d2c0134b9385d62a7a217c3130622278a1aac42f06a9197e188865e971b0d5c1a3405980b206d40778d7d02712bde36782868b3302ac2cc4af58db23492578c84313592b465688a4095d33f347c982031b95007e00f906d1731041e81f8a99020d16be37c8a930da10d962d7836495a330e41148b48820f041c1434abd8df634e2460c8c106892aae2c081e306892a6614e8026836f06dc0a54145825a0512549c2a1004d2a2e6c584b11b892a1674384b11f71062e0c5814c949331540134a458df6122c15086d0918f02444634a3f826a0b6251dc10d04f528e636782da8f671b643d94a37a2321c1251acabd043e086c1048da69453039c07486d0944f2aac2f78ab2943f14e43bd49fd927a17c44974085810a064a4f7c6390f6127ae3728bde8f4f14cc3d34923a0b64252490c317146d244e23e851d0b4d23163738be8916f1b0c838485387be2d7a408c47d08f62f1a407c74918391c961d284e707a91c061968a348de3139c4fe46ef83b229022f1c5010039169e5cb83f489ff1bc43a084ff0c0a0c7a2ccc0ad0a990ab63a0892280f3119c0ad401f88fa12045c940138026007c1568079053e0a6c146457785d62922156ce890026007c03c886b051b419c553411989b22e3203cc01f002601e46134013851a004c03c81191829004e08c8013053e436a146c11900260a6c54f4119851a0bac08c807918710a8e08788c4851b004c08c829b156104661519079055a0464009829f051a41242bb86310e2a1b5418b82e715a23e9c38090df206611f456e451b85d2294a28bc7471cc50f8e1748a44855b004c14f829b14a60ba408c42a38232004c14f829b051a1b3c15683e3147214dc2bb86310e2a0a8c28d90de87c70ab40098119053e0a3482485770c621c5436a831721be146c7d383e90e0240cc23e8810855b004c14d89e300260a6c1f1829f023215dc38a828d0daa01e428b853722260ab45464517a2262a1428b43e38026046414f829b00f2214c4f191130a2d0a8e36a909e8233046483c872482331c9429b85770e2a004c14f828d0daa01e408c89ef142e287c37784810b4e203c87590fc823301e436a8013051a0a6c14f87150aee1c9436783e30a6e18c415181d9062e16641f485370a36432448a89130232009c1b990ae87c714dc5288a8b0dde2a4c156c4810b4e203c87640138026303c45b9079003e22dc36f853707c624842f180131d1227ac36a81d9062e0b9c5708ae90902289c2f98af7214e2b0c86e90f307be0ab2513d0f50a6e102c269810f1c012486009892094431c5428f90ee94331bdc3688a098b0e009a45bc72505d6178a459c4d717a9178e009886b153d053e07b88b68027004c175814e8027053c45985e3002641e426c8a8c9167178c55888b30bc6278a459c8b3029e178c00990791d12146c50445178c62075428b4a098c6217dc51448b38bc6053c54a82e71d122bca429c4d914be29da286c4d909b6282227ecc4310a5053e3929079116601e43fc85e309fa39340a7851b0e2e1b545f58ab70a1a290227ec8b300f2178c8328ab7029e2fac28d87f9090213f245bc35d05c522ce03c8c028bc7443c00943e38c5a178c51343678c62102a153c603054d004e392801f14322884435801286c30bac4f140139d1228ec86884db0a461b4c0b98577147217dc7d38a95116622dc5298d0708fa1ba442a8853210a0f8c3fe836106ce004a51dcb0905ce2ac251cd04913c528a63698fa703aa444c2054a218c62432a50cc72510d62a0c1738e8915b91c9603c801f184e01e460a807914821c9489580790ff2148c36a90f7156e0c5c0ec83fb0972) (ReplayFast.packedGroup 6 0x21e42fd88d106ba0f7c709489d800622fc2f3824d0c96216446191a9210240ec08a846d10fa03dc28f9181112a1c5c8ca86d311ee24ac440847d0bf6225c1fc835d1a81221e8ca8003117e179c126864b10b2230c8d4908120760454236887d0eea074444a87170da618d410d8bc690b300544169199188d147e2f8919485cf0eac17e424da32a17dc126419582360652126c91111e622aa001c925112a1c5c8ca86d323020b9c001888d049a0ffc28f91a511f624cc44e847d07be21648c588dd110e0c4c5f68bf701ee3fb448d4859913a23ec03b8071004200544168859115e047c443807b1ba921665fb8012849b460412688e91ac6234a126c24d11d6358c42c424da302000c44682e7232a179c2f6890d121e23241268d05188e1b3467d4d059ac6235a126c5e7232a24b40e888950e2e1b4c189822907ea0fcc2378039049a19ec2d6857319f70dec8c4492d86f63e02487c51923362392486d1950bda2264481cd63140d234e8ca89330bda24aa464d1950bf223aa001c65305ce22542f388590006126c8c080b1075a23244ff866f196d000e3298075093602c403b88d300061c3465b40038ca6126c46980b1015e01dc011802100e60ebc1d2848d12061534001814b059e25da481c6f90ca601d42bf80b100ee1c342ee48d3815e00844ff88c9075e0e9409c814a919302c403b80750e1a177a42cd1950bf217c449642e7816202a403a80730bce0e1446982e70ca6216427d837f08ee3414464849b0d9a0c3c57888c285cf46944698385230222548ca88af06fe439444380732316393417341958a6e065244ad1a9112a234e08a903a912b240c45f89030e8e0cec8d49197210221f4481846d0eea07444868897105a33ec00a827d03ce243c4698de91129234e41688d2921f46044874de9a32a1b4c5e3487d905a21f443c831310e9244600a9197234237a2486c90d120724448ca48db8e321c5446d48f591ea135c26d890291eb23c426c88f491930bcc88783d885cf0b9c464490da33e220448651ab88a2158a488c5f9122146a647988b891ef01d447c89a911ed469e23d84d7092946962fc9194a31722748c588e311d50e163288384a07741ec8cb4de983ce1dd2471c07700e201d4039807b1c3637a41ef815711b52206234903a90fb20b418d83152342223a236c87d0a5614b429388e308da23d243ec87d0a52148c43d846d1101468e279801c90b30dfc42c87ee8e1718b4385849e9a0b0dfc05880a900460e1423b849b1a090e1629a8385083d280e1bf8a0291e70bac8ca48a3802a07a244bc8a3112e281a472c8e511e6147c4714925924a46528d0d195117e312c492d19f0bf224928cfc5f72329467631a821b049940ee03b807106f6106275cc07100ea1cdc1324dd581f63752728c6490e15392632a903a856f01dc03a82b6915301c403a88a884bf01c403a825f04c522ee45d8e489bef37dc75c817b1ca1097e038801500ea194c0f4825e843b082c10e82171e89144e2408512a33719441bd841e9bf305ec6fc519983c61b341a251958bce46528cbc82d118546564388940a32701d449851919b4a185c6da41c182ee07028c7d0d30725463688088c2905b01d4039882ca3172274499822911b93b163288ec4a313194417e5187820a04bc2728148a30b267429189b8a307149c2918996a30301d403b86689a5b194c1c58d2ca2ff09948bec0d3012945ee36985ed0ec545be116881d009245ba886c6dd0dc244326a3c6371a8d45e62ac81a1038940c681885e8948f0ba4523517787421332886c25b03c9071e8c9910d038d08d611a8930a2eb00ec0a6517388ea1a72181c29104520c0a8b8c6490b0a0c828b7c23503cd16fe37685bea2db0d5c287516b9452009a126c3130499209e4138d1ea2d31b442f282cb13fd026e021809aa2c3194c0ee8c7c989f194c1a24abd8a6a0e14163420f957a009a101cc4f0b3507e610181f91b41080e107820303fa3d4a107cf49041e3dba0d3c1a3034e3aca8afc1a30336069c73a515d8906456e37d81350999454e299816a9f4f1cec131403b80763e9a7c1c44b0cdd26a62c289a89f03194417b4f7b8a6e0b126f3c17f02ea379a51cc6c11471394e16889fe9c97392c10d821504123d12725ce4b03f608347b74e4b9ea608047a445b58a6a0b8a2d9c5b31f023fbc2de900c8b6716d47bd85b31f0516d62db85b51fe137466e88e4b02ee394a8a8d15322a145660bf817b1d91455e0e981d51549454e2f885f70bf2305a8a8d151184617bc60c51518bd617d4617514b96160b94559514981c204928a3c343085a0e4a8a1c4f319750c061498300a24f0b44199511f885610d471443dd833a0f74091510f807e07a40f1865305f9137e2ad865b09be11243bb46278e8215c2220c0cd0c4d00ae22083510055440e0f290fd83ce157614c8049050d0a561a58294886f10dc215855ca13f191484f50f58dee0e942f250f3826a052a419c53f106543be2128458a1db2a640138103050d43ae14c8af0a1bf17cc31b8b2b8daa2cac35286a30f51437608a84fb0591436e36786c3099526163708984a19b1c6c3238850a1970c748d14fb98a6a10827d1cfb91c5608dc1228fa2a19302e485ac32b066542be24584cca1530c541fb50a7809a2e5a3e3c7c70a250276067809ca14310b41a18390a13f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18cc53847c7804a006408f43b3826a051c879803d023d0b9e1d982e6860314ac0ab847d0f8e0c02224c4490f253c1e771867d1e0d00160bb819b017e00128dac48310c52576291895ca36718dc5384b5196a218bc5a951b18d9a0a846f051af825e31728d6cb5501f626328d5cc370c6230928cfc6c3099913c624c84f121dd45761748ada856313c4158496392c60c4418c897c94b30c6418a8a5894b703b444d497992f225744bc831514b542760828113004d07060cd81c0a09f18f482741cf8dee073a455c4331155002e066800a8f1703343c5409d8856027227ac52f09e941fe27d919ea0931d24824487f8e9221fa6f4c4730add214638d88508d73109c35c49eb84aa4412426c6f71bd11d5e12b907e8cbb00fc0f3460f89ca457202dc05b02c50ec637f89ea847719143ab41ad835e42720b8c6c50c061af42ed87310e5e1a5c1da85dd0e3a44d432e8471074a15141138171071e08ec4269165035a185c1d881f70c1e05824f7c6e513dd419e02b9066a27718c489d50858c6242123b7c19d0edd106e27b841a816b0a9405a40798a6201e28d4c049004d070605f81c0a293068c8a4424b84b6092a16bc5310ae21cdc20b41b3826a0b5c167418d836603940c6816a99af1b0466b4e5f8cca0e8c72f51a58a621944233835e8abf1d0c2af51a187960f1463c48278a4a0d8c26d8826900713ec40151738a4a46aa419c27d089e1a22309c5050c2515f62ba857d06d50f5e3a382890c96181c8b943c9879205e4419434987b20d241eb519f82260e0416443598c720d628cdc57f1f06176a8ccc6d70f9d13d627a830c8e571d24299872b0fbd46561b782c689fb13f438245a78a42055c2d3504f8a52413a2dfc5750b7d463e0d8816ca3171ff48d350498a5e41220ffc6df03fd461e22590468bfb17f463851258c7644924e6cc0102ae27328c2cc331876196461c51798dee13328b6c55d21d940b618d807b0a5a40b412851418b0a4262891c37b1049445633882b4a22314d41635103815a19c4337871b072143fe2f79140a1df0a4418882b087cb11ec1f288d4916f210c16f455f916e41820c0c4ad101a0fe440c81810abd42a6193829f0fd923de32288f6a14304d46ea81e2881713642054dcd8a6e065a6d0cdcd1b41417e18d831513f120e636b8838921b10c44864e8f987a3a3a822c719215140ee28784189fdb094c01f8ac7103a078a5e8c22917a13e061f486a90b252dc61b18b709afb03a46be47b78e8a1eda428c64910a13cbe1ce8381075e461c01347db8f9607745104187862a1f6c0c34e0381ca05aa6f9c0431be52fbe79784051c050256021809490771cec5f7883b05713d863a2884e9e9744d436841cf89de073a6e6c20904213686108820703f636826dac4db0f61219e00b81e686b31144341421786b20c8a0ffc74510cd07f60ff8f951ec207f46e641ff83fe36d410b8f4a9ea7365c2ac8dc8909f1c6c4274d3d82620a7c69e4f4f8e8e193c142869c9d130d8c64a43e18afe17fc1f04e7d8e7210822aec55d0ee939d635386a30a561f3a70fc13509d61dd47098489074e1332709cdd51b4537a62c383a70bb53756024803f0291368e0138103143d350614c89ac9a5f0e9431042498a5e15c2121c2491c4e38441218e1e9a0b119c8264cfb8a7e2fa2652c6c10d9e0b72181c71b1f060002127c2910c620c640ec83030452093c0bd82b097df0ddc1c58a4897a318bc88a45b586f216d25e3c37f05921b2c4124a218ca60bc24d8c7470fd126263228c530ead24ae0ed811d057124968c2852b0a4e2e9248dc6470caa004a489cbef21fe2e92463c7170dae244a3e6c655118d0b6e36686bf05b5092e0698045012e43a429c87cd051509261258f9b04923d4a125c24b048a3d3a488c739032d243e4ff88430516440c2fd804d20f6078a486c3411361240e3358671088a0c221a1c6f905b907be88881ee843b0d0c8c7400b884e0674255890300160872481c19d0956002230ec4270c3923de2c082f091e7036489148dd857a1ee22ecc2bd13fd174e2e985d90da104ae095905f21410e462e88e88801300241c848d789560872469c253047123263c987e1072d22be82f8128915712c41cb489d84a60a2a44dc1b50271226606688590f1610443c94895819245e2167c05b059e1b441a780ef20421232449c3430725223e33e8d2e910f10a4822401d8e8a1a7439d801c8a13015c06b80b884db067c136850889bb0d3c4c444498892137243ec44322d921e607583068f830c343e088608aab39c42aa8e7490eb422c0b748139526204a439c539082d001603382750c2e10c4439800480fb030c2018425049a01f242cc19d095604a23c5c427194911b6026838c85eb02f417a43e7880211b430b87f301660f9a28fc04b023d11b620090ee849b453422c421d8f1600240078390842308447a4821f1b35084610982151b65082e73e8bd0840b06cc0b641ff83fe082c6d140f181e205a20fcc1f90422087410281f9042208746ce421183f2084410b81ff1b4d08161028d9a8007147c001824d0c96460444a91950da6179c45f8859118646a481d9081022a21f4236889b113221d444788931206055c23e8633144111b600188bf0bce09343258859118646a4840903b022a11b443e851f112a1c5c8ca86d3113a18d444388d71a0a) (ReplayFast.packedGroup 6 0x104001803f00ae04ec03e89fe810715342b7407d943e04b462940678c3e4262020c3bf007e015c020806700fa3aac0418eff00e603ac629815183d2034683d89fe81070efc01f8f371ca63f4c0cf8e650f1e05d40418e3700e203440a882330f3e06fc0658fc104b6243a0a8c17501be35940ae81511f560bbc42189ff228206ca041c17501be02fc018878502b21d3203ec04113fe479c04189ff108617442d885d500fa0c941d783c30082019c0e28427007e1e3c02b837b034e01d48b28c53148a049c1678e471d4a3a1c7358893019e1f64878817b1bc6095c01d417b806205ec50e41a7908616c403e8325075e0f0c0208067038a109c0d3807300e209c47238ea51d0e3a047358de31126033c018824502f632243ec41a786e2020c4ff88430ba201f419283af0786010403381c5007e1e3c02b8c53034e394c07791350b5d069e62988430ba216c4213805519663a947438e81148a049c0378893019e09a473590d321ae06640d3844b0a990d1e33e8eca864b0104192808393fe020c421432593fe47641bd91e680fb010401f884313fe287c041837106f6087401f832513fe010450f80d7121e090442180830ba2096c3c7807d0cea0d1a03ec05719ca395c7048f31024e00c48ac807c864b27fc020803f143e0dec1b880d7121e090442180830b62096c7f683af0786019c0e2842706ba03341a386750cca26a419283910f1611743008eb12032153c09a81310a950e463fa87f321a643c4449862b046238c21a3c9ff007e287c1b880d7121e09747f680571a3604b485390590e1907161df8ff71ff6398474e8e531e5a3f44066855b033e07143d090f104e2035c487825b048208c47154271a24e27fa136c435119108762228346824f0dc40398c5301e616ba06ec4ab1191020e37c804107860ebc01f8cb723ca176c0f3873b0caa1b2c2c3830d0719019e1e180410242051a020c3bf007e27fc02082a100ce3594140884280cf010407280dd004a0084093821d033a27fc15e83c3075e00fc02b8123212e1e8c0338ffb1de6156c22081c102e638ac0688095099e0dec0f4406781ba067415e81230f261f84150803f084e210c2d88397095635b41404041843a27fc15e812707860ebc1df8057214e010438e8d651aa644d45cd8427108616c430c404180ae429c10e89ff057a049c1e183af077e00fc3c7826d04e247a403988430b6201040338ff7200a10b430c406787ba01c40338073043a27fc15e812707860ebc066839109ba090404143dd908616c40388073043a27fc15e812707860ebc1df809f014a18647fb83dd04820e4230cc6190fba417442c82251e0918661cb8893095640221eec09f010738ac7f78ef3080605dc30c80828723210c039821d13fe0af409383c3075e197466a828b1ac6043433a83911132156c77980e107b90e4603880731c7a40247828403025705dc43d404180ae00fc3c789ff04e247a4421806700ea01cc8538127043a067415e83c3075e0efc1c8810d022a20b4020865d1ac63a2c44880cd09ba3b241348fc71f7a3b9425580e102553b267648f9a912301c47d18e2b1fde100c4484ec981963b6c7d680e10ab60f72745c07100ea01cc8e58e37214a3bfa26ec19d084e002c3dc80e11e090106038802300ea0774131865500810e4612f81e284e309c44ff426d807e1e3c02b80a904e247a210ec9ff024e0f0c1d7826d02760e440cf831d077e00fc3c7805719663aac74e91d3084e033442185b10df23d4451490a7038a3a9410e87a287230efc01f878f00ae04ec6598eab1d3a3a2c8e98e87084e210c16982cb0e5a16c46f18281214e13747528073112639ac3ee840f03810a06074810312ee07a2136c9ff024e0ebc1df803f0f1e015c065826d027632cc7558e9d1d16109c02a884305a60b2c2d88ec901ca03a47358977072201ac0cd81e71d6e090413782809d93015465980cb214e1374752807300ea224c7358e8121a6066c8e1426d82760ebc74e83bf1d56049c4ff83c3007e1e3c02b8055084e09b4138c6f9108509b60cf831d019632cc8e98f51145247a40e2806704da1e7a093c9ff07863cf41d78f2d027639dc25583bf1e6e109c01f878f00ae210c15e8ce50b621be41cb87dd20ba09c40938ec901ba01cc8f4c4dd18a60acc0f451e5a3ca479e01f8a1ea3cb32dc2bf83af05f90d0e421813b06850c0e1819134a3c72c9c28f82f0a3c314a426b89eea3bf2a748778b30a3bb0c541888964a3b71c645a44ecb972230445f384d517752a2e5458dc89cf3002c7714e6d9d9639e40cd8e6c9d97068c0ce8ecaa3b3111462f51d78bfe32da35cc6b90f2b1e543bc51d589524522182c1b1060a03c28e9ceb10ab63aaa8e8c2c31d1545ae02b803d22d5473e080818e808301041c6482b905614ac294898ca39b2a3426b8a8293e70c6c4f9488f8856223a8e5cfab1c6e09147e0467ba02619ec7df4771815606d43b8450b81be05ec28551c9835a063a8e3cb9b031d4716368828701d213728e1c06d04d2435a8e0d1c116ea190451551c18c7e18f450247f98ff228ac31a8c1e83e30a840f848c789f616d23e7c6d50c6e41120c3c47d02ae1c6446387cf0aae061a8dfc4510d110ece2778135028e0ecc24580e7039e2bc28dec4db10092ed65da863316a546ee1d2860ea3730efc87951b78c5e)) (q (ReplayFast.packedGroup 6 0x1f642a58ef6824703842aa8f9f1fae3534368887d1fd624343f290970bb2048a2aac435024a12ac6b08fdd1f521b4419f887d072640043ec854b81662432092c8c902490e567fa900f1fbe3bf402084ab072a038484144a780da01ac76c44419dbe39e475e41cd908600fc22081e7149a00fc22081e700fa001c0e6810d020604542128065000a04840e8805713fe1be411983270656129c728850b9116000c4948901126e2384295830289bb00d43a644a7804e129c05c839f18c1129e5048027073e0f3c2ed845d887e19ba220c007039a126c2fd81dd08631cdc849833a884b050403e440b864e426217cc0511f6638a47f58f2704de10c40ce806085df1bec2668c5d0d8e1b3c0ac407d80fa210a15bc6d50dae2ea2040c035084a100c22b914d0101083e036806900de386a0bdc0c3019a38120b8c33f01e905666a1820e82a3056478d407d807e01f42ff8150825704ac2558ecb09523edc7fa867d1ffd04ae02881710962403c781901b02563f120b8cff31de23ff47da812b80d6223a068c4ab0d7101f600380d0800b001c03e80050276210c068c0d103990016002884281eb015421a90d4800b05c4003807d039a00fc02b89ff210200141da839f21da01cc03880770006106407a8de31cee04ac7354005a3ae05ec0f3807300ea01c403b8003056e090475b8de31cee3a9474080051cd505c6177800700fa07340b88065007e015c2eb83cf13fe10fc17c849b1ac608ec39b873b08ee3e0c2b542f98bae0f3c21f81e70816227417c825d07221c32205c3cf087e4324120807300ea01c403b80031ca239ac74a8e871bc63a747528e811f06457c02a842d04d20182177c00700fa07340a080d082e3001c01f81710282210c2fd815082e3001c032807d05de0ed4231847108d200fc02b8843039a17ec0f3864f081627fc16982cb20f621ac08a8df308821a4434a8171088b14ec3f444418c9e22a4131817b017234f470e440b800e01f442181cd069b27fc119c6f904650bbe03e8007007e0f3c68388430bf629840f3423da13a0b22119c29905b901f64218065079a0ee41e58007007e015c2d885cd0c0a17fc2e581e9046627fc50f8103022a01f429e8ced0ade08f41778ea7195e3a6c74984290722187475090d308021fd422b80cd1ce50bbe60a853d05320b7484088f522da0bbc4d18bc1064e0cac5cd8b210172055c2268c9b034d0bbe26b8ba6847b14f411e85570aa908f61778ea680fb27fc119803f0bfe07a42e68a1f022a079c2e585c50c0a180c1e683b90796001c3c7805700fa0d34038825b0502151411e43dd8dce102a0c3c315030d0d3601f85ff03ce0d3439b825d06750e4603b8390869b27fc01f85ff03d20f2c0038057069a106421080770e660e460d3916c869b00fc3c7800707960ee41e685cd0c0618142ff85c50b96079c0f4823313fe01f402b834d00ee45b40d3871b1d7e32c21a6c9ff04660f2c00380f5064b172c3c4803f0bfe07a48408a1f022a260c2e6829905ba01941dc83cb0bce074402b832706560c941408e01017101f614c82dd21020904032856f208606e4368847919f201f4129825d04960c3c8b8904d066221f45b980f5068f40ac4c78d39162a1b4c18a85a716d10c9643d88e711d22344181c3151add01f6120807d00ea01c47d382630e6e15c203ed0430a9e42042d8805722da02e419e81a708460b5c3bf80f500fa39c47568e831d323a447348ddf00aa00d4308407d80fa030c0668dd680fb01f422b87f50fee434c207839304e23a346ed87871d2d0bbe2ac8e72859f408486e4281839e12246b8423d9d5e3aa474283471d6908ce01f85ff0276054210ec0310a15073601f81e90afe443a0d3c357130903d661e8e8f01ea37720aac9312119049e39c833a81eb101c74f407d8ee61ddc86984110726115c74d855b1cdd0106090819d22be06ac7634007908601f41e2804100060f0c02b823306f6314c003877f0202051a003c00700ae0f140208003046600fc4ff83af02f60dc41bd821d1526174463886f900fa01941e183bf0f1e0b743888ced034e45ac0a34007807e015c1df83c3078a0104001807d13fe1be41d7817b04660dc46298a9322da078c120837b043a0dfc2e8865718e20af43c781d1024e473c140800722d6346a003c67f0cea2bd42d886c70e3a1c4c8219167039a0c0c07a898301ee001c228897907f613042fc91de800f08f45b4815503661e343c981c521e21f84003808118f622ac641415582aa326a093c1270e662e6467f428180ae00fc4ff83c5075e0104001817b04660dc41bd821d1526314c37c82bd0b6201f403283c3077e0b740a387110502352411e81cd059e0bbc20184590fea434c84b8893036632a2177ccdf1956356444c8d4a859f31ac6378c81113231ea06ec0dd024509c67da8f151dbe38842ad81c08467015c01f83c5075e010400189ff02f6174463886f9057a16c403e806507860efc3c781e9143e0acc8408e13238a0b7419e836d06960d3467f91670e2202548bc81a7047a07140d98c9b195e32c464e8ca918d605542538177134107163c990970fc21e8c1c98cdd1a9e31ec6628177088106ce1128129199612a466641a78e3635346b08cad1aae12ac381885282f71be465b85db03d2161c8b6415d884e10ac2128ff082b3002c7dd407d878a) (ReplayFast.packedGroup 6 0x17fc0f48103021a001409082330166109403283cb0c0600040f38241057a16c405280a3000e003c02d809d1ffa3f9471f879500dd027604e80e1044a03743c68fd91c5a43c43bc409d9dea3bac0688df480b70294051827504de027406680cf0956016a067cedf113a3b42066c0e1044a03743c6909721e21e8c138889d1c321de47ce409d813a08943c990970fc21e8c0378271113a3e82059d0ab072a45a204ecee3113a3b5a037c61d228e3f6a02dc26d0251000615e85b1014a028c3c7800122d20e54037827504de016c44e8fb31f7e0144770406f9e02404c0288ff880b73ea476a8f9f00a3038406e4001a2ca000413a8d20801f00140908009108627fc01f81cd0bfe07a411985cb014a028c1e5800700ae0e44398873322ca00042108275067e3482004c1cd07720f2c032842500fa001401f8057001214f40d5806f13fe210c15e85b10bfe172c0f381e902060434067805104b624c4195816900c2003c03b8391099e02e46a681530365003e002800900de27fc15e88430b62018403e803f039a17fc0f48103019e0144498810d065605a40f3825d04b60f2c29e856f03560ee4090800706aa1064192805b001e030c0668dfe80c306ac25888af1155016e7148feb080a3f5a028c0cf00fa00fc0e6806f108617fc0f4810d020604542e585c50c0631342d889ff057a0b2c16983cb001214f42b783b9000a048467681ab084a001c3c780570fce45a419683950246133c19e80510efe0ffc09581290f1a1e4c05987e11156016c7f583071fae24347cf40518bfe07a408a85cb0b8a180c62685b1057a14f42b7812119da06ac3c7820f00a2054402d809d01ea114c765817a80a30d542ff81e7048216c40d58051060e018417c80e109620492091c0230919033e03e803f039a01bc42185ff03ce172c2e2860313fe0b2c16980090a7a0ee41e580650f1e015c8b28757113a096419681c5089a1c02037c1cd000a048401f88430bfe0d340f4405b80b6033c091405b885206ac028806b1dea11047608ed10cfa01b444340099086002432b805b07fe07341dc83cb00fa10940028121000e00fc3c785b10b9a17fc2e281e9021a0acc3bf817108560b5c0ce80cd067e0d04368806f072a27fa037c05b07fe002432b803f0f1e001c002807d084a07341e583b90b6217342e285ff03d20434159877f02e210ac09082d7033a0cfc06685d9001f0144035806f0f321ee43f0800f07263bb42018dec80df01a40378dee80d701ac8584341a2ca33fc2dd8cbd13fe038446e433f80fa00fc0e685ff03d204343bf82b30b8a17341dc83cb084a00143c7805700ee0cb4267871b19fe3afc2dc81b313fd0b5e02b82d70f0201dc140832d20861514671432d80ee1b441ab916a85af100c2008dfc82e30ffc0b88ce11e3e3cd4368808117dd05c60ce81711c52447c71a8e3318fe12ac09286d101c233e46f84171833a01a405f81711fba3f5c21a88d682e301a41ff840502e23fd46a68feb0da202062218b8c8013016c1ff81cd07720f2c212807d000a001c01f878f108617342ff85c50b9607a408682b30efe02046b390131ff23ce47f08e390da212ac0ce833f017e1014004900708462e32040c08105ae002c7f284071c7d0b5e7ec84071c59020679284071c15016e0e683b9079610940028007007e015c02d808113fe0b5c42183078bfe172c0f48d6720263fe479c8fc31fc20e44255819d01960cfc803842d00110b5e02d8081039a0ee403e8425000a00fc02b815110850576036806b1db9054615e81210f1e16c42e685ff0b8a172c0f4810d05661f9c3688391072a05747368151019e0b5c8058ff100163cca0a8c1511f910b5e03780510f321ee43f080e1228e3bd20e2c2b5216502060e683cb00fa01940028121000e00fc3c78057108627fc67e8c4d0b9a17fc30185cb051607a444e824104b60974498810d056608cc8b8800106621b441c8847908322dcc1a3832480b707341dc83cb00fa10940028007007e1e3c0e880570cae210c62685cd0bfe180c2e281e703d20454081810d0566016c0409171060e27fc1a18327065605a4285832b064e096c215824103d2195c09082811c2641440e280410365071619891370a8a110c36882d708f22dcc1a341b3867a0af42d8844d034e07140d9430785661e3c4ff809d885604342d882bd0fce1b441c88395013a0c1c1cb91470c3a12ac7ed4307860e3bb4773834106590e568148e02865b10ac2208ed11dda3b9c33e80cf07cd0c1e215805100d6068c070888f0f72048e0668f14810310ac03e803f039a17fc0f4810d0206079c12085c50c0617342d883b907960194212800502420144003878f00ae01d48b2889d13fe09643ab916b057a08cc1c88419067a0c1c192854f013a0e4c040806b0346038444787b901863882040c4411dda3b9c6f680cf010102763ee90d320ba1fd4112809d0881016e03e803f039a210c2ff81e90566043408181e70482171430185cd0b62195c1dc83cb00ca10940028121000e1e3c02b812300ea459444e89ff04b21d5c8b582bd04660e4415a833d060e4264196805b08460be41c987dd20ba089477d88591d850be617c8fd680c33ba47708df100c23bda091c5b10cae45c4091887502d5048e1ca854b0346048a2a5cefb1daa3bbc7748cc9095610d4368839710fa))) (q (q (ReplayFast.packedGroup 6 0x11c47a744e789ce1f4a0b0c1610352192c271c55d20f6040c1fe416183520ce4238816109c602dc33244e38bce192c3a28aab208d132e27187eb09951fce36e871b0b0229123f0c4db09ae2d623c3ce3b1e0605dc79d43fd8006179c3c3433983520ce41fe87e08f0f109428b82fc87fb157400185e70bb21e1c1b883fc8fd706e489c47e790860b6a3f2c4ef22ed1c4e19587128fc30ce43eec5f10f730bac556478780061e540968516867306a4001864b093637ac1b88339020e06a43dc833921c214ec72f864b07ae26c43c3832b22690ce62f381a91cbe0f5c3c3832b0fb61a6419c8f4e8fb7192c24d838303c637aa3eccb1709b22c623e8c10102891f2e1d780010c411efe5d384d9172907de09682df000205260fb8a290291070e6de899482c3192c24d83831bd629340f1406182c2070c03082268f73448c2c186bf0bce0dec234892d00061ee41ec80010e02419a3dcd1230bce24b46b180030f2a13bc891858308d2358c1bd812d027e009c69480450f4300ac20c479f9bf6098a3cac6cd0f291e6607b88388f2b1afc45b4047808e00ec1ec478d80020f523c0c31901f646623b4d0610d2300640f343398e8e1a4419c466588e2179c2f1878d0ade112c2b241a9835210562fb85f1183507ce11b82ba835306a433f81f30d2242d43c041f38cfe06a400181f30cfe10540d445d3842a087c6cf44158bce1be40018475026210520d4c67f0e8e179c3b4832b0f1a199434b873b0bc61da433f85e706561e3433287470d2e19342e986f90eae15140d4424989ee09223b4c7690cfd1e4e19583368f1b1d1c001839706751e2e87e87748f0f000c05c4781800607cc231874700060e5c19c4779937e28b403d8b768bb702ac89945d38c86198434b41f3865611d20ddc1f3037510567a884150bb507360e683d288eb118c23a80b8842f0bac55341a98cca0e8c0d482170bb506a633281a8891b0e7c24685d2823304645ce4415876a1052389c13105b115963a2873b0aca1a5a1c3c11d0e250dce29a82e3061a0b1c1b9861085c714d4242834d0c220e1c17147778eca052a3b0c52b12b91d5e1d286fb026a13bc0e78d7b18ba329466385da8e9f0d542b8416f81ca05ba3a5c29f064e357c726467f8bee19fa395c10f1b991c8e320902c8e27042401347118b3237a2380c2a11f991bce28085d68d2b1be42ee8e630d070e8c3374681825a009a33fc5f918490ac623d80fb0562125233cd1830a5626ca331c4890af9138627091b48cbb024429c81928baf2fdc2eb887e8c9f0bbc832462b906631e230fc1b509a118760d8819085df05ac7018867103d05ee0bd82ee82b305ec0ac439182f60e4211ec17b04790a060bd828080fb05ec03e461982f646a2308c17b213918160bd8de08c0305ec8d845d982f645b22ebc17b0e5517560bd8f2e8ba305ec4c445cd82f6387a2e2c17b0fb516ee0bd8da28b5f05ec6be45a982f628222bec17b143115ee0bd883a8ab305ec479455582f6204a2a5c17b0b5d145e0bd87ca8a1b05ec87d450b82f6414227cc17b0cc5133e0bd90ec84ef05ec13b44b182f62e5a083c17b020d12ae0bd874e88d705ec54c445982f62922229c17b152511060bd846a886b05ec28b442d82f63b12212c17b18a5058e0bd8162883705ec20d408782f6021a200c17b0e210f9e0bd874a818f05ec063439782f641a21cac17b099d0e4e0bd903e86bf05ec82040b982f602e21aac17b2045009e0bd8026869b05ec810434780ba1ed21a1c47b09ae2e020d3c52906c6069c35286a7119632520c0d04f1a3d05f629c90cc82f314fc0be880510361fec0bc872282fb05f40c085a88683200423f8c84867f1efc877432d8caa0244132432588f6421218fc0f710390c1e368805d82f60172180c373222105d606f80cb033605d43c242f989621ae216bc7451c9d05ee379817a85a708b419742cf8d461aac3b042cb88f64662162c1dd0ca6230213ac6470a621faa112c6cf233d05ee45a8225123e05ec63a84d304ea41ec632906b01ee24f448488ff125e27f466d88d4836706cc15c4275919a0ba449e42718426081c7a3426d862a0c02134c65106bd099e14582338e920cea112c50118e905c610c8170841f074462841c58d9e32ea0d9c6cf058906ae048865504cd069e31e882682f713ec08a8d8c8237046c57b8f7a82e308046d64153840236720a8c2c1057e39fa095d1d11ee904a631786590d050496290904481eb15ec2be40dd8a5e468a068c313062a253a067c6cd0d8627fc2f040cd89f6029608a907b20ea363446188690d9e0292059c9e5063625a2052d07f21da0dbc16740a381e6064204fc60906fe13e418f87370e72217a04ec6bf0d8213e43e8407d8dba1c7469d406f89f62f1a02dc50d142a135c505400f801e22ea02bc6790d023f22007cdf702fe05d46f24009a2122a7a003c52f091900160c780132119000601f878f00ae001c002812100fa109403281cd07960ee400480a3014a210c4ff85b10b9a17fc30185c50b960af40f381e90206043411980010166003c038825b04ae1dfc26787e707fe0cf40d3805b00de12ac457839280df01bc7dd82751f2d01be134826f1f49016e052809f00b601bc7da82691f41016e3ee90d320ba1fd41128f0708b1003e01f878f00fa07341dc8009108627fc2e685c50b96) (ReplayFast.packedGroup 6 0x41e08381168387070c26d84d913210f4e1e9831513e50f4e4ba8313128d0e3618a8944870f0d3c025c04b071903a63f7838106de0e1c1a69142814b1fcc05280e910a61f720b0ca7f06222c6a074c5e70fe602948b0888a814b222c3f980a50aee03a41e9831b02c22242074c7f3014a15dc02685ed0e0617e40b080e9050e419431a8e0280af015c33d40a38e761cc43688a2901450d0e087853703210ce61a682a281d303a44be8313129903a618a831b13ed02962fc804d0aee0ba4449804d0aee0ba443d8339014a03a41a14339821a179c435827b019e1c0c1d2803f008a3d6a0b0c5e7021a21ac13d82c5053a07841fe87370e760cec882819681d3033444540a59116029407481150fe103a628085770dfe1d243ef885f0bae0cec0b088cb22a209f42bb804d0bce1b4c16280e90ae2224419c828b205a02ac0e882d2814b222c4688501014a235a468c04d0aee179c3a488d091af14042bb86ff0bae232c8a848d18a021f7c19d88c9058a424a466c1b9065d17c612d89488ae317c45bd40e98aee179c466857101d2077449648cd9ac6458450048cb809a15dc44583430a02000c2f387df1196052c464813306aa139a465c0030bce018c381828720c20004465839f0729232e2ef8f8308ba15ba464ccd1036a052a1a1c5f906851c0e00185e711750d0e3f985e7009a21d41a145ed83c20f821a1c04d0aee2e4444587f31ac6179c8b08a010bda1b4c0b083e9119245746b185770bce4584500804d00061c0c1a181e1117523261748ae49177033c1cf846a912317e4448487d8a0220c242fc74900f11fae3f589430626254a2f9c5f310be2b4a2f9c4db09b22b3a2f6c577130617b443e8d630be619e22f6c87d0bda22d645a85230a5626d245acb9f0a4e2662296c52d12ae14a44aa452d8a5614b4533488b8bf2222a459c45d01fd22be07d91a6915722a44f1831b12cd22a618c831712a1226626d84d7150d224e1758a4e912317c44e0487b809a21ea445c577009a221e175910690ff265c8d389a490fb21f44cd8527174521f6291852b136d21ee2f88b028c672d743198be090eb27fc3cf486d829a038c0a5486986fe2d8a186c4fb061a13ec8ca8610900b20148d38bca90c3136c26c8b8e90bf135c57047bf8f7e136c4594859876a00042ef48538bce0b122bbca4d0aed036e03280da909337446f38df91d7504665e68118904b1b3414e8511884a209223ec47d0a2120ee2b7918705ad209e77c8a7c8aef15dc20a88270fb9193e14d864e90670c6c4fd48278c96000c2f388c103c20ff401284ce903f0bac525481b860a06c44308286885f10bc4364297852e29ec2948a6a902f2be426d8adc822f418413d811708d5204e0dc81b50991149629285270a5a2b0a3fbc7f7133e14a44c747f78a5614b45ab46058c0a2b4c293896c8aef1fcc2fd8371070615dc00184ce8feb1d1c19d47f385d201342fb8afe8fd70c6c18a89d08a4b25ac292896e8fb71c5458445778fb615da3d0c7a1158214b44b647a18a5614a44b5479f8dee34ba33cd1830cf22e722bbc2e9009a15da023cccf008d15de2fb857687771e7c13041a983520eea3ccc3df1c5d1d864e68b468e8b40d41974703a25a0d74116827b0f321c6438a8b3e8d2b14ac3c04683991e2a42332c6ab09250ac618c82b08c6b0ca442446058a563c721bac375231103a62f880e88c0346dc55845dd96a218e45da45b1808a01240cb44e38ec2255c2938a7a81d3138c07445718be20b7a2b6c6cd116d0b7e16f8c290c662dea19fc33f07d1138e317863b145d0eee4ed831306362974009895e85bf18bc31c8b7883530c5c188831913ea004c4a541618e2a30da030c00102760b7a026c061000614041dd804d09c606a2026c1610bf217c407980610006013428083ba809b06a42f3804d18f90eee39d8737075708cc0fbc3370ad60f9c2b8404d80c2140400181a909360dc402684530afe1be436e85e70c0a1c0c0fb4145a25a0eac1dd8c7d0e761cdc8968cd90ae205142b643ab98fa1cec39b912d19b215c42b583ab23350f4e2fc83398be228c2179c6530c090b9e055828a80c301840b085f90be230c20a4c4410f420f4a079c2eb155103a66148635146101860b081a901d201841bf85e705e613ec1ec406182c206a407482e70292000c19c838306e2114c1ae8d630afe1be436e85e700c20f0c3e5834519b2313c3ba90930c5a1cc439d82390076009c2a5916b17f603cc53790d108f241940c885f912c62ccc50741498bf22e42030c00303520ce41c183710afe1be436e8027025a05240d483390706000c1b8816101d20b9c2a28027025a16c415e83ad00c21be40d4857f0dba0ce41c183710006009c514843b825a346a19cc16103520ce4179c5e70afe0bcc11d86f90002188434185dc867306a42f3857f0476058434a81a90bce15fc17e873706720b4419b433981d2179c1e981a90afe0bf432982f300060e7c2ec916302850b9e2bf86f90006179c1d28621039a10943f9919b102d07360e682f2828b0eb48cd40e9835215fc37c81610dba000c2f3843b0672194c17e83bf1ac618141738601077611dc65b8621220603a40a243398bce06a421d81611ac60ce439b8664887710ec21f8cb68ccb2bb419d43398afe000c2f38c7d05fa0e0c1b885d903c505862f3833902c2)) (q (ReplayFast.packedGroup 6 0x277e4f389ec828b17fc0a2468387060dc413b45519bd61542204c8550ffa2a3c53384090d05248e3298517011640e223ecb89177a248c61b847d18011a661bf887c8d071a0c53f45518c0e1a647a7843f0ce5102642d875f10aa154420446419556277c3208a7094af0ba441282eb14a520ee6f5864b0e8e11c4303883a8a3f0f141e0814d10da147a4f3c63b0c72279a4acca5912b1255e4ab904514ad299e5338c8f14d12ae627d823c955718e431d89d293fb0f2c0db46658cca0fda204c40906b20f6c32b87e2930342644be482588d6209243ec5ff225920963ba822d232e0a74328837b18cd0a7614e80cd05d219842fb8acd15ba20940d38af8906721f4419898092a3179c66c80a490fb0c4c18a8950904b1f7c41288cd1ee520963a488d08cc30ba457f43e78a32260c43e874904661f7c28083e685af190c330860305ad0a7683086cd053a10941788737104a2342183c71b060d24ce38d89fc91f302ac89848eb86c623e233dc003126623ac33d88fa93fb19142c089fc89fb1b9c27e4a0980222872478c95d141246643d886e711e110862208420920b24148d388fa8b87170c62e4aa98c0e2d8a54ccb1307be2cb2549c1571bc92a462fa89ca824700840914a8788d20f42404c4e5101129f6429881c94c32dd45f983df183d0bbe14d830f21160bba41ccb31163a1354592432598862e946028c0d17a620e41924a5d981217bc6084a158bea2ffa376cba90bea2eea36bca15183d1a8641a83f70dae1a845db88e10b5917c6435810d04f60a7419d8337238e170602285f088db1bb40f685eb0b8233aa025c04b08da0ae21c6cb7b0c7a305a059c0b306260e32524ca4915f927b64f686411591296e5a285f51669149617485248ec71b4c3b141d583aa1ea22b8c47b09aa15c2527cad512da1f3c56d4a4b88821062524c63d0c6e2b22522cafb15c62b5457e91e1158928f63be8ece946300ac1e74a2f979e2e8250ecbe3181a13545db45f385d217ca288c5170a2128662f789fa942b17ac6154a058bce08ec05249f593ea281431c8a3c931f2dac5b2901f16b920e65d2836316d91a1e1f988390ebe2eec4c78686941f34243188d22941735d446a4a09920e23f44ae82ca93fb27cc178428f851e0fa24cfc99f183d27ee5ee8bb109aa30224ceca1116aa01ec4ce49f78aea268a4fac6410c762e1a4f9c34f191527968c782d8932f01744cb802692d7414c4b549db86da10624e8c7190d562c544d18b1e939b1b9c3728bd690b3112c88a441790b2105a4dbcab909ae2aea3ecc7d909ae136c59049b58cc2161472a49b38e2e300a4d8d065211e380a4d2c64d08d20de47dc49a386c635dc74449a18a52418a4a1c943147a18dc51541b7836e33424cfcb35045228aa1a9c35320b244f21f5c3eb0899266e8a28c12933323744a28659200523865db88e11639239e36788e6932f08dc3ac4995977a34cc5dc4945928a302a4c8c71715e5263e5d28bbb08a22d52123c247181d26261a8839b2229261631b863d170d25f68bf8260838b13dc08a81c492eb227c11488de92df0d3407441c5838a0a1a3d4c6d50f5125ae6b790551972245c1b18bac92d32dac26d8b5292bf45545fa495d91ea23f448e84d5120d254e563890e929b08dc190461f8d861b3c0dc861e9297461480d475987de1d624a4c39d07a91e361cf834f0f1a17824a3c719166d25165fc853f17bd250e31d863f184519f660a8c030a7e2faa068c0d120be25fa008c0110cf91d9e3b382071091185e80486171f5924f6056828a8f0b037c3c246639982198c013457b98be4452214c4330852370a0d9c57b036524de163873b05e10b4e3ba82d2925f18d4327492b9b92081c7c8491f83f636c2190c9030641243e15d86711206162482c42bb86420aec03b805c921b1d0c19d4909913621da474c0bf217100461008207002119f633e821911d124064808201040e36ea480cdaf04323daa47fc8c9066d185e30b901c87cf0f9c2b543d387a60fa2479c2190426081c7a241878dae061a008c0111b7e185c6db48e99ec631147b4467da32236aa02bc057203a3f1c33e901091bb237460948e78d9a0d6a470c2291421237667d8c00908f211c34448d788f614ac38c83152331234619d833705ce0cba2fcc5f90f61232e37384d90f61226656e852b12e5224e1b1896a8d3f215442b88230d3d10de27d837f05e21b2c164426f88a218e41ac917319ea1a2421b826f0342428a448c07500e2099243ac5ff10e911665d584d717b106ce69281b307161162447cb4f09b22d2a445c6510a02358c1bd91a508ce3414015912107a121ee44c8a7709b229ea235c1dd189631b48308371070611aa434c38505c62af242cc02b07a1214e187908b1c051f262808146885b1f241c9842c8fe71094510450d8c0e24b20cac1dd06fe143208dc46b20c1041e08d819506ee041a315c62b0355143662a850d14421b3449547f1879621620d3c4db034d10b63e4842c81ff17fc07f47dd8c0e21a23cfc5ff0f3d09263a4824884eb1c6c13a409d8c1202723e4c58306e90ade36982b68f830b3452d45a78e32169a38ac7150f91173637b85cc8b7716ec0f4469f8daa3e0233dc63d16e117e634f8e748bdb148c6da45d184de223a2e2c0750ba115de71187c08ae314a489d450d9896171208bd1010a19) (q (ReplayFast.packedGroup 6 0xb4e3698d310d3e2ad2146c7b116561aa415789d083031dfc3cb83d081d318fc31e89d2808700143ca867f0086033428d404380860014074818120c208b43ef85010d861b3419788c913fe06e42b483b5079617820c0c28d05d60f8c52191130302135c52340e98086146c830822d0fbe0e9430f832e80871e543a480050dfe1b4c306851b03ea418413d822d053a1b3c36680f7118603a411987df0a020f9c13e82d321f207dc0dc81b50e762cbc2b490db008615ec227879b0fba1fac3448845107e21043fe8857146e1fcc69a887f09ae0c5459147f385d226dc527831511251fae394863705d229123eec2e916191f561748a488d3f215429686370d3e255c1b187808f972a8c31c8a6c8f373de40fd8f588f2b29343acc51b053b465c116829c8a370bac28d472185d622e22f8d12b0be111b62ba846c8b7f17ac2df42cf8e420b3a2c4c60313690c062c48758813f1214180409d813a027a0bcc71702f112361d2848c8997120c26546318c722bba2eac5d50c1d169e2ff88b28a570c542d343dd8c620f72158c3c50f95068e29582b080d7068c035424ba21a092a319c63314e11e064aa904514a91d8631e91b28e0727644e981a713a91a9e13f87228d3b303c0d38bb88d0718f431b8b88824b2ff44e481251685177636f85dc8087010c81c46659086183472546339536069c53f460184f6418408887028bbb1c6c32488648aa313ec534449389061bec09a860f20fe22dc239c39d08a511be5128a07034e284a16fc27f237d063e3a3884e82c3259c03d8a7481b711cc06d41598d7e1c0428b403b8076063a0a2c48309ca04d41bf856d126d010e021898081531b4c05488550e0a1a8c89440a98ffa1992051c2eb1519020634980810569001652b80a9000a15fc43e83e119461be439d80a300e61e6a051c3710dba114c0518424800b001488b80a8800b295c05486f3000a05644128951028a194c2378327092609f42a882df06ba1efc1d88a6f0e0a215442d87fd0ebe058216fc65305e2210c35f8701207201c44914161876234e416f87b102c2323c63b8bca8aa313bc37d813521e615b41d6449394ae11bc193814502b220ea237ca5701521bcc29787bf14ae051432980a90666296419b8eb908de14bc1d889510e0a215442d87fd0ebe25440ac827d015200143798a6f1a720ec439c882506ba0b7c3d88161093203dc0c881ad1a3505864ca868502c10b7e39485dd05be31dc31989ef0c5e2d6a237c6530d0629620a2c00514ae02a43798159104a25440a284ef0df604d4879856d00ca10de1d682db851602820a2c3b10f7e004c69c8a0114de299c3d840058152295c37981590c96181c4c3855107ae2aa435388430f2a1afc580832b0e020014089c13b1b4102a652b8159028a02a443e837f1306328c316835d05b60c9c69c88250afe17fc62787a7092637ac3df813501fe0e947c18cec815318043ee8a5705b60cac193814502b220944a888a90152194c1d88d390da628043d387f310aa1c144f683f5101611bc082811317be1364605411385d62ac44f18bd114c904163b0899a815313ec84887dd06fe1b7421b82f10226041436686bf0b0615b428b905906a604ec0548c928c03295c16d869d104a0ecc1d8833104fa05140ac832712a21e043df89831a721c1442d875f0c021f543d847818c96181c29d87ea8d3b295c0a2869d104a0ecc3df469d94ae0b6c34e8327028a056441289510f0220ee329909904c11e064c183271a7228043d387810f611a7632587470c0e2aa434e8843077e07e216dca5705b60dfc43e90e314b11fce69c86d313da20ea3f3c7e714410b6e16d90e319450b6e52b814505b614bc3df449392a2209424943ad85e20f141a242db94ae05643f982db0afe37ac43e8ca30dca0eb462091d7127a19ba3f9ca57028a260c0ac882512a20b6c2bf887d0bfe328c627835d1ad618b486c87a709250b6e0a28a570d4e260c0ac882512a21b4c199827d05b634e429783b10e0a215442d875f0c020fdc3eac96112f2258c8df87d50d090b6e8c9893110860b6c16c812d0fe608e241dca010f4e0fda297c843147d051652b87df065605142978a0313cd051652b8145104a0ecc3f7c2eb239913ce388828a828b295c0a2852f140613cc19589e689e705141bf87ef0d962884279852f0fba1d2441d82e7178a1d3a41dc14506fe1fbc3658c4105e11b9651083c1189d05160a28653194608cc142827d02b2295c41289510fbe0c9c372878187660ec2372c7f71a72180438287b110b625844b1875f0d0a196488e831516791a9e3f38986828b056452b882512a21f7c19387a71a7220ec50087f70f621a9c37186e5028a2ecc5568781138915de29b90b5021e15dc0c84a69821e45d4395460185d61802533c013085d29663f382f089271b4c1fc87b109461a9c249866385d62a0a268c663004e1b3c1d384d093db0bac84d49e7a092357412448a98906139437d813522711fae36e83450d8a1cf23cac79506891e9e45487ea82b323dc1bf8158852f0bac14b415993ce056426988f72302336452b83c50fa21092204ce4d1086355416c41598c8a23dc2c08cd90c0e328c38d83832302295c1b884530dba05643d3835d104a25441d8870505d61022320c2eb0c811e9e47b837f0c8a1c6c36e87a713cf23dc66c88250a3d) (ReplayFast.packedGroup 6 0x17e22c8c3ef0602095c12981270ef505e6155858b0dfe18346748d83114616440bc8619110905e62c58ce903a21be4026860502f1138e17584e28b970bac550417985de05e431b88c50e0a2154406810482f31e4417786d5165625e44d3890b1506259c0bc8a948b23228c6c18611118d0aae2c8830705550fd64698332860f420430e42ff8116042c03191c902850aae2c881d10b161bfc306804d13061874155882d1ca21c2c157c8f5041d0aae2c8861d20f6040c37f81db130607442c5860d0df20134299860505fe0aac3168649041f083c59542ab8b161bfc30681d10b2218740ed86f920f6040c299860505fe0aac1578b728557162c37f860d03a2164430e81db0df241ec08185330c0a0bfc4c1804d16560abc107c2ab041d0abe37081db0df20a6483d81030b521c6c1838391055e1e2412985cb19ae04ec09e890085ff1b8437c829920f6040c2d48983009a1b542f087d903860c546b783f50f5217e43e286b10e3619241838391055e1e2411185cb05fe0c7451c461d809a0bac296418b8e5643941e2818b068516462c580cd11461642302ce4d1a7a05aa2cbc0cd1b06184427d859703d116462c580cd1b06184427d85910b2f018c0a645918b1603340f4449185d62ac2157d1710612199c5c642ab86ce1b9c4d340b7816e19ca146c3b10e0a2154411828d0556245c0d342a98ffa18dc393871f0e5218142ba82a90b220abc24c42a98ffa1ef441186d50b2e35441548491109518165ed89c1115e2eba1c6c58b0b2e166c2ba8637071917761a6830c8a67434411a8b2e82b714cc0ad431f8a720c7a15ac85905690c7e04685dd063d17de8128a7914f517ce302851b0166162c51d85f70be5181628d858b0bda02ca2fcc861145d17de28d80b3021a44ac2f889110e72096c199861d065d17ce2f881e70e7216c22f6c10d1476023444281e68b330fa486387a888df11bc29683170b3117760b381010321175629c8c910326159e0808b9a8aa7191c1f6843f10e514961cf8988874718341d183d089c306b40c9441587820f1c63c43418d7a1f0a18fcc99004d0236085808c85df0bac43d42d78e320c441fb420f8d3a2e120d3c1a716fd02ce2fb80b2816b40c462d40b38166217c05a82e905ad02d6174851b016a207407b822d03a20334059885f0b162be456e8af3092e46f41a08b08816b0ba428d80cd0166217c4b98abf0c0a2b7418a8719016a2934586863721be083c2fc40b58a36033456e80b310be2be44f880b50c7e17b216bcaf9102e13643848ae683ff1b5431f81d9205d07561ca827a816b1a9435186e913e22be44b982d70c7e149c0ea40b38b1602d42fb851b019a02cc174852515f1069e60581a7176502ce05980b585d22b32059c0b30cfe02d405240b385d2146c3a4804303a207fc3ed831f082a02cc0ed8973119e0c5426787df0a0208cc55f802504a607dc14d832920dd02ce49780b283ff146c02181ff05de25cc18a8233157e094c14d8a7c83ff146c18f863d008607440ff85dd132241541b18adc863f03343d041ff8086146c0ff81d10da6033427086a90e321aac56e89a3063e2afa270c63d20aa0d8c56d89e90d4e25b224bc81d22de0a6c42942d792e60c6c4f841ff8a36010c16b81d103fe1f6c20a8a4d10ce02cc14d863520ca454c2f144158c7a35bc82a8363019a2b6216bc5190bc507fe370871b0c863d8416b81ff0a322644526841505df0bbc05944158c7a1ea482a857506c62b5a177d16f05dd0f7627584c91bd204cc05c41138baa1382074c363092d02d616b84148087001405a87750086085a05ac043000a1982021c1130eea010c1758a74808703a4089804d0eea02d4394804305d622ac2a98567064e0a7c11a8ab1156a1fb454686e709b20f74382820d10b61d7c8df4567822602d43ba82eb12f6044c3ba82eb12cd03a60898775016a293445540b582261dd41758a750086044c3ba89ed01d20bac05a861f009a159c46585f323762a322f9c04d1196069c1d98a768acf010c08985538eea2e4a074c1130eea00140b082eb149a03a214ec2eb14d5044e002851b053a293433f851b02260ba456680cd0a4b069c56e411380860ba457c40b58086001405a81130eea29340b089ed17260bac2928719155e08d45324525809a232c29684cb151913362ba85530ace35e448b416185d60582089c0430a4a02d400286ff0a3609ec0fa8a4d22a21834266811319ee07ec6894113845a230c83086c30d9e44643d884d3019a044c1ca44cd8c6e1f52089c5f3073a044c26644cb826a1bec265852e8c1f453c59540b580861d643ba82eb13da2a7c026861f016a136402680b501d21b4c1f485530e061c5c2aac60f090604d41ce907f115202bc19585548e2f275c6758a888e07209c6758702816b03a488d80b50c3e1ec234fc2eb152d187e38b8a948bc318f431b89688b332cac0ec846e8a5b2a7c54181a714e905863b087ca8087010c0b08249209210f41f1854d015e106a27bcd31156a259c53287cf10a90f8e27b91b909c105860b080430eea001417583e2816b02d459543e3954e0b4e1d98749183a01343b082d312b21b9c8e6852d0da61c1442a8957209e1e02169c3b30e92307402691cd05a5058606e82eb00861dd40028aa700861dd41d98a4d0a023dcc2cc809913c647348a781611c19))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c4988e4d183a004c0b2891b066609dc3a3831f13d60fbc2ac841c816b0bac2fb409f8046017662b855080972a7c5468a650e32232a019c63f124100b637d85a909a1008e01680b100ee008c0108075016a00cc3ba81d120f6012407b8299024601342c59081038a2934119885f04fa027c025870d0576017487587250fe21bc202ec58b093e02c405788ef0106113c02e8689107e208c64288eb0b35017647288fb102219ea016c0b500661dd483d804905321b84091804d020617640aa805d0a621404233836d01e600b202ec04d024600cc83d877502aa17640819081034e02d40e8804905321b8436a858b149a1d243ef823307ce140460e832b04fa0a0c04f825301e60d5405c805d076214cc2b7844716e614f41e7835d071a208423f88231016216c41f847d0e0a25ac6a389a709ae2652079c6f90b520e7c3c680f31cc5069e05a80330eea41ec024896e82c31be43c6410597f20f244e240b580661dd40e8907b0246420408a8a4d035602d432a864904b224c40d38160816b048c01987750356293483d8103022a42040e88049016a01d403b80af01621c3415d810483571d5c87541a79306162c24f804d055d02d60198123149a41ec081811521021dd40e88049009a055405a8253126201740b085e110861c4c0824161a10201342c583e716e60c0c107405d8e3601744878391061102d60268123006641ec3ba81550bb2293408a908103a242d405a8125020b162c1b38104824b0db418083ef04ae292a05ad0b5009a048c019907b0eea05545268115210207442c580b516e604160268e031c9a049205ac033210241ec08a83e7009a048c3ba81550bb2293408181d100920a64370871b046a01742928545016a1be4731878d0002134c09e86831656269c5458219150a3f2a05ac23520f60454840877503a201343df83b10e0a215440681a7016a04120aac10300920a6437090eb1a8216bc2be80f38002057a04fc65504ba010a033c07500e2098a019c03300ce027c3798042813f217c019406780661d2419b832b04663074526858b1146096c20d885f0f060bac1694033824603cc3ab8161013e03cc12f82ef0356181409181730df20904026828d0caa14e41968091011a2214019813d052e055416e839f06da239c14f8066852f0c9c2ea40339e7a35b47ae8d691c7a1c3c0198f4d1fa90a3612f82aa8357027c0b0825f03560aaa12fc60501171cac045833882c3162c04f8161011a07a20b0c58b060e1cac087808b143d027e07981230eae03cc526809f09ed055637c84530d020b7204fc4fb02aa010c32a88c7013e224430841558b16228c2cb40f382aa048c2c580f30df604d42778161076643cc0a3852f0656097c19886050a121f9481e84ef026a1bec1d087e51af61aec36386cf087a0e1c1e7425f826a13bc879852f0656019437d825f01721f944218cd682c3228c17140f382aa2934026858b05de0aa41c083b10e0a21544118161051a03cc2ba82970caa14e4048889110861c4c285844108421f341ae83ed0b96164a14bc2eb0c650a360b0827d009a0ec40aa82ef0e0a216c3af86370d12113c30e8885011a18ac3e68101096105860aa82ef149a01342c5833303560c9c14b8161051a14b21c0c155149a0e0413e841f090f0bac55a441f809a0ec4177870510b61d7c5268d470f7219642488235083d0e061548a4d0dfe162c33242a98b1633a46c188a305520e0442182530e2624c428582ff20b10e062c5833b0e7216c40f442a9809a0ec40aa82ef0e0a21544118a4d03a20e04079891707622ef41548ab48703013405a854882ab132c09183810aee1794021872b21ca043c1518d1b06860954243813102a9179627d86df0caa231c29a908706f2027c363861b0e1e04ec652457789f6097c2bb8373008515de19983270aed153627d83728703162c6c184fb0246153430d838103d115362c5806303d1152645a90df1a7e2ab2016ca3100590df600090f282f31c04013412382f2048c09a84eb06fa1dd46a080010295151e2758135039e0e9435d817b00c6052a091c179009a1bfc2c5837d0dc20a6483d877501ee04540e8874904661edc3ef827d00f2183419586f9074602c4385812311ca153444180830e66113c36885730a8e20a441184a3107e1a2448243a38f6e183437c87df065614043a48079046641ec081811502221dd414c86e10bb216a40fb850b06aa0e7c399856f070e112c1d180010bc90df60bc86ff0b161d241198285066e0cac42f86f30a02010c6748d831146106c28583550a3e419c1d142e3826a360c6ea818b88a62bc20bcca4d0b161bfc3068179074a13bc09a8d7b22b6122c2448ca51026062c171865511220a04220806306fa0f42171c043064e0bfc82c8cc28317375482c854882f305e43ba858b0dfe05e40c582e30caa183427b8539012210548d08891011a052c436813108420db401344f78df21d2c026841f89c60bbc17584f685c7195427d853506f2421c20f82e28c0b01cc03a8071187e09920c5c179008642040c5861c85570c1c021418b89f6062a0bcc58b0dfe183402681d1055605e484080cd0bc220b4728870b0249178683d8103019a42040e886f9009a162c1ca836d0c0a164409283678c6e46aa092c79106062cac36a89a70dce0d9c382812510a90c0e3ec81c30606) (ReplayFast.packedGroup 6 0x41b44d980390bce162c0459079011a29343a3833b0f260a241cb81a30bd61d5c36b8a331676244c18141a38bce118c0f9408b808e008c83689b30072162c0458a4d14b6068c376831103ae17d46088be71d96148c23d89a1170e221407b84f10b1a0b2a0d1c2a3071a0d0a045c02320da00e402389b30bea068c3a3833514822d240458913060e0c0c61c41f38c8613e434b41a3804641b461d4047835600e4836858b008e0234526802320da00e4023858b011a097c8ed85e70daa068c3fc8555124a0fec25c84c10a0e17ac3ab86d703e628cc1278b3a83470c1c24983b2811b179c3ab9150808f008c836825f0072068c0238a4d042a162c5078a9123b61b5429383f9095a2a442c58a5b142a41f42fa8be6808f068c011906d04be476c01c858b03ca07fc0238a231662023460641ff8b161fe437786d5124a0fec1f484b90982141c3ff81ff129e25fc8ce89c683ff07fc58e8a11049e2eda0ffc0fb1aa243bc41c4047804641b48ed8047129e25fc4e3808d843608a485d81fe808f008c83680470b161fe437791db0daa149c1fc84ad23b61b542a2867d1482086c2e98723224226940464047808e08520d1c03920da008c1898a4d034608562fa8c10834741b401c858b00460c4c5268a5b05222a4412f91db0daa149c18486ed01f6068c1fd84c1042a43ba0d1c6370b1e2f9c76581a28613162c52691510b0a192436a8a150cfa055c2a6898507f21ecc25682230a2a0f6c184431384be162c0f283130bea17ac608830718110c4e0238307011507ce2f589c2808f1bbc8ed85e70daa162c52d89431522149c1fd83f9098212b487780f701f61bb427d88c71482151433e808d008e01ec707408b8bd630ca01cd06d00462adc01c874720da008c045833b0f26293460e89b305120e5c3778259066a07cc489831283e7162c32184f903e60fb421c891323821a5c3d490550aea180c6534335949a0172045c03920da008c526808a862735bc61c408b982a0e0437787470116249413b90a912620c9c1b98223066a09f40ff8a4084ef24941c086ef23b609dc189863f14810c4e6b7809f0f5215d412a8589138e03ec5db42778dde09dc31f894f13f2285c508829106dd09de49283810dde027c3d483a10aea0c1c12acbb101f6270a045c747183a00ce8ed83810dde162c0f290bb148218fc01987a90c0615d46194039804641b455b8039062605cc120906d0046162c045871d053e42a44988327183a1514199867d0e6a1ce41298255032e042c13b81d71eaa3d7c7878e0f0c1a067c3a686f9006a0d3c7ab408ba0da008c1b380390626022c8368023122600e4189808b004641b41e4831116910f26011906d1366075c82a809f01ee22140d3438da052388a189d06d00460d9c189802320da00e419c838d215208d40eb8d45074324943d48d6f0d5e271c50e8695176d0e4607d82ca871b41b4011831300720ce44e78387a0da008c492825f03ae027c07d8bbe8627008c836803906720d9c85d831286cf18dc61d4339a3b608d487b4313a0da008c0eb8d450daa027c3d4905501ee1abc1ae89cf03560a86404867d02472d242958c0280730c4c091906d06720a84011906d13661bbc2c58943057a0d9c4898b2902e61b541f987a920aa00e42ba8c3b03df20fc3d5827f224a1a24128865b0eba1dcc0f7822086cf41b40118a408673048c19c432d93f20cb438c809e8673008c8368381124a1bbc19c90a912620dcc1118366870332fc86143678dde162c4a1836714810dce3568c1517d62efc4e7836f89aa068a1b3c6d5013e0fcc693803922490ce649286ef0b16250c36a825923b6027c6b783f30f5200e42b9832d1a4e449419c8d1d11c10ce649283f30ebe00e4892827f0672088c3428657135646b2196ca1101f6253a091c02320da2adc0918931064e06ac39589eb066506ae19384090df21d2a091c05d004641b412c86ef0b16250c36a8a41065a476c27d90bb2376048c3d48b2907f219f429a86af107e12b4046833903562d1219cc27f05be1c8c4dc41ab939614ac5ff403399ee06ac01980f706ba20242a2867d1ebd0cb612c8a410dde162c4a181e50c1a33dc27d90bb0f522ca40918575107e14d46048c2f05be2df2189d06d05c50c1e11b89a8860708a414883170daa229486581fe85c7008c55b42d394de02442ea42af84e2367a0a9c2af11e6054c6cd42af841a07ec1098da68557203c12c42a18046431209bc2a1026d0aa62058262852f0fc41b7913e851b19ac4a542818c8e14941f7835a84bf4774531831912fd096612c89e10626298a12cc317062227e2107c0fb21dd07c623d90370595076654e8a5f150107165f584d5177d069e5c58363177d053e09689e503e102365af8b6d1626263483e8b668047008c046858b002a079c3ba872082470764019814f013d0236011858b011a1dd42ae86910b7503ce3f0888e811b008c2c5808d01e6079442f804281e7008c09181c501e6069a0e7c1cf104d071601181230b16008c04681e50086069c26983728357076404f41a7811a0594011804d1156183a0b2c2eb12b50236379808c82ab036405c846505150236011808d024718fc1b0410f826a0a0204fc6d50b31023604684d30046027c079c2eb153e136c541409f821e16d4534408d813e008c02680b508de183c29c808d085e)) (q (ReplayFast.packedGroup 6 0x44c1d9409b80ba012c04d801d8c0e007204dc04b0152140404d826709e6036a054c04b11160172037c4eb0bae011a02ec04b0e92001c02e84ff0dea2a9451581d30de6217c60e89bd16ea251c3538c230c06007202ec04b0e92079400382ad154a28ac0e986f310be140460e89bd01362dd459a807b00ba3dcc1028a9317e5017630691511c21012e025805d01f213bc07a90a10009012e02e804b00de02d402e804b00de0bbc0268007015234c442a8835042e02dc0ff83b1029207bc55789dd1562195c3d881a90af216b41118931085d02a6175805c80df1d1c19a84fb00de0794021864d08d20de446389a50a6a448485e8a8707b2105c2e4869a809701745c9804b00ba0bac07e404b80ba012c17589e30c76121a025c05d028a0bbc091804d00960bac698885b0ebe278c24388ab085e374c16f80130cae0c7c53a404b85de0134243836105d6012c6988a8d150624c442a88cb0152088c2a18aaf06ba44940e888f6828b0174091804d0a9a445c0d586410f4e0bac025412380ba03e6003821680bb03e402e86fb026a13bc85081c103fe15b44c340f9a0da017409180f9026a13bc85083b321e6051c03280630202145c21b40f9a0da01740918a030e76361424940f586f6358c32886fb026a13bc2b690a105e1026e890809a80bb41b400380f5028a42ec0b9805d188602dc602852301f1051607a906d038230540ff81ef0cae02dc0a490e700de2bd40f9801304b205120f9cab7016e07fc0a490e7070207ca0ffcdeb0bf61e7421241f380de052487b8beb139e2efc26a839083e306ac0a241ef8c96181c3a3869710861c4c23a414987ae181c3a388430e2611d40f940b78c96181c3a384691ac60dec2869123045e1a5c11d86c5049602dc66a814880df192c303806f1f3218420e0d06d0247001c61340f581ea41b485f40f9800e26f402e8ba881eb41b460a906d01ea30ec31d8a4081eb41b40038c2701ea358c0918af518762adc5208beb177e2e2c18b84d508a203e2091c6991b0a1cec8b1880281eb001c8368c2702462bd461d8ab7127e290449d8beb18662efc862827f0dd617bc26a847b136603d2091d117035619f455b8beb139e300c36c84810245051661c8ad1028a30ca0d1c2eb1535059e2c0832082c32f644df8b3720fa2fd20a2c5790e29044e0a284e5214103f60b285f718ae0c2a07cc67d13660b8207ac1f105962ccc42280f901fa114407a40dd8c1231c2019c63b1672374a007c00f03f6212200ac0151779008e1578271123d00564ca8b5706b22e9a003c00720da008c4a04007802a162c01980070b9a43aa003c015006641b42c580dd000e043e2ec85870eea0a64370874904660e8c28081f70e660582003c0dd006600542c586e10eea15743a482330d22219c28081f70b521ccc003854a821704ec16c40dd802a4204019854f20da0a94011858b057a1dd42ae907b0e92210c11987df05da14040818c1d0e2607dc8748ac7103615041aa873b0f461c442b78401057603743db83a322a246147a18e4503823c3206ec55d0e92140411981f70e7630743ba8ac720f6040c3ef871110861c4c1aa856f08020aec066801f2102217c1f380f703a213cc068801d0bce35bc5db8c2b13ee2e0a01cc66b230a3f3a019c033002a293401c4033802a41b401186d50b164204066809f01ba00cc54891510df21d2c50a867d003e14ac52d40dd8eea162c4a18985141e17641b68590813f157408790ea8067008c00a908120da00cc37c874b019a007c33e90810daa021e09189ce806741b400a908100460334492907b01ee1dd40e8855d00660ce404f80dd010e24c419383f481bb00548408235010d027e36a87a907d21abc2ba87ff176227ec24a4087a0da008c0438315139d021e8368023169100e63ba855d0067162c0f34015a0da008c2c5803900e6005401080711162228c0eb8e4d11be00cc5fb8889001e03dc08f90ef049241243dd891507c614f440581570a42144c4834033a0da00e4011809f117e227c31f88b100e6393446f83110e32075c00180b1015e01c40438032813f008c8368039116201cc72688df06221c640eb893901ba18dc00180b1015e01c4039808797da1cac07b80871886027a06ed06d0072008c48e89390c6e22c40398e4d11be0c4438c81d700061b544448527070e027c3d4905701ee1abc1ae82a08067247445f88b100e63934001803304ed026e04d814c807341b40118039156d022e359859a807300e437980390e92022c20d8a4d20da008c60e91db0daa162c12f885f130a20ac1fd84c103ae037452d8a91041e1bb206ec82b130a069c82a408b80721bcc01c906d0046022c06e85e70039037637782ab0e9230748ed858b01ba178c42f801d0a324704301809f0f5215d412a408b807241b42c5808b22a2151c046c4f30465022e01c808b02260eca045c08b20da008c2c589430dde00e415581e50e9230748ed86d5057a140442f89e710560fec1fb809f0f52415419684b901ee349c2ba8147029a1df4890800f03dd022e17390b4803b1d2428084710bc63dcc00e8565066e0a24200404787660f8c1244039a0da0b8c02380390bce41b42c5808b0e3a0a7c8548e4d12620c9c60e816706661cd439c874713d6454439581970df2042c67882dd0b52123409e813b13e60f52045c0470046) (q (ReplayFast.packedGroup 6 0xf041db808910861674048825702ce028c0a18cd701ee0404013854514de03f41ad83b10e0a0f6c42a87fd028a04da051c13d013b06b40c84091864e064c2b38196811f0074005804b066e0ccc39c808f02960244129825b12621382048c04b00161f4400e84250fcd023e1e087e71086096c16c813d032d0226329826111ee102a040c0dd009501ae32a80910a722fc2028c65305fa160c04740418ca602d2005c01d149a002c02883b2805711cc0bd40118b06062a005c04b001617f42bf86f9003a194c36e85ff1946126c17982b10a8a0044514815f044e013433e4011825a050a005c051003a012c32986dd01ba002c012801906e2160c3e383fd05fa0bc40208843016e0484008825304ae0ccc85b82a910f21a3423c808101b601ac177802a80d7273c42482011c4a3c5c0bf8e5a8023014400587c7003a012c32983710b060bf405b804110861c4c178802500320ff419e80dd0dba0904498816900d6059c48185450a76036c008870f04b633346418c6919c6325c0cd80bf0c2a08c2008c0db02422bd400383bb04c602b40328d2b0b72053434684d308f20044015c4fd0145004669c825f005630ec318801080d700740258653001601044218713004a24c40b480510f8e0dc42c182fd016e0bc400c83fd067a037407a8af5000e28e4199827d12a6142c12d89031a720e6c2a280db06b60f6c69b806b07620bbc382885510ba12bc24380df053a035404e813f0112406a06fc63919ea25e41fb40d587621c1442a880d0a8a0a744c7809d08aa02247f3802f1b95022633b8b1505ae1e02035c545230a00ac7f39015080e390a020c01d0096194c00583710b060bc417e80510f8e02dc09881250cd601ac205844101121514020406b866e0ccc39c825b0841010605c839b07d500ae2a2866b230a19f40ae8fe71cce3c2c7d78f93006e037c02981cb06d5002e028804b01ba03d400e800b108600ac18e832700d6023c2f380410446102c47b81df004e04b438086e3016e03dc06a82ef0291035647b81d10672097c06a81d91072197c83b90ee81ab19f457a8c15187618c45c5408f8ca60bf417b86bf03be05e2020c04b003a194c005805101ba03d4015816700d60c9c4218af50082010c0ef8027025a236417e808f01ee02de3aa8142811f0bbc1d8870510b61d7c42a87fd002a469c05140419a72037412f9185186a0fdc41f808f04fa0102047c0dd0ca60eec03280fc80d70074025800b00a20374015865310860af41c18425025a2364047840b0a3e346c6278d0d04a6095c2a2857b0846036c035804d016e286476540b7946a086c1e18fc480d73c247208f3f1f223acc7e580bf04d601aa047c65301ba03d442187010dc604b446c838306ba0c9c190897d1a7207442d18d1b01ee023c13e8113016e013406a411381ea2bd417781d91072097c61a833e81ab03d405b870510aa1ff424c8662816f34e457a825f230a30d4343408f825a236419087010dc603d41dd82a9015a176c03280d5069203f4269804d0e0a036c42a87fd026d01063428c3a8057210c16c812d004e10940ef87e68017014402580dd01ea0074329837b02260cac19388430882023c013812d0e02236466b86e305fa0bc42f3854502da053c07b81230cd6102c04480b900821ce41988269005605540a080b705de20e48c2867d143a002c09440b78cd615141ff80f9016e3c0c7c6901b201e3f14253915f00a617420aac545082e134c07e870510aa1ff405b81378cd62ba4402899481fb19ac2a291850cfa2ba2020c4230cd604b466b8327029e0cac0b685450bce1c043718241026e0ee40a0833b089a096c1ed80fd00820bbc41c91850cfa2874005ceb51ffe3ebc80a822b001501062a280f90082051646e89450b56376207ec54502520bbc07e80411ce63c8479482f91c0904de380812d19ae0c9c0a780f7065605b437183ff01ea0904436833b09a6096c09b814502931c1442a87fd100a198a0a2c66b0a8a461433e8eb51e163e4c6e5876f1c8504de3358545026e0bd470389991c1504de33585451b3226646ca41298cd615148c2867d1e81049e1778a0882470c841298257024e1082089c01d00960dec3f381df004e04b442182d881fb03d407c870510b621743af84af0ac61a7c1758ab10252068a07cc67d051903d6271892480230044607408f8ca6077c1c4808f0169014600e804b00a2425424940b591ee40e2054c843008d027624384910c5e211a028c01d00964254028409b866e0cec195850a80a3026c04e801d0a8a14cc0d5848f0096194c36e8241057a13ec434837f212202a405a830d047a0b2483f87390b0605bc19b833b10860cac346827d0a1645f40a584230736036c7cc83cb00a1036e33e80b785d60022028c66b008202dc028829d03461a7c4bc8639048e45ea028c4d901b6156c7c38efd202a3fd475485bd0336014206dcf2b1e46381c35c8f34816f19ac8c28f41202a390c7858fe702ee137a020ceaf1e7638ec3c38fe30082137205ac6cb1a5a0d32054c37f0b0234b442185dd069a2ae43898739052e142c19d409d82ca42ea04dc09d0095017610b8c268097001c10b81c0808f1bec09b401d809601bc023804b0de6217c02181e5003a0232023c04b0e92011c119879302aa056a023c04b00ba026c02381ff0119026e02e809b0df6) (ReplayFast.packedGroup 6 0x40ec6e780390bde452a01ccf951fd2391480681ed080a2b2a00ac09d0f3a29348c2866b04b6005401c82011f29005610d8014813b009401084ce813717bc5c3407f884e101c03f40918726047a047c751017a1d6a03fc0c3049a01fa045c0070a35022606281c6810f03ec0454031805200c46c3406d80da0692042c1510255020e28b918881031e8c84b9149094a151201dc13b007501f603e91570dde278203ed157145501de1c08cbf12c901be0ee882480d729cc1728aca80c3082410f8da880bb1cdc73e405b92be2f62028c637051d00ce18d8032809b0dec47b85812246358c32891150cd21f8c056845f0aa610640228c8680970ddc1c5807c8057423c0b59064803b0d34164400b88960722003c00b005601dc00180071252012c015801d0eea1af43648061050d012e0af9089037500ae00e829920c200ac280804b06fa3502025c02b003a002c05880af000e24a4625808d08e2020a015c01d001602c4015804b102a04d427783a519861322025c02b003a41ec07b80cd20da4204005882d0532000c00389292302312c4bb8d6311b611e444b8983106623c2015c01d20f603dc066906d2102002c416800721d624a48c08c4b00561d1c3258881088900ae46d895d00062234037895d120e23f449280d10595007e4ba8934803b002c04080118e422502005c011013e002a008c00b0aba41ec0818011149a14443c5401180161574008907b020616a43ba86f9003a17fc212839304760e7c31091d708ba073200ec00b20f6033484080f700223134003801d184e19e408c81ab1756007c5e18494803f1fec4058161180d0076626810f011900460059081002100561048f7080230074005804b00220784047800b003e0ec402686d300d60074025801103a203dc015805100b6191411c87f7126234e4046801480b70144005801f07620134369806b003a012c00881d101ee00ac1f38085011a017469c8015802a2e44079805b0d4e070a02ec2990111005650088330e0a216c3af87b1059e005200fc06b0016004400f802b00a220ac04889f5010e1cdc3228337064e0344046805c810f0244035800b002200ac00f8051003a012c0f08299010a040c1fe808d011203440434091803a002c025801103c2023e081851080bb4614335802b00b9022619390c0810f20ac4fa918521ee1a8441f8c151876290416f8b8a80bb151433e805c810b07840818517005606ac4a6406b803a002c025801103c203dc015805100d6040c4458511009a06ac4cb87bf00df2cbc3c883b10da61c1442a88570ffa201450683d280d70144008801d0016012c0f0801f0056040c4458511124a151433e81ab132e034433590cf230a01766b981f080a3007408a800a80971dd40054041907a0942015c1dd0ee9007e06e8010803b41ec00540118016001c3ba855d20f603dc83680cd020600443a4885f04661f7c280884303ee45f4195832710361cec1aa8ac70e2215bc05c84470802110c15d801d0f6e007c3bc8c2117ea2ddc22c8798803f26f459a8bf314c2267c0ab8ed2803b18345b9801d17b226fc5d58b3708b2235a00ecc1914c216ca008c00b019a41b483d80f7000e1e2c5269151184e273408c870510aa1ff46038bd911aa2eaa005c00b055a00743a4806f0836293404d8c1d0022140442f86f308c215a429e844308961f8c01590991bb2007c02687ef0c2d00ae00e800b0e92026c23085010ad2111c008844b23ae110c3f182330506217c37981810a7a0cdc195874f0a323074299827d149a106c03782ad0bce147c020859d00961f2407b8dd9003e121c3dc86630c5e19643428763107e462c4d3401f803e00aa025c5690886112c3f1853d20861b7415681210d1a11e46ec802b090e1ee4331862f0cb245ec4d384d709f900ae57a8c35010d004600582ad000e0172005c01d0096002c0158757002100ae00581350df6007402586530dba17fc277856d00a20bc457881df0055014627783c521e50046329805105ee0bf40ef801080a302a4212400b803a012c329800b00a215fc24d85ff010a0bca028c00b00960074035884300a21094042c101087501ae005801d0096194c36e806b00c60f140428327108605641d6808f025a04ec04491c70e721ccc396833a811f0074025806b00c60f14005808510860564032832b01720c9c1dc91a1079a179c0408a4d222e02dc66b80f70202009c1ad83db08860fc4169808f05de3b2c0ec883913f6287461a8d0b19e5023e04880f8811304ec04e4085866e0ccc3f387391086096c085819680d7179c040801d0016293402591170ca61b74047832b064e0bfc042833100d60b4c05187d1029a052c28b80f705aa0b4416680b504b6254c5f880890e660ec417787050d1a215423c87fd092a198a05ac6dd000a24cc044c66b0111028e00e800b011e0c9c0259117010a0cc416985450dba0cac035850b05fe179c0408a4d0ca6134c1e383b710860564372825304b6059c481844d064600948e380f7011202461d881488113151433e91851f26081c6e5408580160074047832705fe0204526804b222e1b7419d872f0e7202243e8814b0a2e0b5416882cd0d1a054c2d1802706a60d5c5cd83d11326064c0428477087e095c3f181271201022600e800b06761ce4047832705fe179c0408a4d0096445c32984d3082a)))) (q (q (ReplayFast.packedGroup 6 0x28c4f1803b04fe088402f88fe81471afc3da88510d6e299428c871907e5027e01680790e8641c4371904b0bce01b432c8ab10cae18dc2ba86d5106e2a3435f8ceb13c61ed442886b714ca146438c82932066120454a40878daa1afc4118ceb13c61ed442886b714ca1464450406d8c6e16fc266882f1082208c342820d0bd10146028807900121d0c82585e700da028c2af80cd013e18240e88575010e46ac5de8a0b0b2901b604f806d0e8641c4361858b014621ac24b40a3805a2ad2036c06d013f1d0c8258609184901b6016806d019a2ad2036c0790aea1d0c838805100121b8c839806d010f00b455a8011182501b636a8b0d168e2ef438c829307c901463a1883717d100463a190710d860a1c2af883720e600443ef82330182027c0dc832f031a32d2016c2e5005a1cfc8398b0c805b0b943a1904b0c1241cc57f80790aea01441ae87432096179c673883720e62b9c0048399078a0ef40fa802d15f201b4008402d904620fc41484a30cea235456e8379159a00b40b880a880a31b6403c80090e86412c2f390710d8220dc83982e515ce030c57f85750c6e075c45388290946021c0518af911aa2b741638537132225cc18c8050810f175c431897311322b74043836310be2b32051c519058e0d9203cc079073241cc1728b0480f30e64556874320e21b0c1438079073204545d940798e860e6441b8bdf01461d0c1cc904b0bce002430586090abe074406e80788183157c3a190710d860a1c024904b0c1641cc1cc9197106e1f7c081808d00221a4c1a388cc80f311ec6188c1b181618dc06f88290946030403c8b7e81bf166c6428363185a09d45bf40dd89aa148c46a88010ff61ff423f880b103230c460d86370b3632142ca8363185a1aa45bf82cb02fa0412051c399155900463a1904b106e41cc2b483cb11fd00263a190710d860e6407b82870012028c5564009801200443a190710d8603dc14380dd0e8641c436080f70592412c1e2814c81bb0b9454140098012028e172801080131d0c83886c301ee0a1c051801103da20dc5468a9f09aa1d0c41b907320e21b0c07b82870732151400481f51f19028e3a190710d8603dc143883700220e6483985d712ce05340a3897103da028c298877f03ea2122008c7432096182c3a190710d8603dc143907314a61b6441b8ae70d822c34008897301f60c6456e84f50c520b244dd8af9159a00b44c8835d01ba18e4206817f0ac1004607b874320e21b0c41b90731622232419d81470022035c4b881b5002e473c145865d15be328206ec53f15e500463a1907300220cda02ac7432096179c83886e30d7a037423d84d50a46123c36d88d510021fec3fe875f100e206425984b500aa04840a38b2702e63924612892704de2dda06ec4a50e8641cc62683690abe41c42f381d10d860a1c07b88d510021eb419d833704fa306c57f88c903da017c11040b1816216a400540db958e45bc46940878632021a06ac25b03cd030e30483688123024408d408f8052023a060c52901d102f607189088173121c559406980d223a205ac51d030d02b631c82de815318e48df40a583c2144203fc529134500d601a807e81471d04274809f8752140c156862713fa15aa030c0611b82081c7ba404b8536039c36686c30d9e1ce439b91e3009633ba04dc9c7135e0f7c4c6408397920d12036c501036d015e54c8b40808f1c743f4403ba29e28b40e98aa680731e941314005800a00042128949072500b65668451161900960038b0e804302fc0608f18802b10ac0364013961a2c1432c8b088023226c0a3400f8bf22872002c001000a37ac007400599b2008443e892d0dba09e400280150dee0f842bf879f01fe0dc46518731004a122c0088239074a00042d3919b0cde40d43e984e7127a12dc0168c410d9e32841978013047d00962a589fe804324b40028cd904f246140008021108607e2010ccd90022000449e866d108607f2008c001189e15fc007c8431b41000613c8001125a00140078011002b01d403880150ca6099200ac00300e201d45e28243113d0046007800100220bdc63184308023003c0088653086100461e18383075e00041a291af0a2d003e0008aa9130e0ebc1c183c318ba003c0978516801f000455483c3130e0ebc62e864b1bd624b4002827900e601d40388265108604ec01d800f11110006000803f002200840088015007e1442010c8bf00490046000803f04f2008401281dd00210086010801508490086010803f000200940ee910f0d9a26b462388c2804b078c4168d411185008600a803f0a2e020c17982fd00420194277873b0e6e00941d58476804b24f40504021802a13bc1e7839d20cd005600a80390b3e16941bf837b00021e7c13c83c3075e0efc245802500420004097806522b633b485786c30146039408083950f2e027c14a866b00ae16cc28d9185008e026c3ef8233196a233202bc0571865027e15a844318bd015e04f823300ad027e0528cb5119a021440f40578cd6221c02b82eb039d026e52e809b013e11442018e171615028e0978d1a813f3e2c2db8ff8808f3e5475b90171c8a0b0c2018aca807300541df8025004200fc7a784cf0f39005609784ef0002011c11d848b0f3e00fc13c809d221e1afc62e87e5076a146c01f809d0f3a293433580250002011c6199185002a) (ReplayFast.packedGroup 6 0x5631d8185030601ec019902f085600540de8456800b0134001821f00be28d478980c50662084403c80070482096c12981dd1c2a010c0148019000a0acc4298918800b06640d8874d02ee3b3a001c0031b66004c1748007010e3c4c002827b20c208b451d813b0282021473f8f8f060a23347678f910952155c22491d4800b021c0018db300260ba401c806300ca01d40068007003e1d24013810d056604ec0a080851cfe3e3c198802d00e202548908257072a0c046dc830f21f21d146618f951f224614002867c805b3c4c7b780cb00260ba40038e15006a3b3c01687a51eca09145204035833a03840bb8625037e02047c84027803e1ce40018f1300260ba401c8e59004e38540cb817f139d009e04382870d9a007c0018db300c601d40388027006a0ccc2e0837501a900d604380031b6601d40318071004e207439c8079000e0cc47b7912f1cb23c4c767819102ea1dfc01b836d1ef1007e04380031b66004c174803900c6019403a8d111a2a003403c80071e260cdc19d889d0e5a0a2c6248e150482097402180bf0fd20064159813b028239fc7c7801f00e606c48a9818d004e142c7c8839b0952155c2648bd2803f02fc7678ca101c205dc0dc86251f2100661438e59060a0874767400589de2d341d291af0b51000e0018039009a00e400982e9001a30ec00982e90072018c032800d000e17d42f78c330c0200140ee8c26800b01d416d83fd184d000e01c8013003201841608d89146a0844001800d009a01d400f84ef026600940029150804b416c1d285590bbd007e00982c11b120034174800712e204e46698d8f0ee22b1c2358da505f6296a00cca350006003400982e900f2001c01c80190172007c437857f169a358c46480510a022a7c2288dad11f2156468b4019946a001c00982e9042200e46c98331001a0064468832f08d6096c0d880431afe363c0bb8a91184d006600982e9007201d4006829b103a44ac0888c3b0bea309c16283fd0c8a26c2006c49d000e27fc006887700fa001c46190f9003206d421a4019803201f40208007004a230c52681d503ce044403181428033010401287470086001c03e8a1b149a003403780cd003200d4049853b08d2276a01ac07d008200943a3801305d2010c40d800721f2003403780cd0cea0d441a5806d198614ec6768469082619f458380351866180c52680cf0ed100d60f68f7d1eee3b347c38b4902ae00d202bcc15177e15c45f5400d800e01f446180250082004c174806f0e8e1b840c787f5050a0a244ff8337119a43e43b2800d0c9a16e402080250e8e004c17480430fea0a24142806f0dc2063c00389ff00fa0cdc46690f911861d94006864d01321a2c18e8919019a309c02b867d09de204c153838f186611b4520405780da004c1748b07133a01fc02b826d013501fe75182c31efd0036370873d06821b1c364800d0fae418433e86910a1e356a03ec041004a293440e811103ce08b2037c7470086001c3db8f730fbe06e446684970c9d0106020801300f20ba43058ab6808301042e7804d80260ba403c8ab68083004c03c802505d2001c3098aa5186629342f581ed03ca01f40fa8f48804b004c174807900722adc303864b000e01d48cb80a51181004e003807f007200940098041232e20940f0809d0149010601c8025000e0102021c5ed0be1004e01c8025000e004c020c5f315fd004e020807f0072009441281e100de004c08685f11222170404b806b0665004e003801312e5010603f8007232e004c03a842d12e60434435912b0a7202dc0c881af1315004e01c802500fe001c06680750086027c8cb882500de0e4c0e88371140a004c4ef8acd161a27c457c80ad00f609fc18d804080270dc450283650da6358c02687db161a27c40098032809b0fbc026409f8072001c012817301662bfa021c07f000e00e401281730166217c119804315fe140403a919700de0e4c046893d05ce0e7443a80050a120f740638054811708b406d87ae810f01e403b407f80f2001c01c808b14a101e6175803905ca009203bc03901162ada03ac017013901b60368039180501b600382e915e5016637b812f026a009c02c83a7109a1004263406ba0f6207450d405b80ea1dda02ac60d0b460f42028c00700d5007e17482e5144d00760ca8107003a20b41c2889f1112460448a88ed003e238a00ec01d023a042402884850726046a00ec37f0366078427d801c80a30dfc86e403b80ee1ebc06840398a0a0022016c333014200e2008c5831b8900263a1904b0c1600b4008802d0abe07443a1904b0c1241c4361828720e6465c02880790012179c35f86c1106e01546038bd515f215d42f4882108b603341ca8ba721fe11ec607807f00762dba02ac0870e86412c016860920e21b0c143855f001220dc0368bd9019a040c5d5805b00a901b6016855f03a21d0c83886c3050e41cc8cb805100f2002482585e70d7e1b0441b85e9104220a4411845b094620fc04f90ff014602a462c80c111aa01b45f240c180da2ee2054cb61019a23545ab40a3815209f4486409f89462b9c46a80cd15b9021e3a1802d0abe41c4361828720961824856406d872a00ee1b68280805b00b401d907314a500ee03c802d03da41cc3a180512096182455386370daa20dc2f390710dc601b432b86591562021c3d5809f08fe)) (q (ReplayFast.packedGroup 6 0x1c001800900ea226c0008005232e003401c860d05d230cc0f6846b0016003c2a78011079a029c1e383c1019a162c37085a107260cf42a28db11eee3e1c10c80c91eda00bc38783ff0a7500462a28f8c801f033401c808d038a3052004c007000a465c37080030002003400982e909da1834619807509de11ac1af81ed002a002438e822d053644ac2ce85a307261b441ce801100560fc4255806500aa052c68183550986240460a800f0aae30ec520827f1e210026000800300260ba42768005186607b4006860d08d6001c50d90f90ce2002484f918515a23d9a00ac4ef036a204c1dc814a801313bc0b1805b0772204a002c003000e001400484ef074a204c19740098006001c03a80011136002405b400f98e636c2004c00100260ba40068003189a001400480cd01ee30ec2ff8c270c6e001c03a889b001601b45df8c15139e02d45a44009800e140446488cd079615a2002c0010bfe000c194912b0012193c004912b053620b440e8003065208b403a8005001e0db42208db910a632d412b805d0675003e626801305d21b8438e829b105a00144568009045a07440018329019a01d400085ff001a005c00782330e921d3c129906e801f004c17480010bce003461d8c271716005402b800e802b003400982e9141e074400085e7064a114400a827d040224041e58f84802f283c2f384d3079a14041e383251876309c5c5845102e200560d38202801300042ff912b092d000e001800100260ba403c80390012002c55b40098012004c17480390006000400680790666005437b84ef117a02dc1d2814b0b86120c245848921ea132401e80d70162047c347866f1ca2001200ac87704fa179c3068c33140607b4277814b00be035c1e283cb077220c4264822521761a4c55b906108d60cdc0e890e9113a00ec110805d04e6427c3d590e723b64614350400b821a02da004c01300060ba401c87df001219f410540098fbe1512001cb110005001657584ce8007021c00180010012002c006860d00260ba400e846b0dc2001c8c6800502720d7c00a8111226a043419b80910a2e1b4439b83710566319a00ac007001a001409c835f0fbe09ec2d1859d072604cc2779027073a327c263400b80260ba40068c3b00260ba404380030002179c00380cd0fbe17fc00580f702220434199827d0116006c2d491db056e0d945df8c27169230544e78637208a0c5441f83e90d0a1ffc32b88d521ea2faa005c087050e004c174827b103a00042ff800d10ee0ccc00581e705ce011403185b101e21d9c4e7400b8666021c14386cd0d9e001c40e801b00260ba413d800904b6002c8e48971139e212415f8188801704cc277850b00161282004c0870006000436180090dee171c066801305d2001c4b88cd30bce0a1c83087df06660cdc2ff80f7022207445638737057630e46138c8510522fac5df8d1918290026043800d0002183400386fd097e131423586c3050e418409d85a307a2340c199400585ce0cca001c0ed00f2038c00182b900ed000e07180ef01da005c000878f050e07a409780030b3a3d2a001c007000617fc37e40038e0e0022000c00d0026000c1048201057e0014000806121263ec2000c00d00060824009800500320b0c1008015146a3a1c09d862300060824100801305860054743800d000a006451a803f000e226c00081e6802b003400182090026001416181ed040e0ba400382e7127a2f1414585090176034c06c8d8b1b02007c09e86b50012005200fc003040e08246cb80791b0e00c40bf801f1b22066c3c2401f800608241038dc71b2e004c1618d8b03d6014c003897101d612ec0a6892b1ea612f40d0842900d1006672590931b4100160098003058607ec10482e900f200146d08e7b027609ec09f8009156d0016120801300060b0c15f8201041201e4003800504a6095c51a8fb11d0e389c09d80211cba08743d28ee4800b004c00182bf03da08241748007010e076c002808500c21ebc09d803900360a1c45d8c32800b076c009800303da0ba40028019146a04ec01c80a100d60a1c61980670f8204fc02c4019800a06d4009800303da0ba4003825d06620cbc023881d105a04ec05e8279002b0094619400583b6004c00182c3040208240038e8704b60a0c6f18005015e20b419740058026000c0f682e90412081c1618d8b007230cc73b81eb00a6001c267839f1d3a033c2ef8287080205047598eb1034210cc2ab80688007000c10f8f130006017c00280610026087c0428a350422067c00a80d3050638540148019003e1ebc3a9817302ee28f200fc01305d2000c02f8211146a001400a82830156087c0428079000e1e7409c8279156d00664698237066e1cdc00c81e503c616040414019811601d42e240158006017c51a8211043e003444e80190482096c00a8e1480330034001805f051628d200ac0030052017c0028061033e004c10f80850422001c646874d1cb205cc0bb80491d9e01cc4b8877d0f5e09cc08b83370096360a002c8710006087c02f8a351e260cc4006801305d2001c0268075000a2344145912b01a6036470a8f890ea21dac20788951f2200544e581771a023b3a00ac01305d20034001821f00be28d478980050516034c70a80d91f121d44520876d0822442c0628d0f1a26084c10c804f002a00a40448451011d) (q (ReplayFast.packedGroup 1 0x3400982e900721834235808d182a19f400982e9001a00040018009000a00e4619860d08d6001c00781ed0a9e00441e6800b045a2334011400b8026) (ReplayFast.packedGroup 0 0x2001c4ff400180f201dc00480050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33990 : (runProg 6 (evenMask 217) (s33990,get4 s33990 0) p33990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h81 h84 h87 h94 h96 h100 h109 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,Z7833,(R u1 Z3 1)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5264,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1925,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1925,Z1925⟩,⟨Z2697,(R Z6940 u80 80),Z2697,Z2697⟩⟩,⟨⟨Z270,Z4096,Z270,Z270⟩,⟨(R Z1206 u32 32),Z5380,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2095 57),Z6088,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,Z7236,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4588 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1470,Z5499,Z1470,Z1470⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6416,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u28 Z3080 28),Z7391,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z664,(R (R Z4978 u63 63) u127 127),Z664,Z664⟩,⟨(R u100 Z1753 100),Z5747,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2538 121),Z6729,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3388,Z7621,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z993 20),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1976,(R (R Z5859 u63 63) u127 127),Z1976,Z1976⟩,⟨Z2764,Z6985,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z306 7),Z4256,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z5404,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z6184,Z2187,Z2187⟩,⟨(R u57 Z2935 57),Z7279,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z493,(R (R Z4672 u63 63) u127 127),Z493,Z493⟩,⟨(R (R Z1577 u32 32) u63 63),Z5552,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u62 Z2358 62),Z6476,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3182 62),(R Z7464 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5021 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1796 100),Z5770,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2599,Z6804,Z2599,Z2599⟩,⟨Z3470,Z7669,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5312 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z5902,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2792 62),Z7034,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4340 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1347 28),Z5454,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2233,Z6260,Z2233,Z2233⟩,⟨(R u121 Z2956 121),(R Z7300 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4732 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1666 1),Z5582,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2425 u63 63),Z6596,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨(R u126 Z3302 126),(R Z7487 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z780 u12 12),Z5048,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1858 100),(R Z5789 u109 109),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2637,Z6854,Z2637,Z2637⟩,⟨Z3570,Z7725,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3868,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1124 u94 94),Z5337,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2061 100),Z6016,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2852,Z7156,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4420 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u92 92),Z5474,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2269,(R Z6332 u80 80),Z2269,Z2269⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7348,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z623,Z4948,Z623,Z623⟩,⟨Z1720,(R (R Z5724 u63 63) u127 127),Z1720,Z1720⟩,⟨(R Z2478 u64 64),Z6676,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3337,Z7566,Z3337,Z3337⟩⟩,⟨⟨Z910,Z5206,Z910,Z910⟩,⟨Z1885,Z5811,Z1885,Z1885⟩,⟨Z2663,Z6914,Z2663,Z2663⟩,⟨Z3651,Z7811,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,Z7838,(R u1 Z12 1)⟩,⟨(R u28 (R u20 Z979 20) 28),Z5268,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1945,Z5845,Z1945,Z1945⟩,⟨(R u100 Z2706 100),(R Z6944 u80 80),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z289,Z4116,Z289,Z289⟩,⟨(R u96 Z1228 96),Z5385,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),Z6108,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2904 u64 64),Z7262,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z476,(R (R Z4618 u63 63) u127 127),Z476,Z476⟩,⟨(R Z1495 u94 94),(R (R Z5505 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2304,Z6432,Z2304,Z2304⟩,⟨Z3118,Z7395,Z3118,Z3118⟩⟩,⟨⟨Z677,Z5007,Z677,Z677⟩,⟨Z1757,(R (R Z5751 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u121 Z2550 121),Z6751,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3417,Z7625,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5300,Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z5863,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2770,Z7017,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z318 71),Z4288,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1291 28),Z5409,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2196,Z6208,Z2196,Z2196⟩,⟨(R u57 Z2942 57),Z7284,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4692 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u96 Z1582 96),(R Z5559 u109 109),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2365 62),Z6492,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 Z3192 62),(R Z7470 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5029 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1817,Z5777,Z1817,Z1817⟩,⟨Z2608,Z6809,Z2608,Z2608⟩,⟨Z3505,Z7678,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5321,Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z5930,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2807 126),Z7054,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4360,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1359,Z5461,Z1359,Z1359⟩,⟨Z2237,Z6276,Z2237,Z2237⟩,⟨(R u121 Z2960 121),(R Z7305 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4930,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1689 65),(R (R Z5586 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6628,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7499,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5053 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1862 100),(R Z5794 u109 109),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2645,Z6881,Z2645,Z2645⟩,⟨Z3596,Z7729,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5365 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2068 100),Z6032,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2872 u127 127),Z7183,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4540,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5481 u109 109),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2274,Z6352,Z2274,Z2274⟩,⟨(R u57 Z3022 57),Z7372,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z646,Z4952,Z646,Z646⟩,⟨(R Z1734 u36 36),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2502 u80 80),Z6694,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3353,Z7582,Z3353,Z3353⟩⟩,⟨⟨(R (R Z914 u81 81) u84 84),Z5212,(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z1897,(R (R Z5815 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2667,Z6920,Z2667,Z2667⟩,⟨Z3670,Z7817,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,Z7844,(R u1 Z17 1)⟩,⟨(R u20 Z983 20),Z5275,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1954,Z5850,Z1954,Z1954⟩,⟨Z2723,Z6957,Z2723,Z2723⟩⟩,⟨⟨Z293,Z4212,Z293,Z293⟩,⟨(R u57 Z1242 57),(R Z5394 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,⟨Z2914,Z7267,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z480 76),(R Z4640 u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u62 Z1507 62),Z5538,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2316,Z6442,Z2316,Z2316⟩,⟨(R Z3123 u92 92),(R Z7412 u80 80),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5012,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1787 u36 36),Z5758,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2579,Z6777,Z2579,Z2579⟩,⟨Z3427,Z7630,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1047,Z5304,Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R (R Z5867 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2777 62),Z7025,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4308,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1313,(R (R Z5414 u63 63) u127 127),Z1313,Z1313⟩,⟨Z2207,Z6224,Z2207,Z2207⟩,⟨(R u57 Z2946 57),Z7288,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4707 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u96 Z1641 96),Z5570,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u126 Z2388 126),Z6516,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3197 126),(R Z7477 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1849 100),Z5781,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2613,Z6815,Z2613,Z2613⟩,⟨Z3521,Z7703,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1102,Z5325,Z1102,Z1102⟩,⟨Z2044,(R Z5972 u80 80),Z2044,Z2044⟩,⟨(R u126 Z2815 126),(R Z7068 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4380,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,(R Z5465 u109 109),Z1384,Z1384⟩,⟨Z2241,Z6292,Z2241,Z2241⟩,⟨(R u121 Z2964 121),Z7336,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z603,(R (R Z4936 u63 63) u127 127),Z603,Z603⟩,⟨(R u65 Z1698 65),Z5713,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2456,Z6644,Z2456,Z2456⟩,⟨Z3320,Z7518,Z3320,Z3320⟩⟩,⟨⟨Z864,Z5194,Z864,Z864⟩,⟨(R u100 Z1866 100),Z5799,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2652,Z6888,Z2652,Z2652⟩,⟨Z3620,Z7780,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5370,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2073 100),Z6048,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7197 u80 80),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4556,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1449,(R Z5486 u109 109),Z1449,Z1449⟩,⟨(R u76 Z2278 76),Z6380,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3046 121),Z7379,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4962,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u100 Z1741 100),Z5739,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2506 u80 80),Z6704,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3373,Z7587,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u87 87),(R (R Z5221 u63 63) u127 127),(R (R (R Z964 u81 81) u84 84) u87 87),(R (R (R Z964 u81 81) u84 84) u87 87)⟩,⟨Z1909,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1909,Z1909⟩,⟨(R u20 Z2675 20),Z6927,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3689,Z7822,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,Z7849,(R u65 Z23 65)⟩,⟨(R u28 (R u20 Z987 20) 28),(R (R Z5284 u63 63) u127 127),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1972,Z5855,Z1972,Z1972⟩,⟨Z2740,Z6975,Z2740,Z2740⟩⟩,⟨⟨Z297,Z4236,Z297,Z297⟩,⟨(R u121 Z1265 121),Z5399,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2162,Z6168,Z2162,Z2162⟩,⟨Z2926,Z7273,Z2926,Z2926⟩⟩,⟨⟨Z484,(R (R (R Z4648 u63 63) u109 109) u127 127),Z484,Z484⟩,⟨(R u62 Z1519 62),Z5544,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2348,Z6452,Z2348,Z2348⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7442 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z705,Z5016,Z705,Z705⟩,⟨Z1791,(R Z5766 u109 109),Z1791,Z1791⟩,⟨Z2585,(R Z6792 u80 80),Z2585,Z2585⟩,⟨Z3445,Z7639,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1072 u81 81) u87 87),Z5308,(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨(R u71 Z2007 71),(R (R Z5871 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2786 62),Z7030,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4312 u63 63) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1339 u94 94),Z5421,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2220,Z6240,Z2220,Z2220⟩,⟨(R u121 Z2950 121),(R Z7293 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z545,Z4724,Z545,Z545⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5577,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u126 Z2394 126),Z6576,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3202 126),(R Z7482 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1854 100),(R (R Z5785 u63 63) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2625,Z6833,Z2625,Z2625⟩,⟨Z3550,Z7716,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,Z5331,Z1109,Z1109⟩,⟨(R Z2053 u36 36),Z5988,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2826,Z7105,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z370 71),Z4406,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1388 u92 92),Z5469,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2248,(R Z6308 u80 80),Z2248,Z2248⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7340,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z615,Z4943,Z615,Z615⟩,⟨(R u65 Z1704 65),Z5718,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z6660,Z2463,Z2463⟩,⟨Z3326,Z7544,Z3326,Z3326⟩⟩,⟨⟨Z882,Z5201,Z882,Z882⟩,⟨(R u100 Z1870 100),(R (R Z5806 u63 63) u127 127),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2659,Z6909,Z2659,Z2659⟩,⟨Z3644,Z7802,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z247,Z4068,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5374 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨Z2884,(R Z7201 u80 80),Z2884,Z2884⟩⟩,⟨⟨Z450,Z4576,Z450,Z450⟩,⟨Z1459,(R (R Z5493 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u100 Z2282 100),Z6396,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z3059 121),Z7384,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z655,Z4972,Z655,Z655⟩,⟨(R u100 Z1749 100),Z5743,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3382,Z7610,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z971 20),Z5233,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1921 u109 109),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u20 Z2684 20),(R Z6933 u80 80),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3696,Z7826,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,Z7834,(R u1 Z5 1)⟩,⟨(R u20 Z976 20),Z5265,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1928,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1928,Z1928⟩,⟨(R u100 Z2698 100),(R Z6941 u80 80),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z271,Z4104,Z271,Z271⟩,⟨(R u96 Z1222 96),(R (R Z5381 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2112 121),Z6092,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2899 u64 64),Z7243,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u76 Z469 76),Z4596,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1472,Z5500,Z1472,Z1472⟩,⟨(R u76 Z2287 76),Z6420,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u28 Z3091 28),Z7392,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z666,Z5002,Z666,Z666⟩,⟨(R u100 Z1754 100),Z5748,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2541 121),Z6732,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3390,Z7622,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨Z1977,Z5860,Z1977,Z1977⟩,⟨Z2766,Z6988,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z314 7),Z4272,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),Z5405,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,Z6188,Z2188,Z2188⟩,⟨(R u57 Z2938 57),Z7280,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4680,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5553,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u62 Z2360 62),Z6480,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3183 62),(R Z7465 u80 80),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z716 7),Z5022,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1797 100),Z5771,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2602,Z6805,Z2602,Z2602⟩,⟨Z3471,Z7671,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5316,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z5906,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2800 126),Z7035,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4344,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1349 28),Z5457,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2234,Z6264,Z2234,Z2234⟩,⟨(R u121 Z2957 121),(R Z7302 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4921,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u1 Z1672 1),(R (R Z5583 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2427 u63 63),Z6600,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7488 u80 80),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R Z782 u32 32),Z5049,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1859 100),(R Z5790 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2642,Z6864,Z2642,Z2642⟩,⟨Z3583,Z7726,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3873,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1126 u94 94),Z5338,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2062 100),Z6020,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2854,Z7161,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z415 65),Z4516,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,Z5475,Z1393,Z1393⟩,⟨(R u100 Z2270 100),(R Z6340 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3018,Z7349,Z3018,Z3018⟩⟩,⟨⟨Z625,Z4949,Z625,Z625⟩,⟨Z1729,(R Z5725 u109 109),Z1729,Z1729⟩,⟨(R Z2480 u64 64),Z6680,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3341,Z7567,Z3341,Z3341⟩⟩,⟨⟨(R (R Z911 u81 81) u84 84),(R (R Z5207 u63 63) u127 127),(R (R Z911 u81 81) u84 84),(R (R Z911 u81 81) u84 84)⟩,⟨Z1888,Z5812,Z1888,Z1888⟩,⟨Z2664,Z6915,Z2664,Z2664⟩,⟨Z3663,Z7812,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7839,(R u1 Z14 1)⟩,⟨(R u20 Z980 20),Z5270,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1949,(R (R Z5846 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u100 Z2709 100),(R Z6945 u80 80),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z290,(R (R Z4120 u63 63) u127 127),Z290,Z290⟩,⟨(R (R Z1231 u84 84) u87 87),Z5388,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),(R Z6112 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,Z7263,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z477 76),(R Z4624 u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1496 u94 94),Z5506,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2308,Z6436,Z2308,Z2308⟩,⟨(R Z3119 u92 92),Z7396,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z683,Z5008,Z683,Z683⟩,⟨Z1758,(R (R Z5752 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2560,Z6762,Z2560,Z2560⟩,⟨Z3422,Z7626,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,Z5301,Z1038,Z1038⟩,⟨(R u7 Z1987 7),Z5864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2771,Z7020,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z320 71),Z4292,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1299 28),Z5410,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2198,Z6212,Z2198,Z2198⟩,⟨(R u57 Z2943 57),Z7285,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z519,Z4696,Z519,Z519⟩,⟨(R u96 Z1585 96),(R Z5562 u109 109),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2367 62),Z6500,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3193 62),(R Z7471 u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5031 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1845 100),(R (R Z5778 u63 63) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2610,Z6812,Z2610,Z2610⟩,⟨Z3509,Z7680,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z5322,Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z5956,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2809 126),Z7055,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4364,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,Z5462,Z1378,Z1378⟩,⟨Z2238,Z6280,Z2238,Z2238⟩,⟨(R u121 Z2961 121),(R Z7306 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4932,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u65 Z1692 65),Z5708,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u127 127),Z6632,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3317,Z7500,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z823 1),Z5054,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1863 100),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2646,Z6882,Z2646,Z2646⟩,⟨Z3609,Z7730,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5366,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2069 100),Z6036,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7186,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4544,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5483 u109 109),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u76 Z2275 76),Z6356,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z3032 57),Z7376,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z647 u109 109),Z4955,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1735 u36 36),Z5735,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2503 u80 80),Z6695,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3355,Z7584,Z3355,Z3355⟩⟩,⟨⟨(R u20 Z922 20),Z5215,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1898,(R (R Z5816 u63 63) u127 127),Z1898,Z1898⟩,⟨(R u20 Z2670 20),Z6923,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3672,Z7818,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7845,(R u1 Z18 1)⟩,⟨(R u28 (R u20 Z984 20) 28),(R (R Z5276 u63 63) u127 127),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1959,(R (R Z5851 u63 63) u127 127),Z1959,Z1959⟩,⟨Z2731,Z6968,Z2731,Z2731⟩⟩,⟨⟨Z294,Z4216,Z294,Z294⟩,⟨(R u57 Z1248 57),(R Z5395 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z6144,Z2157,Z2157⟩,⟨Z2923,Z7268,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z481 76),(R Z4642 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 Z1509 62),Z5540,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2318,Z6443,Z2318,Z2318⟩,⟨Z3124,(R Z7421 u80 80),Z3124,Z3124⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5013 u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1788 u36 36),Z5759,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2581,(R Z6780 u80 80),Z2581,Z2581⟩,⟨Z3430,Z7631,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,Z5305,Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2780 62),Z7027,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4309 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1322,Z5415,Z1322,Z1322⟩,⟨Z2210,Z6228,Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z7290,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4712,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R (R Z5571 u63 63) u127 127),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨(R u126 Z2390 126),Z6524,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3198 126),(R Z7478 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z746 71),Z5036,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1850 100),(R (R Z5782 u63 63) u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2619,Z6816,Z2619,Z2619⟩,⟨Z3528,Z7713,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R Z5326 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2046,Z5976,Z2046,Z2046⟩,⟨(R u126 Z2816 126),(R Z7069 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4392 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1385,Z5466,Z1385,Z1385⟩,⟨Z2242,(R Z6296 u80 80),Z2242,Z2242⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7337,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z605,Z4938,Z605,Z605⟩,⟨(R u65 Z1700 65),Z5714,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2458,Z6648,Z2458,Z2458⟩,⟨Z3321,Z7520,Z3321,Z3321⟩⟩,⟨⟨(R u20 Z875 20),Z5197,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1867 100),Z5800,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2655,Z6892,Z2655,Z2655⟩,⟨Z3632,Z7789,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3958,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5371,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2074 100),Z6052,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z7198 u80 80),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4560 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1450,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1450,Z1450⟩,⟨(R u100 Z2279 100),Z6384,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u121 Z3047 121),Z7381,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z652,(R (R Z4965 u63 63) u127 127),Z652,Z652⟩,⟨Z1743,Z5740,Z1743,Z1743⟩,⟨Z2507,Z6705,Z2507,Z2507⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z966 u81 81) u84 84) u87 87),Z5225,(R (R (R Z966 u81 81) u84 84) u87 87),(R (R (R Z966 u81 81) u84 84) u87 87)⟩,⟨(R Z1918 u109 109),(R Z5826 u109 109),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2677,Z6928,Z2677,Z2677⟩,⟨Z3690,Z7823,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,Z7850,(R u65 Z24 65)⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z5287 u109 109),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1973,(R (R Z5856 u63 63) u127 127),Z1973,Z1973⟩,⟨Z2741,Z6976,Z2741,Z2741⟩⟩,⟨⟨Z298,Z4240,Z298,Z298⟩,⟨(R u121 Z1268 121),Z5400,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2183,Z6172,Z2183,Z2183⟩,⟨Z2928,Z7274,Z2928,Z2928⟩⟩,⟨⟨Z485,Z4664,Z485,Z485⟩,⟨(R u62 Z1520 62),Z5548,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2351 62),Z6460,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7443 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z5018,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1792 100),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2586,Z6793,Z2586,Z2586⟩,⟨Z3446,Z7641,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1073 u87 87),(R (R Z5309 u63 63) u127 127),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u71 Z2010 71),(R (R Z5872 u63 63) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2787 62),Z7031,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z334,Z4316,Z334,Z334⟩,⟨(R (R Z1340 u92 92) u94 94),Z5422,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2222,Z6244,Z2222,Z2222⟩,⟨(R u121 Z2952 121),(R Z7294 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4729 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z5579,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R Z2396 u109 109),Z6580,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨(R u126 Z3207 126),(R Z7483 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5041 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1855 100),Z5786,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2630,Z6835,Z2630,Z2630⟩,⟨Z3563,Z7717,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5333,Z1114,Z1114⟩,⟨Z2054,Z6004,Z2054,Z2054⟩,⟨Z2828,Z7125,Z2828,Z2828⟩⟩,⟨⟨(R Z386 u80 80),Z4408,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1389 u92 92),Z5470,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2254,(R Z6316 u80 80),Z2254,Z2254⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7341,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z618,(R Z4944 u109 109),Z618,Z618⟩,⟨Z1706,Z5721,Z1706,Z1706⟩,⟨Z2472,Z6664,Z2472,Z2472⟩,⟨Z3328,Z7561,Z3328,Z3328⟩⟩,⟨⟨Z907,Z5203,Z907,Z907⟩,⟨Z1871,Z5808,Z1871,Z1871⟩,⟨Z2660,Z6910,Z2660,Z2660⟩,⟨Z3645,Z7804,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z267,Z4080,Z267,Z267⟩,⟨(R u7 Z1149 7),Z5375,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z6076,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2885,Z7213,Z2885,Z2885⟩⟩,⟨⟨Z459,Z4580,Z459,Z459⟩,⟨Z1461,Z5494,Z1461,Z1461⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6400,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u121 Z3060 121),Z7388,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,Z4975,Z657,Z657⟩,⟨(R u100 Z1750 100),Z5744,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2521 57),Z6715,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3384,Z7612,Z3384,Z3384⟩⟩,⟨⟨(R u28 (R u20 Z972 20) 28),(R (R Z5234 u63 63) u127 127),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R Z1922 u109 109),(R Z5833 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2693,(R Z6937 u80 80),Z2693,Z2693⟩,⟨Z3707,Z7828,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,Z7835,(R u1 Z6 1)⟩,⟨(R u20 Z977 20),Z5266,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,⟨(R u100 Z2700 100),(R Z6942 u80 80),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z287,Z4108,Z287,Z287⟩,⟨(R u96 Z1223 96),(R Z5382 u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2900 u64 64),Z7245,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4612,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1485,(R (R Z5502 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6424,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R Z3092 u64 64),Z7393,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z667,(R Z5004 u109 109),Z667,Z667⟩,⟨Z1755,(R (R Z5749 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u121 Z2544 121),(R Z6733 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3413,Z7623,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R (R Z5297 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u7 Z1981 7),(R (R Z5861 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2767,Z6989,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z316 7),Z4276,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1288,Z5406,Z1288,Z1288⟩,⟨Z2189,Z6192,Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z7281,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4684,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1579 u63 63),Z5557,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2362 62),Z6484,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 Z3190 62),(R Z7467 u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z719 7),Z5023,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1799 100),Z5772,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2605,Z6806,Z2605,Z2605⟩,⟨Z3472,Z7672,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5317,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z5910,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2803 126),Z7036,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4348,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,Z5458,Z1352,Z1352⟩,⟨Z2235,Z6268,Z2235,Z2235⟩,⟨(R u121 Z2958 121),(R Z7303 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4922,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1674 1),Z5584,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6604,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨(R u126 Z3304 126),Z7490,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5050 u63 63) u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1860 100),(R Z5792 u109 109),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2643,Z6867,Z2643,Z2643⟩,⟨Z3589,Z7727,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3874,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1127 u94 94),(R (R Z5339 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2064,Z6024,Z2064,Z2064⟩,⟨Z2857,Z7165,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z418 65),(R Z4524 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5478,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R u76 Z2272 76),(R Z6344 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3020 57),Z7351,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z628,Z4950,Z628,Z628⟩,⟨Z1730,(R Z5729 u109 109),Z1730,Z1730⟩,⟨Z2482,Z6684,Z2482,Z2482⟩,⟨Z3351,Z7576,Z3351,Z3351⟩⟩,⟨⟨(R (R Z912 u81 81) u84 84),Z5208,(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨Z1893,(R (R Z5813 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2665,Z6918,Z2665,Z2665⟩,⟨Z3665,Z7814,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z7842,(R u1 Z15 1)⟩,⟨(R u28 (R u20 Z981 20) 28),Z5273,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1950,Z5848,Z1950,Z1950⟩,⟨(R Z2714 u84 84),Z6955,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z291,Z4196,Z291,Z291⟩,⟨Z1235,(R (R Z5389 u63 63) u127 127),Z1235,Z1235⟩,⟨(R Z2131 u109 109),Z6120,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2910,Z7265,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z478 76),(R Z4628 u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1497 u94 94),(R (R Z5507 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2310,Z6440,Z2310,Z2310⟩,⟨(R Z3120 u92 92),Z7397,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z685,Z5010,Z685,Z685⟩,⟨Z1763,Z5755,Z1763,Z1763⟩,⟨Z2572,(R Z6764 u80 80),Z2572,Z2572⟩,⟨Z3424,Z7627,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R (R Z5302 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R (R Z5865 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2772,Z7021,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z322 71),Z4300,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1300 28),(R (R Z5411 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2200,Z6216,Z2200,Z2200⟩,⟨(R u57 Z2944 57),Z7286,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4700,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1591,(R Z5564 u109 109),Z1591,Z1591⟩,⟨(R u62 Z2368 62),Z6508,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7472 u80 80),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5032 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1846 100),Z5779,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2611,Z6813,Z2611,Z2611⟩,⟨Z3512,Z7683,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,Z5323,Z1098,Z1098⟩,⟨Z2024,Z5964,Z2024,Z2024⟩,⟨(R u126 Z2812 126),Z7059,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4366 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1379,(R (R Z5463 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2239,Z6284,Z2239,Z2239⟩,⟨(R u121 Z2962 121),Z7329,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z4934,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u65 Z1694 65),(R Z5709 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6636,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3318,Z7508,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5055 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1864 100),Z5796,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2648,Z6883,Z2648,Z2648⟩,⟨Z3610,Z7731,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5367,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2070,Z6040,Z2070,Z2070⟩,⟨(R Z2874 u87 87),Z7187,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u65 Z427 65),Z4548,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R Z5484 u109 109),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R u100 Z2276 100),Z6368,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u57 Z3033 57),Z7377,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z649 u109 109),Z4956,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u100 Z1739 100),Z5736,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2504 u80 80),Z6696,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3359,Z7585,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z926 20),Z5219,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1900,(R Z5819 u109 109),Z1900,Z1900⟩,⟨Z2671,Z6925,Z2671,Z2671⟩,⟨Z3675,Z7820,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,Z7847,(R u65 Z20 65)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5278,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1963,(R (R Z5852 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2732,Z6969,Z2732,Z2732⟩⟩,⟨⟨Z295,(R Z4224 u109 109),Z295,Z295⟩,⟨(R u57 Z1250 57),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2159,Z6148,Z2159,Z2159⟩,⟨Z2924,Z7270,Z2924,Z2924⟩⟩,⟨⟨(R u76 Z482 76),(R Z4644 u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u62 Z1510 62),(R (R Z5541 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2319,Z6444,Z2319,Z2319⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7437 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z703 u94 94),Z5014,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1789 u36 36),(R (R Z5760 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2582,(R Z6790 u80 80),Z2582,Z2582⟩,⟨Z3441,Z7632,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R (R Z5306 u63 63) u127 127),Z1058,Z1058⟩,⟨(R u7 Z1996 7),Z5869,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2781 62),Z7028,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4310 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5416 u63 63) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2212,Z6232,Z2212,Z2212⟩,⟨(R u57 Z2948 57),Z7291,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4716,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5575,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u126 Z2391 126),Z6528,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3200 126),(R Z7480 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z748 71),Z5037,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1851 100),Z5783,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2620,Z6817,Z2620,Z2620⟩,⟨Z3531,Z7714,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5329,Z1105,Z1105⟩,⟨Z2050,Z5980,Z2050,Z2050⟩,⟨(R u126 Z2818 126),(R Z7073 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4396,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1386,Z5467,Z1386,Z1386⟩,⟨Z2243,(R Z6300 u80 80),Z2243,Z2243⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7338,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z606,Z4941,Z606,Z606⟩,⟨(R u65 Z1701 65),Z5715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z6652,Z2459,Z2459⟩,⟨Z3322,Z7536,Z3322,Z3322⟩⟩,⟨⟨(R u20 Z877 20),Z5198,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1868 100),(R (R Z5801 u63 63) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2657,Z6895,Z2657,Z2657⟩,⟨Z3633,Z7792,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4056,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5372 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2075 100),Z6056,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2878,(R Z7199 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z436,Z4564,Z436,Z436⟩,⟨Z1455,Z5490,Z1455,Z1455⟩,⟨Z2280,Z6392,Z2280,Z2280⟩,⟨(R u121 Z3048 121),Z7382,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4969,Z653,Z653⟩,⟨Z1744,Z5741,Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z6708,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3376,Z7603,Z3376,Z3376⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5230,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1919 u109 109),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u20 Z2679 20),Z6931,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3691,Z7824,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,Z7851,(R u65 Z25 65)⟩,⟨(R u20 Z989 20),(R Z5289 u109 109),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1974,Z5857,Z1974,Z1974⟩,⟨Z2744,Z6978,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z304 7),Z4244,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),Z5401,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2185,(R Z6176 u80 80),Z2185,Z2185⟩,⟨Z2930,Z7276,Z2930,Z2930⟩⟩,⟨⟨Z486,Z4668,Z486,Z486⟩,⟨Z1553,Z5549,Z1553,Z1553⟩,⟨(R u62 Z2354 62),Z6468,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7462 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z5019,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1793 100),Z5768,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2590,Z6795,Z2590,Z2590⟩,⟨Z3456,Z7660,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u81 81),Z5310,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u71 Z2012 71),Z5890,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2789 62),Z7032,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4328,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5427,Z1341,Z1341⟩,⟨Z2224,Z6248,Z2224,Z2224⟩,⟨(R u121 Z2954 121),(R Z7296 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4730 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1659,(R (R Z5580 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2401,Z6584,Z2401,Z2401⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7484 u80 80),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z762,Z5045,Z762,Z762⟩,⟨(R u100 Z1856 100),(R (R Z5787 u63 63) u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2632,Z6837,Z2632,Z2632⟩,⟨Z3564,Z7721,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,Z5335,Z1115,Z1115⟩,⟨(R Z2055 u36 36),Z6008,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2850 u63 63),Z7126,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z387,Z4412,Z387,Z387⟩,⟨(R Z1390 u92 92),(R (R Z5472 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6324 u80 80),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7342,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z620,Z4945,Z620,Z620⟩,⟨Z1712,Z5722,Z1712,Z1712⟩,⟨(R Z2475 u64 64),Z6668,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3333,Z7562,Z3333,Z3333⟩⟩,⟨⟨Z908,Z5204,Z908,Z908⟩,⟨Z1873,Z5809,Z1873,Z1873⟩,⟨Z2661,Z6911,Z2661,Z2661⟩,⟨Z3647,Z7808,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z268,Z4084,Z268,Z268⟩,⟨Z1182,Z5377,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,Z7224,Z2888,Z2888⟩⟩,⟨⟨Z460,Z4584,Z460,Z460⟩,⟨Z1464,Z5496,Z1464,Z1464⟩,⟨(R u76 Z2284 76),Z6404,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3069 u127 127),Z7389,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z658,Z4976,Z658,Z658⟩,⟨(R u100 Z1751 100),Z5745,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2522 57),(R Z6716 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3385,Z7615,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z973 20),Z5262,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1923 u109 109),(R (R (R Z5834 u63 63) u109 109) u127 127),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2694,(R Z6938 u80 80),Z2694,Z2694⟩,⟨Z3708,Z7829,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,Z7836,(R u1 Z7 1)⟩,⟨(R u28 (R u20 Z978 20) 28),(R (R Z5267 u63 63) u127 127),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1937,(R (R Z5842 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u100 Z2704 100),(R Z6943 u80 80),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z288,Z4112,Z288,Z288⟩,⟨Z1224,Z5383,Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z6104,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2902 u64 64),Z7246,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z472,Z4616,Z472,Z472⟩,⟨Z1487,Z5504,Z1487,Z1487⟩,⟨Z2299,Z6428,Z2299,Z2299⟩,⟨Z3105,Z7394,Z3105,Z3105⟩⟩,⟨⟨Z675,Z5005,Z675,Z675⟩,⟨Z1756,Z5750,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6746,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3415,Z7624,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3780,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1027,Z5299,Z1027,Z1027⟩,⟨(R u7 Z1984 7),(R (R Z5862 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2769,Z6990,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z317 7),(R Z4284 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1289 28),(R (R Z5407 u63 63) u127 127),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2194,Z6200,Z2194,Z2194⟩,⟨(R u57 Z2940 57),Z7283,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4691 u63 63) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u96 Z1580 96),(R (R Z5558 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 Z2364 62),Z6488,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3191 62),(R Z7469 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5028 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R (R Z5773 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2607,Z6807,Z2607,Z2607⟩,⟨Z3501,Z7674,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1081,Z5318,Z1081,Z1081⟩,⟨(R u71 Z2021 71),Z5918,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2806 126),Z7051,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4356,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z5459,Z1358,Z1358⟩,⟨Z2236,Z6272,Z2236,Z2236⟩,⟨(R u121 Z2959 121),(R Z7304 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4927,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u1 Z1675 1),(R (R Z5585 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6620,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7498,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5052,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u100 Z1861 100),(R Z5793 u109 109),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2644,Z6876,Z2644,Z2644⟩,⟨Z3595,Z7728,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R Z1128 u94 94),Z5363,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2067 100),Z6028,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2863,Z7171,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z421 65),Z4532,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1398 28),(R (R Z5480 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2273 100),(R Z6348 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u57 Z3021 57),Z7370,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,(R (R Z4951 u63 63) u127 127),Z631,Z631⟩,⟨Z1732,(R Z5730 u109 109),Z1732,Z1732⟩,⟨Z2485,Z6688,Z2485,Z2485⟩,⟨Z3352,Z7577,Z3352,Z3352⟩⟩,⟨⟨(R (R Z913 u81 81) u84 84),Z5211,(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨Z1894,Z5814,Z1894,Z1894⟩,⟨Z2666,Z6919,Z2666,Z2666⟩,⟨Z3666,Z7816,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7843,(R u1 Z16 1)⟩,⟨(R u20 Z982 20),Z5274,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1951,(R (R Z5849 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2722,Z6956,Z2722,Z2722⟩⟩,⟨⟨Z292,Z4200,Z292,Z292⟩,⟨(R u57 Z1239 57),(R Z5390 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z6124,Z2136,Z2136⟩,⟨Z2911,Z7266,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z479 76),(R Z4636 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1498 u94 94),(R (R Z5508 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2313,Z6441,Z2313,Z2313⟩,⟨(R Z3121 u92 92),(R Z7408 u80 80),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5011 u63 63) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,⟨Z2573,Z6766,Z2573,Z2573⟩,⟨Z3425,Z7628,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5303,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2774 62),Z7023,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4304,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1302 28),Z5412,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2206,Z6220,Z2206,Z2206⟩,⟨(R u57 Z2945 57),Z7287,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4706 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R (R Z5565 u63 63) u109 109) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u126 Z2386 126),Z6512,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3195 126),(R Z7474 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5034 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1848 100),Z5780,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2612,Z6814,Z2612,Z2612⟩,⟨Z3519,Z7686,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1101,Z5324,Z1101,Z1101⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨(R u126 Z2813 126),Z7064,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4368 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1381,Z5464,Z1381,Z1381⟩,⟨Z2240,Z6288,Z2240,Z2240⟩,⟨(R u121 Z2963 121),Z7330,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨(R u65 Z1695 65),Z5710,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6640,Z2454,Z2454⟩,⟨Z3319,Z7510,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5056 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1865 100),Z5798,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2649,Z6887,Z2649,Z2649⟩,⟨Z3613,Z7732,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5369,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,(R Z6044 u80 80),Z2072,Z2072⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z7195 u80 80),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4552 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5485 u109 109),Z1447,Z1447⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6376,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u57 Z3034 57),Z7378,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z650 u109 109),Z4959,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u100 Z1740 100),(R (R Z5737 u63 63) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2505 u80 80),Z6700,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3372,Z7586,Z3372,Z3372⟩⟩,⟨⟨Z943,Z5220,Z943,Z943⟩,⟨Z1903,(R Z5821 u109 109),Z1903,Z1903⟩,⟨(R u20 Z2673 20),Z6926,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3677,Z7821,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7848,(R u65 Z21 65)⟩,⟨(R u20 Z986 20),Z5283,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1971,Z5854,Z1971,Z1971⟩,⟨Z2735,Z6970,Z2735,Z2735⟩⟩,⟨⟨Z296,Z4232,Z296,Z296⟩,⟨(R u57 Z1251 57),Z5398,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2161,Z6160,Z2161,Z2161⟩,⟨Z2925,Z7272,Z2925,Z2925⟩⟩,⟨⟨Z483,(R (R (R Z4646 u63 63) u109 109) u127 127),Z483,Z483⟩,⟨(R u62 Z1518 62),Z5542,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2320,Z6448,Z2320,Z2320⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7441 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5015,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1790 u36 36),(R Z5761 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2584,(R Z6791 u80 80),Z2584,Z2584⟩,⟨Z3443,Z7636,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1070 u81 81) u87 87),Z5307,(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨(R u7 Z1997 7),(R (R Z5870 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2783 62),Z7029,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4311 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5417 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2219,(R Z6236 u80 80),Z2219,Z2219⟩,⟨(R u121 Z2949 121),Z7292,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z535,(R (R Z4720 u63 63) u127 127),Z535,Z535⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R (R Z5576 u63 63) u127 127),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨(R u126 Z2393 126),Z6532,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3201 126),(R Z7481 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z749 71),Z5039,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1852 100),Z5784,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2623,Z6818,Z2623,Z2623⟩,⟨Z3534,Z7715,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z5330,Z1108,Z1108⟩,⟨(R Z2052 u36 36),Z5984,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2825,(R Z7080 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4404,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1387,Z5468,Z1387,Z1387⟩,⟨Z2245,(R Z6304 u80 80),Z2245,Z2245⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7339,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z609,Z4942,Z609,Z609⟩,⟨(R u65 Z1703 65),(R (R Z5716 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z6656,Z2461,Z2461⟩,⟨Z3323,Z7543,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z879 20),Z5199,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1869 100),Z5802,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2658,(R Z6902 u80 80),Z2658,Z2658⟩,⟨Z3642,Z7798,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4064,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5373,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2080,Z6060,Z2080,Z2080⟩,⟨Z2881,(R Z7200 u80 80),Z2881,Z2881⟩⟩,⟨⟨Z440,Z4572,Z440,Z440⟩,⟨Z1458,Z5491,Z1458,Z1458⟩,⟨(R u76 Z2281 76),Z6395,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3058 121),Z7383,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z654,(R Z4971 u109 109),Z654,Z654⟩,⟨Z1746,(R (R Z5742 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z6712,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3380,Z7609,Z3380,Z3380⟩⟩,⟨⟨(R (R Z969 u81 81) u87 87),Z5232,(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨Z1920,(R Z5828 u109 109),Z1920,Z1920⟩,⟨(R u20 Z2681 20),(R Z6932 u80 80),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3692,Z7825,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z5290 u109 109),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1975,Z5858,Z1975,Z1975⟩,⟨Z2761,Z6980,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z305 7),Z4248,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),(R (R Z5402 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2186,Z6180,Z2186,Z2186⟩,⟨(R u57 Z2933 57),Z7278,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z491,(R (R Z4670 u63 63) u127 127),Z491,Z491⟩,⟨(R Z1574 u32 32),(R (R Z5550 u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2356 62),Z6472,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 Z3181 62),(R Z7463 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5020 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1794 100),Z5769,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2596,Z6803,Z2596,Z2596⟩,⟨Z3469,Z7668,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1075 u81 81) u87 87),(R (R Z5311 u63 63) u127 127),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨(R u71 Z2013 71),(R Z5894 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2790 62),Z7033,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4332,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1346 28),(R (R Z5430 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2225,Z6252,Z2225,Z2225⟩,⟨(R u121 Z2955 121),(R Z7298 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4731 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1663 1),Z5581,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z6592,Z2402,Z2402⟩,⟨(R u126 Z3301 126),(R Z7486 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5046 u63 63) u127 127),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1857 100),(R (R Z5788 u63 63) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2635,Z6838,Z2635,Z2635⟩,⟨Z3566,Z7723,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R Z1123 u94 94),Z5336,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2057 100),Z6012,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z2851 u63 63),Z7146,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4416,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1391 u92 92),(R Z5473 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6328 u80 80),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7346,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z621,Z4947,Z621,Z621⟩,⟨Z1717,Z5723,Z1717,Z1717⟩,⟨(R Z2477 u64 64),Z6672,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3335,Z7564,Z3335,Z3335⟩⟩,⟨⟨Z909,Z5205,Z909,Z909⟩,⟨Z1879,(R (R Z5810 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2662,Z6912,Z2662,Z2662⟩,⟨Z3649,Z7809,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z269,(R Z4092 u109 109),Z269,Z269⟩,⟨(R u20 Z1195 20),Z5379,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2093 57),Z6084,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2890,Z7225,Z2890,Z2890⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4586 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1469,(R (R Z5498 u63 63) u127 127),Z1469,Z1469⟩,⟨(R u100 Z2285 100),Z6408,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3071,Z7390,Z3071,Z3071⟩⟩,⟨⟨Z663,Z4977,Z663,Z663⟩,⟨(R u100 Z1752 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2535 121),Z6718,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3386,Z7620,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z974 20),Z5263,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1924,(R Z5835 u109 109),Z1924,Z1924⟩,⟨(R u100 Z2695 100),(R Z6939 u80 80),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3710,Z7831,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33990 ok33990)
