import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s37732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 1071975465952673872) (lf 57349)) (node (lf 10805829787) (lf 139646432870440) (lf 10805829787) (lf 10805829787)) (node (lf 860289795624386718) (lf 136354743648356) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 6125057704176870785044) (lf 15369789603) (lf 15369789603))) (node (node (lf 79174032212100) (lf 3219847) (lf 79174032212100) (lf 79174032212100)) (node (lf 88859811084653856798556166) (lf 837764092583641132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 8412724223781565628506) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833839) (lf 7305703369191469744150) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 15301640199) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 119852807815220) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 6493992579054663139336) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 7969885240535582031904) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214764553) (lf 100066027552796) (lf 2214764553) (lf 2214764553)) (node (lf 100617327796375) (lf 136351925076026) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644776148) (lf 6051207673089068548108) (lf 16644776148) (lf 16644776148)) (node (lf 3195173) (lf 7969786166841337839658) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 88521290514576) (lf 704552) (lf 88521290514576) (lf 88521290514576)) (node (lf 13624729795) (lf 136347495612488) (lf 13624729795) (lf 13624729795)) (node (lf 125909249589412) (lf 6789194534027151147028) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 42333143965709) (lf 1105960) (lf 42333143965709) (lf 42333143965709)) (node (lf 31338833174537) (lf 11543314476) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206375243971) (lf 5903588682303826657288) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485263) (lf 999881586957221910) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5570224147) (lf 112159514787912) (lf 5570224147) (lf 5570224147)) (node (lf 16040452263) (lf 136347495612468) (lf 16040452263) (lf 16040452263)) (node (lf 12544182333624451366932) (lf 6789167505832317108232) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195139) (lf 6789194542823244169252) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 139648446742556) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136297) (lf 9372062984415078187066) (lf 66524279136297) (lf 66524279136297)) (node (lf 122060489179290) (lf 6272613637970259607564) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309867) (lf 7969885249331675054128) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 954875276826345512) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 8486484170782192386124) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 891794095449096212) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 1105972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 9371900847131911159852) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920055308) (lf 7453151213295266594824) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023603) (lf 765696604417376282) (lf 2023603) (lf 2023603))) (node (node (lf 5704687637) (lf 1026943869403299936) (lf 5704687637) (lf 5704687637)) (node (lf 12282388643) (lf 123157516910646) (lf 12282388643) (lf 12282388643)) (node (lf 65427317907527) (lf 7305766411889671651336) (lf 65427317907527) (lf 65427317907527)) (node (lf 3244301) (lf 882795692287361060) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539877081226) (lf 9371927859933582409756) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629402) (lf 126457528238156) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202833862863) (lf 6789194529629104635916) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506485) (lf 8191246182614638837816) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 1035947767908483112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 9371972926716181774420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 58830516477995) (lf 720658409120333846) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433739) (lf 981886979388424203) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 1116992771199516724) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 6272586614173472079880) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 6494001599448057430048) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 1026906483658653724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 8412724203990356328502) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 5534689831825006821388) (lf 5973401673) (lf 5973401673)) (node (lf 3490073) (lf 7231952430489609371686) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 837764092583575592) (lf 88521223348365) (lf 88521223348365)) (node (lf 12483657884) (lf 15704342614) (lf 12483657884) (lf 12483657884)) (node (lf 6510223393) (lf 7305586274501646270484) (lf 6510223393) (lf 6510223393)) (node (lf 3162439) (lf 972881979022901310) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 10671579287) (lf 1026920777309929512) (lf 10671579287) (lf 10671579287)) (node (lf 1144019320927797406) (lf 139653412798566) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772442819) (lf 7231862348601457147924) (lf 15772442819) (lf 15772442819))) (node (node (lf 9664798852) (lf 3473791) (lf 9664798852) (lf 9664798852)) (node (lf 100617059360931) (lf 981879282806980652) (lf 100617059360931) (lf 100617059360931)) (node (lf 12101460469257547055112) (lf 9372063002007264231514) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13503584176538449985582) (lf 828744800177422358) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9731940489) (lf 15435874315) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 954875276826345524) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 7305649318299359805448) (lf 6107586627) (lf 6107586627)) (node (lf 140204310257855) (lf 8191327234213792120864) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5972860937) (lf 7527109337371195686940) (lf 5972860937) (lf 5972860937)) (node (lf 135801968320663) (lf 1035930175722291258) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 6789077436038792790028) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7969885246033140170794) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 123156108132496) (lf 15435874344) (lf 123156108132496) (lf 123156108132496)) (node (lf 15235375299) (lf 1035951066443415624) (lf 15235375299) (lf 15235375299)) (node (lf 65427854647335) (lf 7010591491709087449108) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81000833945388945089052676) (lf 123154362794024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339370061833) (lf 119858310889516) (lf 31339370061833) (lf 31339370061833)) (node (lf 8043708269824413548682) (lf 6789032397843495747592) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372022478413690945710) (lf 6272613645666841002010) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161191059) (lf 128652189450312) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 1117018059967332404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530389) (lf 7305703361494888349704) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326211) (lf 7010591500505180471332) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897410068490) (lf 7822338307344378200092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639541) (lf 14630469704) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034775) (lf 7969714092754625363980) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 855785089639366712) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3506535) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 116554004594728) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 9371999943915899535436) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941383) (lf 909808493958610964) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385035) (lf 9060401204) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 8412724198492798189612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758972044) (lf 8781316786604770230280) (lf 13758972044) (lf 13758972044)) (node (lf 135255098540210) (lf 7453313352777456877594) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117108525670533) (lf 1144037459110920199) (lf 117108525670533) (lf 117108525670533)) (node (lf 837769598262853778) (lf 136351656640566) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151126) (lf 882780299124572168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 891802891542118436) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 9150593952646429409308) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325083) (lf 14227783764) (lf 12819325083) (lf 12819325083)) (node (lf 1144037465621479630) (lf 7305739392490930634764) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3359035) (lf 8781560007372927746104) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3473779) (lf 581639) (lf 581639)) (node (lf 125355869642914) (lf 1035951066443415592) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263053914246) (lf 9372062998708729348180) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407411962059) (lf 6493992586751244533782) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695879) (lf 589835) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 589876) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 6051252706886319079432) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 6789194540624220913696) (lf 16577781943) (lf 16577781943))) (node (node (lf 100066162565254) (lf 774704901304713244) (lf 100066162565254) (lf 100066162565254)) (node (lf 93696104703966975552176150) (lf 9150620988537844842550) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 6124985642184786214924) (lf 6510288981) (lf 6510288981)) (node (lf 3277083) (lf 7969822193439333613606) (lf 3277083) (lf 3277083))) (node (node (lf 720662262378037388) (lf 1008900880973791272) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705567) (lf 125358956118106) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101313184) (lf 6125012668180596998164) (lf 15101313184) (lf 15101313184)) (node (lf 3342663) (lf 8191246189211708604484) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 12482723880) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 1117004865827602504) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 8191093040436098662420) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 352267) (lf 10469212171) (lf 352267) (lf 352267)) (node (lf 1035927981061849222) (lf 1144008871808237612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 9150621011627589025888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718443) (lf 7305766419586253045782) (lf 17114718443) (lf 17114718443))) (node (node (lf 11879456905) (lf 15704612970) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 1026937269984591924) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 6494001586253917896712) (lf 14295916691) (lf 14295916691)) (node (lf 140204243140798) (lf 7010510435711887654948) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5973155873) (lf 116558702215196) (lf 5973155873) (lf 5973155873)) (node (lf 9076626847213796245654) (lf 1026922976333447226) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 6272586616372495335436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 828759093828583472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 112155286896680) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 1117019159478976584) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911075) (lf 7969822183543728963604) (lf 16040911075) (lf 16040911075))) (node (node (lf 95118293082253) (lf 128652189450280) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 128654404042796) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 5903624711100845686792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 7969714100451206758426) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 116554004594699) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 102266795671606) (lf 11879702701) (lf 11879702701)) (node (lf 118761551708308) (lf 7010591485112017682440) (lf 118761551708308) (lf 118761551708308)) (node (lf 3383707) (lf 828752496758816804) (lf 3383707) (lf 3383707))) (node (node (lf 120409073885339) (lf 8486457122796149047324) (lf 120409073885339) (lf 120409073885339)) (node (lf 16644513974) (lf 15704342600) (lf 16644513974) (lf 16644513974)) (node (lf 52232909938767) (lf 7969732107153134878732) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244337) (lf 7453367412465659838520) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 1117009263874179112) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026937276964839556) (lf 1053958868151484500) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9076870067985174806694) (lf 6125012669280108625942) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647215) (lf 12214255627) (lf 647215) (lf 647215)) (node (lf 8633913991695749628042) (lf 9150611975841031946284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 6493929528659879837704) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 7969885237237047148570) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558232961156) (lf 774704900767809564) (lf 116558232961156) (lf 116558232961156)) (node (lf 11363446580124630417428) (lf 9150503894947532996662) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53332287348821) (lf 7969885227341442498568) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 999889283538616356) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 9150611967044938924060) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276715) (lf 126458065109076) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144037465621381278) (lf 7969849200743446724620) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211583) (lf 8191327247407931654200) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 125355869642884) (lf 1053967664244621352) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035941177349128326) (lf 1117015860944044118) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857656139978) (lf 7969732112650693017622) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7600842271574581133446) (lf 1106006) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686309) (lf 14630469684) (lf 11879686309) (lf 11879686309)) (node (lf 53331750412361) (lf 7010483398720960593928) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130777) (lf 7305739403486046912544) (lf 16712130777) (lf 16712130777))) (node (node (lf 3825393685) (lf 8412490002516081475612) (lf 3825393685) (lf 3825393685)) (node (lf 105015777091751) (lf 112162668904506) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 7010429357724455305228) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 7969849215037097885734) (lf 3391773) (lf 3391773))) (node (node (lf 4228128799) (lf 100059182432296) (lf 4228128799) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 139652607492186) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 7969687075554907602964) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 8191327254005001420868) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 1116994970222805032) (lf 6509830173) (lf 6509830173)) (node (lf 13356277955) (lf 1117009263874179144) (lf 13356277955) (lf 13356277955)) (node (lf 195719848296484) (lf 7305658332095684329492) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1400971) (lf 94567328481320) (lf 1400971) (lf 1400971)) (node (lf 31338833174565) (lf 9150404810258172526636) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813212455107) (lf 9371999958209550696550) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718415) (lf 891795194960723990) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 1144030862041055284) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 7305658325498614562824) (lf 1744981) (lf 1744981)) (node (lf 1040481) (lf 7969741127546529169444) (lf 1040481) (lf 1040481))) (node (node (lf 10330573028833030733832) (lf 125354795368476) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 31339772813353) (lf 8634103149472806371386) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245001371) (lf 693631313797922828) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522857) (lf 7969849220534656024624) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 125351037042728) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 8043735291414593568844) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911047) (lf 7305793440084505690132) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 11543863340) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 1144008871808401452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 6789068426640514777096) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 6494019610548032061466) (lf 679987) (lf 679987))) (node (node (lf 5704425491) (lf 136348502523990) (lf 5704425491) (lf 5704425491)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 828737103596027912) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 7305766427282834440228) (lf 3293449) (lf 3293449))) (node (node (lf 6862900449933387776138) (lf 1053928081825906716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 13690912844) (lf 1531963) (lf 1531963)) (node (lf 105785658223678075989245982) (lf 7969741114352389636108) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375413) (lf 8781532985775163473976) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 55528894308389) (lf 128649974693928) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630151028807) (lf 8486511196778003169364) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040037) (lf 6125039690877872898070) (lf 2040037) (lf 2040037))) (node (node (lf 1302673) (lf 12482723851) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 9372062976718496792620) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 7305586267904576503816) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7305649331493499338784) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838659603) (lf 954848888546983964) (lf 5838659603) (lf 5838659603)) (node (lf 34638441930791) (lf 1035927976699150390) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 972852292208951304) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 7010555472807673069606) (lf 3277079) (lf 3277079))) (node (node (lf 10805813403) (lf 9150638988642703196188) (lf 10805813403) (lf 10805813403)) (node (lf 855786745484361882) (lf 14630469718) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018337) (lf 5903633724897170210836) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 882809985938522174) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751602697) (lf 3473785) (lf 2751602697) (lf 2751602697)) (node (lf 56628540153895) (lf 1117019159478976552) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852103) (lf 1117019159478976598) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071985919098699946) (lf 747680006884605974) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473613) (lf 14630871130) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 15704342580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 7969714090555602108424) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2089087) (lf 7305793446681575456800) (lf 2089087) (lf 2089087))) (node (node (lf 5972959255) (lf 1026906483658752028) (lf 5972959255) (lf 5972959255)) (node (lf 135802102669479) (lf 123157785346106) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 666609716033650700) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522845) (lf 891803991053746214) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 119852807651368) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866543) (lf 136354475212896) (lf 140200551866543) (lf 140200551866543)) (node (lf 6913024035) (lf 7010483405318030360596) (lf 6913024035) (lf 6913024035)) (node (lf 3391821) (lf 1071965570347958342) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 10805829783) (lf 12214255656) (lf 10805829783) (lf 10805829783)) (node (lf 1144019321196298414) (lf 139653278580836) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15772475619) (lf 6493992585651732906004) (lf 15772475619) (lf 15772475619))) (node (node (lf 79174032212100) (lf 3416479) (lf 79174032212100) (lf 79174032212100)) (node (lf 88859811120682653817520134) (lf 11543150636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 9150593986731289870426) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291535) (lf 7010591492808599076886) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288604689) (lf 15301640203) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 126450682888244) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 6789140484234552836104) (lf 6107619411) (lf 6107619411)) (node (lf 14093884494345342271550) (lf 909815091028377632) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3825475605) (lf 8264961085922410414108) (lf 3825475605) (lf 3825475605)) (node (lf 105015642742935) (lf 139650460008506) (lf 105015642742935) (lf 105015642742935)) (node (lf 16644833497) (lf 6124994649384040972300) (lf 16644833497) (lf 16644833497)) (node (lf 3227941) (lf 7010591503803715354666) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 1008894837821505680) (lf 14630469672) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 1053962166686400584) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7010555462912068419604) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932933) (lf 327691) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339370061861) (lf 112161729380396) (lf 31339370061861) (lf 31339370061861)) (node (lf 129207314784459) (lf 6051162634893771505672) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485231) (lf 1071939182068891670) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 9060401224) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 1035947767908483124) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 7969759126551875895304) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 7305703376888051138596) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 1008892084880998428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639543) (lf 13690830920) (lf 8120639543) (lf 8120639543)) (node (lf 120410617757850) (lf 6789122472035066576908) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326251) (lf 972874282441506864) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3408231) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 981896874993221672) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 9150593979034708475980) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 7969885233938512265236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980976582794) (lf 425995) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 1026915279752052780) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 666607517010395144) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 8191120065332397817882) (lf 1859795) (lf 1859795))) (node (node (lf 29139004465157) (lf 1035951068658057312) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 125356540198966) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 855758701360300040) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 7969876235535350530084) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 8412724189696705167388) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 128656551526476) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202833862815) (lf 7969786150348663422988) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522869) (lf 8781541992974418231352) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 1053962166686400552) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 9150621005030519259220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 7969714098252183502870) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 1053944576715079738) (lf 1695883) (lf 1695883)) (node (lf 1351106279510409228) (lf 12482723892) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 6789095448238279049224) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 6789149504627947126816) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 1035913683047612444) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65424633159703) (lf 9150593966940080570422) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 5682263784414951669772) (lf 8120901719) (lf 8120901719)) (node (lf 3162395) (lf 7305739406784581795878) (lf 3162395) (lf 3162395))) (node (node (lf 10805813397) (lf 11543085096) (lf 10805813397) (lf 10805813397)) (node (lf 1564735) (lf 16643981398) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 675621313334919188) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211591) (lf 8191327250706466537534) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 12819095707) (lf 1053942375476805672) (lf 12819095707) (lf 12819095707)) (node (lf 9371806279240076607646) (lf 136355146301546) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772442787) (lf 7305649324896429572116) (lf 15772442787) (lf 15772442787))) (node (node (lf 1138699) (lf 9060024331) (lf 1138699) (lf 1138699)) (node (lf 127005875298467) (lf 1008900880973856812) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 8486529217773582450784) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 7969822184643240591382) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805715085) (lf 15436177510) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 981896874993221684) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 7453223270889304653832) (lf 6107586579) (lf 6107586579)) (node (lf 140203773386943) (lf 6272640672762163413028) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5973155861) (lf 837755298369716252) (lf 5973155861) (lf 5973155861)) (node (lf 7010591510958326464662) (lf 1116994970222919738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275530) (lf 7305586270103599759372) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 7010591507102250238000) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 123156108116112) (lf 15704342568) (lf 123156108116112) (lf 123156108116112)) (node (lf 1613893) (lf 1117015860944044104) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 7231952420594004721684) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 125351036780555) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10920724715757726105608) (lf 123156845821996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8634004080183119200394) (lf 7969624018563054534664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958065) (lf 6789122479731647971354) (lf 1958065) (lf 1958065))) (node (node (lf 10403111059) (lf 136347495497735) (lf 10403111059) (lf 10403111059)) (node (lf 11215841098488869093392) (lf 1144039658134208564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117112149942421) (lf 7453277314084833198088) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 7231952429390097743908) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 954848888681562140) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639529) (lf 15033172040) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 6789140486433576091660) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522861) (lf 7969849224932702535736) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 981901273039798312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 9372062994310682837068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941351) (lf 972858889278717972) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385031) (lf 119852807651339) (lf 385031) (lf 385031)) (node (lf 8633859947400709554314) (lf 9150593961442522431532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713499443340) (lf 5903633718300100444168) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023543) (lf 828746999200677914) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 1117018060974129252) (lf 85771907383428) (lf 85771907383428)) (node (lf 29140480991253) (lf 139650191573046) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511405016791359471638) (lf 7969876220142187741192) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211535) (lf 7969885242734605287460) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 9371954881531346681884) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550824107) (lf 119860995244116) (lf 12550824107) (lf 12550824107)) (node (lf 1008928926708908190) (lf 7453313345080875483148) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391803) (lf 972878680488017976) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3506547) (lf 1122439) (lf 1122439)) (node (lf 1026915284114751620) (lf 1117015860944044072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 1117012562409111638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962027) (lf 6789140491931134230550) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433759) (lf 13691347020) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 13690830900) (lf 11611234469) (lf 11611234469)) (node (lf 14966972615) (lf 6125039683181291503624) (lf 14966972615) (lf 14966972615)) (node (lf 1144050661371723958) (lf 7010555469509138186272) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 819742003734659206) (lf 94568469331996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091763) (lf 9150639002936354357302) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865737) (lf 6272559594774731063308) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293467) (lf 8191183122324250886182) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 1053936877918584872) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 126458467762266) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101264032) (lf 6789095454835348815892) (lf 15101264032) (lf 15101264032)) (node (lf 3408201) (lf 909834882237677636) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 102260353220648) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 1144026463994478664) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542244) (lf 6494001592850987663380) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 614411) (lf 10470121500) (lf 614411) (lf 614411)) (node (lf 1035927981531652230) (lf 100067101294636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 9371981940512506298464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 7969849206241004863510) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879587985) (lf 16643981319) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 1035944469373550644) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 6789149491433807593480) (lf 14698569923) (lf 14698569923)) (node (lf 140203706269886) (lf 7305658340891777351716) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5973155849) (lf 10469687324) (lf 5973155849) (lf 5973155849)) (node (lf 9076653869361651826838) (lf 1053944574500323386) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 6789095450437302304780) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375401) (lf 7969822198936891752496) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 116553870278696) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 1117021358502264904) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007367) (lf 7231979442191768993812) (lf 15504007367) (lf 15504007367))) (node (node (lf 112710479126669) (lf 136348770959400) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831894059) (lf 136350985551916) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 6051198663690790535176) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 6789140494130157486106) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 123154362794070) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 8264979114614571089974) (lf 11879686289) (lf 11879686289)) (node (lf 117112082825364) (lf 7231952413996934955016) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178761) (lf 7969822192339821985828) (lf 3178761) (lf 3178761))) (node (node (lf 120407194820755) (lf 9371900838335818137628) (lf 120407194820755) (lf 120407194820755)) (node (lf 16644513974) (lf 16643981384) (lf 16644513974) (lf 16644513974)) (node (lf 69825364451415) (lf 8191093036038052151308) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260721) (lf 882806687403638840) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 119852807929896) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1117009263874195540) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 6272586621870053474326) (lf 1892581) (lf 1892581))) (node (node (lf 81605370723245044590002182) (lf 1008906378532012043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 9371972904725949218860) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 6789077433839769534472) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 6125057710773940551712) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 85765396955164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387137825643986964) (lf 954863182332723254) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603593) (lf 8191246156226359771144) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326223) (lf 8191327236412815376420) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305586188) (lf 9371972895929856196636) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911276699) (lf 128657088397396) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144036915530023070) (lf 7969885229540465754124) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277119) (lf 8781623057767711047736) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 1117018059967332392) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1144037459110920278) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139946) (lf 6494001593950499291158) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1187857) (lf 704523) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 15033172020) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 7231844327605877866504) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130745) (lf 7453313356075991760928) (lf 16712130745) (lf 16712130745))) (node (node (lf 5972877333) (lf 8633850931400998748188) (lf 5972877333) (lf 5972877333)) (node (lf 105015777091735) (lf 116560715481146) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 7231790286609372577804) (lf 6510288969) (lf 6510288969)) (node (lf 3440925) (lf 7305793449980110340134) (lf 3440925) (lf 3440925))) (node (node (lf 6375612447) (lf 426024) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 125359358771296) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778806339) (lf 6051252713483388846100) (lf 6778806339) (lf 6778806339)) (node (lf 3195211) (lf 8781623064364780814404) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652048) (lf 589864) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 1144030862041055304) (lf 13624713411) (lf 13624713411)) (node (lf 15369789637) (lf 747678907372978196) (lf 15369789637) (lf 15369789637))) (node (node (lf 1663115) (lf 100059182333963) (lf 1663115) (lf 1663115)) (node (lf 22542605918217) (lf 102266124582956) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 9372063008604333998182) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718383) (lf 7969885235038023893014) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 17046757502) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 119852807929908) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 747672310303211528) (lf 48933972254741) (lf 48933972254741)) (node (lf 991329) (lf 6789167521225479897124) (lf 991329) (lf 991329))) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 9150611983537613340730) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 7969687071156861091852) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 7305793455477668479024) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 126450682888232) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 9371900864724097204300) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 882786896194338836) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 94563771711499) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 9150503889449974857772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 7010429355525432049672) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 6789167515727921758234) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 29139004465171) (lf 136348770959446) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959857203) (lf 116560447045686) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 7969822176946659196936) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 7969849213937586257956) (lf 3326217) (lf 3326217))) (node (node (lf 8043492070650799079562) (lf 1116978477548617756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576115755) (lf 119860458373196) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025195727) (lf 6789167508031340363788) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 7453376419664914595896) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338053) (lf 136347495612456) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687899719) (lf 9150593983432754987092) (lf 56630687899719) (lf 56630687899719)) (node (lf 16644882660) (lf 6789122477532624715798) (lf 16644882660) (lf 16644882660))) (node (node (lf 1433745) (lf 12483387450) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 12214255668) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 675614716265152520) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7453223284083444187168) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691241495) (lf 85767678656540) (lf 3691241495) (lf 3691241495)) (node (lf 34638441930775) (lf 1116992771199778870) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 999873890375827464) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326231) (lf 7305703377987562766374) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 9371999917527620468764) (lf 86322065875085) (lf 86322065875085)) (node (lf 1532077) (lf 15033172054) (lf 1532077) (lf 1532077)) (node (lf 6510338129) (lf 6124994653782087483412) (lf 6510338129) (lf 6510338129)) (node (lf 3178821) (lf 7969876249829001691198) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899086345) (lf 3506553) (lf 4899086345) (lf 4899086345)) (node (lf 56628540137507) (lf 1117021358502264872) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 1144040757645852758) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7969741119849947774998) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 15033171975) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 16643981364) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 8191075019440519381000) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523735135) (lf 882793493264105504) (lf 8523735135) (lf 8523735135))) (node (node (lf 3825393673) (lf 1035913683047710748) (lf 3825393673) (lf 3825393673)) (node (lf 135802102669463) (lf 125356808634426) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007636) (lf 7969660049559096819724) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178785) (lf 7969885243834116915238) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 123151745187880) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866527) (lf 139653010145376) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504023779) (lf 7305631310497920057364) (lf 15504023779) (lf 15504023779)) (node (lf 3440973) (lf 8191327255104513048646) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 12819112095) (lf 954863182198259752) (lf 12819112095) (lf 12819112095)) (node (lf 1144019321196298398) (lf 128658296356966) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15504007363) (lf 6789140490831622602772) (lf 15504007363) (lf 15504007363))) (node (node (lf 9195012228) (lf 3359103) (lf 9195012228) (lf 9195012228)) (node (lf 88859811120685952419553286) (lf 954857684640104492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 8634112174264247173210) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291503) (lf 7231952421693516349462) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436088337) (lf 15301959780) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 136347495497780) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 7010501413119470108680) (lf 5839151171) (lf 5839151171)) (node (lf 140204310388959) (lf 972865486348484640) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5972959253) (lf 9150404801462079504412) (lf 5972959253) (lf 5972959253)) (node (lf 135802505322663) (lf 918836583665827898) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007636) (lf 6272568601973985820684) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309861) (lf 7305739408983605051434) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 123156108132508) (lf 15033172008) (lf 123156108132508) (lf 123156108132508)) (node (lf 15235342531) (lf 1117012562409111624) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 7305703368091958116372) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 42334217805837) (lf 4832165899) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786647049) (lf 116559775957036) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314800843) (lf 6272523563778688778248) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773452495) (lf 6051252716781923729434) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 9328836680) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1026943867054456884) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 6789194527430081380360) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 7453277329477995986980) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 1116978477548503068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825639465) (lf 14227767368) (lf 3825639465) (lf 3825639465)) (node (lf 999919527894007962) (lf 7305631306099873546252) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375405) (lf 7231979461982978293816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 1026932871938015272) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 8634103159368411021388) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 8191246162823429537812) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980775231620) (lf 1138740) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167055019) (lf 1116987273641639980) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758972100) (lf 7969660047360073564168) (lf 13758972100) (lf 13758972100)) (node (lf 1859763) (lf 8781415875692177211418) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 1117015861950873696) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 126456051843126) (lf 12550824099) (lf 12550824099)) (node (lf 65426780905495) (lf 7969849198544423469064) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 8191237164420267802660) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 8486511165991677591580) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325107) (lf 136353133035596) (lf 12819325107) (lf 12819325107)) (node (lf 140202699612367) (lf 7010591487311040937996) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359031) (lf 909828285167910968) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 1117012562409111592) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 9150639019429028773972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098538) (lf 6125057705276382412822) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302663) (lf 1116994971498381370) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 102259413696564) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 693629114774667272) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 7969741125347505913888) (lf 17114783975) (lf 17114783975))) (node (node (lf 86871553228934) (lf 1116978477548240924) (lf 86871553228934) (lf 86871553228934)) (node (lf 93696104730989123407855654) (lf 8634103147273783115830) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 5903624713299868942348) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195163) (lf 7453313359374526644262) (lf 3195163) (lf 3195163))) (node (node (lf 10805813389) (lf 94563771711528) (lf 10805813389) (lf 10805813389)) (node (lf 69823216705591) (lf 17046683734) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101313240) (lf 7969669061156398088212) (lf 15101313240) (lf 15101313240)) (node (lf 3227975) (lf 891820483728162884) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3375445) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 1116992771199516712) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 139653681234026) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 738671708118220820) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 106507) (lf 9060401163) (lf 106507) (lf 106507)) (node (lf 819750800901554310) (lf 1053936877918650412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829174317131) (lf 8634103170363527299168) (lf 58829174317131) (lf 58829174317131)) (node (lf 110621361574202983892762670) (lf 8191183113528157863958) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879456909) (lf 15704580202) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 1053954470104891444) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 738665111048454152) (lf 14698586323) (lf 14698586323)) (node (lf 140204243271902) (lf 6494001601647080685604) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3825475593) (lf 10469572636) (lf 3825475593) (lf 3825475593)) (node (lf 9076653869361651925158) (lf 7822338323837052616762) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275482) (lf 6051225687487578062860) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 7305739412282139934768) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 16643981352) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 1144037459110920264) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 7305739396888977145876) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000834017453136398098442) (lf 126452897726504) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10920724719606218129416) (lf 125355869110316) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634058124478226456714) (lf 5534689829625983565832) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1949872) (lf 7305631313796454940698) (lf 1949872) (lf 1949872))) (node (node (lf 12013723795) (lf 136348770959432) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842879504) (lf 1053968763756265524) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307415701) (lf 792708306576998408) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 7305739405685070168100) (lf 3449251) (lf 3449251))) (node (node (lf 102814874558611) (lf 8043735265026314502172) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515702) (lf 15301640264) (lf 1515702) (lf 1515702)) (node (lf 53332690001951) (lf 7010501415318493364236) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178801) (lf 8781505964177399201848) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 1008922871206674472) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 1008922871206690900) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143297191) (lf 999880487445594132) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 123154362794036) (lf 385055) (lf 385055)) (node (lf 8633913991695816810634) (lf 9371954890327439704108) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13758922892) (lf 6051207670890045292552) (lf 13758922892) (lf 13758922892)) (node (lf 8523817079) (lf 7969822186842263846938) (lf 8523817079) (lf 8523817079))) (node (node (lf 954848892909928580) (lf 1117019160754192486) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387139475112869924) (lf 954863182198407222) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511432038939215052822) (lf 8191237149027105013768) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244303) (lf 8191246171619522560036) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635348) (lf 8486529180390187106332) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12550824091) (lf 123159530176596) (lf 12550824091) (lf 12550824091)) (node (lf 1144037465621479582) (lf 828739302619283468) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3506491) (lf 999900278654894136) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (node (lf 125355399856260) (lf 1144037459110920232) (lf 125355399856260) (lf 125355399856260)) (node (lf 126457193447558) (lf 1026943867054456918) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411765419) (lf 7010501420816051503126) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695903) (lf 14227767307) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 14227767348) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 6493974564656153624584) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 7010591498306157215776) (lf 2039929) (lf 2039929))) (node (node (lf 2214780949) (lf 774704902646890524) (lf 2214780949) (lf 2214780949)) (node (lf 101717107957927) (lf 9372062982216054931510) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 6493920523659648335884) (lf 5973385289) (lf 5973385289)) (node (lf 3326235) (lf 8781478932684030279718) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 1116987273641295912) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719070832476190) (lf 128657491050586) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1859683) (lf 7305604288900155785236) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 972885277557784644) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 981886979388424232) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 1026937269984591944) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 6789149498030877360148) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 954848892238331932) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 8412535047308448284716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 9150639026026098540640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040943791) (lf 7305793441184017317910) (lf 16040943791) (lf 16040943791))) (node (node (lf 792721505079361672) (lf 16644104312) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819243183) (lf 1053958868151468084) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 7010510420318724866056) (lf 14698569875) (lf 14698569875)) (node (lf 1148553160883421374) (lf 7453232293481722200100) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10330573028833030750228) (lf 119857237147676) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 9076653868811560468630) (lf 1116994970223034426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 7305604284502109274124) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408169) (lf 8191183127821809025072) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 3422871587) (lf 119852807815208) (lf 3422871587) (lf 3422871587)) (node (lf 97926090784102505085681668) (lf 1144042956669141064) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007335) (lf 855765298430066708) (lf 15504007335) (lf 15504007335))) (node (node (lf 112711552868493) (lf 837764092583575563) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831861283) (lf 139649520484396) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 6124985639985762959368) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 6272640667264605274138) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 123151745466379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 9150422830154240180278) (lf 97318457409680) (lf 97318457409680)) (node (lf 118761551593620) (lf 7305739390291907379208) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211529) (lf 8191183121224739258404) (lf 3211529) (lf 3211529))) (node (node (lf 120409073901723) (lf 981870486714236956) (lf 120409073901723) (lf 120409073901723)) (node (lf 16644513974) (lf 17046683720) (lf 16644513974) (lf 16644513974)) (node (lf 69825364418639) (lf 6789149493632830849036) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 7969876246530466807864) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 123151745466408) (lf 55528357437477) (lf 55528357437477)) (node (lf 47833655337027) (lf 9150566961834990714964) (lf 47833655337027) (lf 47833655337027)) (node (lf 16711999717) (lf 6789095455934860443670) (lf 16711999717) (lf 16711999717))) (node (node (lf 1187979) (lf 1035927978913873974) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 9371981911925203976236) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 7010438362724686807048) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 6493992592248802672672) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558702747780) (lf 10469310492) (lf 116558702747780) (lf 116558702747780)) (node (lf 1387139475112755220) (lf 8486457137089800208438) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426882133) (lf 8781541966586139164680) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 6789167522324991524902) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 8634112140179386712092) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 136353669906516) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 972854491232206860) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 8781650079365475319864) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2751537157) (lf 3424633) (lf 2751537157) (lf 2751537157)) (node (lf 56627600613411) (lf 1144039658134208552) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933166964805) (lf 1053967664244621398) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857655943338) (lf 6789149499130388987926) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1140957193) (lf 1138774) (lf 1140957193) (lf 1140957193)) (node (lf 11879686285) (lf 15301640244) (lf 11879686285) (lf 11879686285)) (node (lf 101553310987325458780586000) (lf 7305631303900850290696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16711884985) (lf 828750297735561248) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214780937) (lf 10469408796) (lf 2214780937) (lf 2214780937)) (node (lf 135802505339063) (lf 12482953274) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120967257) (lf 7305577262904345001996) (lf 8120967257) (lf 8120967257)) (node (lf 3473693) (lf 882796791798988838) (lf 3473693) (lf 3473693))) (node (node (lf 2080595991) (lf 116553870114856) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 126458870415456) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 6125039689778361270292) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 972886377069412422) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 123705863954589) (lf 13690830888) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 123151745466440) (lf 14161584323) (lf 14161584323)) (node (lf 15369789605) (lf 7969741118750436147220) (lf 15369789605) (lf 15369789605))) (node (node (lf 1155085) (lf 102263909990440) (lf 1155085) (lf 1155085)) (node (lf 31339370061863) (lf 8412553061706957799468) (lf 31339370061863) (lf 31339370061863)) (node (lf 129206509478091) (lf 5460866824533992112136) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485287) (lf 8191246163922941165590) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812127763) (lf 17046683659) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 125351037157428) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522516036) (lf 7969741112153366380552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162371) (lf 7305676355290286866468) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 128653330300956) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136309) (lf 9371972912422530613306) (lf 66524279136309) (lf 66524279136309)) (node (lf 122060489244874) (lf 6051252709085342334988) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244331) (lf 882802289357127728) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 136347495497768) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 981896874993303628) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 8191237155624174780436) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 981879282806915083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218878664867) (lf 8265096202707324796972) (lf 96218878664867) (lf 96218878664867)) (node (lf 1495239061920104516) (lf 7231790284410349322248) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023651) (lf 7305676349792728727578) (lf 2023651) (lf 2023651))) (node (node (lf 3557007381) (lf 139647037456470) (lf 3557007381) (lf 3557007381)) (node (lf 3959873587) (lf 12214517814) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 8191183105831576469512) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539944263818) (lf 1144000075715493916) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 123158993305676) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862875) (lf 7453250294686092181516) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424565) (lf 891813886658396216) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 1008926169741606952) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 8634103163766457532500) (lf 56630687883331) (lf 56630687883331)) (node (lf 1925227) (lf 7010483406417541988374) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 102259413696523) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458404) (lf 1008906378532012084) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 7969669054559328321544) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7969732118148251156512) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838725143) (lf 981870486713860124) (lf 5838725143) (lf 5838725143)) (node (lf 31339772698647) (lf 1144014369366655030) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 8191327221019652587528) (lf 6510288983) (lf 6510288983)) (node (lf 3408153) (lf 7969786164642314584102) (lf 3408153) (lf 3408153))) (node (node (lf 10537361557) (lf 9372062967922403770396) (lf 10537361557) (lf 10537361557)) (node (lf 1532061) (lf 15301640278) (lf 1532061) (lf 1532061)) (node (lf 53332689952801) (lf 6789077440436839301140) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 891817185193279550) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899282953) (lf 3539321) (lf 4899282953) (lf 4899282953)) (node (lf 56628540203047) (lf 1144050653250650152) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 1117021358502264918) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324327) (lf 6494019608349008805910) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731785) (lf 15033171979) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 17046683700) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 8523735103) (lf 8191237162221244547104) (lf 8523735103) (lf 8523735103))) (node (node (lf 5972877321) (lf 1116978477548339228) (lf 5972877321) (lf 5972877321)) (node (lf 105015642841255) (lf 126456320278586) (lf 105015642841255) (lf 105015642841255)) (node (lf 15034163412) (lf 8191020978444014092300) (lf 15034163412) (lf 15034163412)) (node (lf 3277089) (lf 972868784883367974) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 126450682724392) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833775) (lf 126459138850916) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772459235) (lf 720657309608706068) (lf 15772459235) (lf 15772459235)) (node (lf 3490125) (lf 8781623065464292442182) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 14966595743) (lf 1008906378532012072) (lf 14966595743) (lf 14966595743)) (node (lf 1144019321196232862) (lf 136354877866086) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504007331) (lf 7010501419716539875348) (lf 15504007331) (lf 15504007331))) (node (node (lf 9664798854) (lf 3383707) (lf 9664798854) (lf 9664798854)) (node (lf 88859811120685952352403462) (lf 94563771777068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095364) (lf 9150621008329054142554) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13503516619794991923246) (lf 7305739397988488773654) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 139646433034292) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 7231862342004387381256) (lf 5839151123) (lf 5839151123)) (node (lf 140204310388927) (lf 999887084515360800) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3825377289) (lf 102265050841116) (lf 3825377289) (lf 3825377289)) (node (lf 135802505322647) (lf 981886979388538938) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 6493929530858903093260) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 828755795293700138) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 1008894837821505680) (lf 15301640232) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161633475) (lf 1144034160575987784) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 792714903646765076) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 9060401192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31338833158153) (lf 11543429164) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314768067) (lf 6493884492663606050824) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773452463) (lf 6125039693076896153626) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 123154362794056) (lf 12013707411) (lf 12013707411)) (node (lf 26941189365801) (lf 1053967664244621364) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311307530437) (lf 7231916385199915925512) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 7969786163542802956324) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897477251082) (lf 1144000075715379228) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 66524279119913) (lf 704584) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 720652911562194956) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 7305766438277950718008) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 1117004865827602472) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276964839618) (lf 9371972922318135263308) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 127008828350631) (lf 8781541973183208931348) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 116557561364532) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 1144008871808516140) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713499443340) (lf 8191020976244990836744) (lf 112713499443340) (lf 112713499443340)) (node (lf 1728691) (lf 7305739400187512029210) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 1117015862219309152) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 128655075131446) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 7305793433487435923464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326221) (lf 7453376408669798318116) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236557) (lf 8634085118581622439964) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325099) (lf 139651667968076) (lf 12819325099) (lf 12819325099)) (node (lf 140202699612319) (lf 7231952416195958210572) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408183) (lf 7969903268128231079992) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 94569074278532) (lf 1026943867054456872) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768159698950) (lf 9371999948313946046548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 6272631657866327261206) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433735) (lf 1105992) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 1026922976333217844) (lf 11879686315) (lf 11879686315)) (node (lf 14966972619) (lf 7969687068957837836296) (lf 14966972619) (lf 14966972619)) (node (lf 17114783927) (lf 6789167519026456641568) (lf 17114783927) (lf 17114783927))) (node (node (lf 100065692762246) (lf 1144000075715117084) (lf 100065692762246) (lf 100065692762246)) (node (lf 93696104730989123407855638) (lf 9150611981338590085174) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 6051198665889813790732) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244315) (lf 828753596270444582) (lf 3244315) (lf 3244315))) (node (node (lf 10537312397) (lf 981879282806915112) (lf 10537312397) (lf 10537312397)) (node (lf 69823216705583) (lf 123159932829786) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958062240) (lf 6051225691885624573972) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293511) (lf 7969885260326791331908) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 1144014369366392872) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 139654620758136) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 7969732111551181389844) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 85771235524636) (lf 221195) (lf 221195)) (node (lf 1035923583015338118) (lf 1116987273641361452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 8634112177562782056544) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943847) (lf 8781478923887937257494) (lf 16040943847) (lf 16040943847))) (node (node (lf 10805715081) (lf 15704342539) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 1117004865827602484) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 7969732104954111623176) (lf 14295916739) (lf 14295916739)) (node (lf 140204243271870) (lf 6789149506826970382372) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5972959241) (lf 112160655638556) (lf 5972959241) (lf 5972959241)) (node (lf 9076653869361651925142) (lf 981886979388653626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224209946) (lf 6125012663782550487052) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 7453313364872084783152) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 17046683688) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 1144039658134208584) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 828743700665794580) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112709673787525) (lf 126453166161960) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 5682263782215928414216) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974947) (lf 720660608143589402) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842846736) (lf 1144050653250650164) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 118761551708356) (lf 7969786148149640167432) (lf 118761551708356) (lf 118761551708356)) (node (lf 3514795) (lf 7453313358275015016484) (lf 3514795) (lf 3514795))) (node (node (lf 120407060603027) (lf 8412670146501176623132) (lf 120407060603027) (lf 120407060603027)) (node (lf 16644513974) (lf 15435874376) (lf 16644513974) (lf 16644513974)) (node (lf 69825498701855) (lf 7305649320498383061004) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211569) (lf 7305793459875714990136) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 10000343173) (lf 10000343173)) (node (lf 29139809902627) (lf 1026937269984591912) (lf 29139809902627) (lf 29139809902627)) (node (lf 8412670172895966150788) (lf 1026937269984608340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 1071938082557263892) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 136348770959412) (lf 647199) (lf 647199)) (node (lf 8633913990596238000266) (lf 8634103141776224976940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 6124994647185017716744) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 8191183115727181119514) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558702747794) (lf 1117021359777448042) (lf 116558702747794) (lf 116558702747794)) (node (lf 1387139475112869908) (lf 1116992771199664182) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1777753) (lf 891787498379329544) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 972867685371740196) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635340) (lf 8634103132980131954716) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12550758555) (lf 125358553464916) (lf 12550758555) (lf 12550758555)) (node (lf 9371954918371161129118) (lf 7969822179145682452492) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522875) (lf 1071957873766563896) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 1026915284114751620) (lf 1035953265466703912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457663250566) (lf 1053965465221333078) (lf 126457663250566) (lf 126457663250566)) (node (lf 129207851638955) (lf 7305649325995941199894) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695919) (lf 14228217940) (lf 1695919) (lf 1695919)) (node (lf 11611234445) (lf 704564) (lf 11611234445) (lf 11611234445)) (node (lf 16040845519) (lf 6789122469836043321352) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264353848) (lf 7231952427191074488352) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1543675913) (lf 7822194192156302082076) (lf 1543675913) (lf 1543675913)) (node (lf 101717107957911) (lf 12482838586) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 6789068428839538032652) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 7305766428382346068006) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 1144008871808172072) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070564040734) (lf 136354072559706) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6913040483) (lf 693635711844433940) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 999906875724660804) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548899) (lf 3539285) (lf 548899) (lf 548899)) (node (lf 53328528793629) (lf 1053944574500093992) (lf 53328528793629) (lf 53328528793629)) (node (lf 6644359235) (lf 1053958868151468104) (lf 6644359235) (lf 6644359235)) (node (lf 1603336999258325028) (lf 7010510426915794632724) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 981870486713761803) (lf 1269899) (lf 1269899)) (node (lf 26940786663461) (lf 8633895976193365557292) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 9150621013826612281444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718439) (lf 882787995705966614) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 1117009263874179124) (lf 16040468655) (lf 16040468655)) (node (lf 981901281160872082) (lf 7231871349203642138632) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1040505) (lf 747687703466000420) (lf 1040505) (lf 1040505))) (node (node (lf 10330573028833030750216) (lf 123155772080156) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1515577) (lf 8486529196882861523002) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 7453178237092054122508) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457321) (lf 8781478938181588418608) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 123151745351720) (lf 6644097059) (lf 6644097059)) (node (lf 97926681079912863791333380) (lf 1144050653250650184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 7969849205141493235732) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093893) (lf 11543085067) (lf 112710479093893) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 1116987273641525292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 6493920521460625080328) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 6789149501329412243482) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 125353386082390) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 12214403126) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 7453313342881852227592) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 8781478931584518651940) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868947) (lf 1026906483659030556) (lf 120409073868947) (lf 120409073868947)) (node (lf 2031801) (lf 116561923440716) (lf 2031801) (lf 2031801)) (node (lf 105785658228184424664121374) (lf 7305658327697637818380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326257) (lf 8191237175415384080440) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 29139809902597) (lf 125351037157416) (lf 29139809902597) (lf 29139809902597)) (node (lf 47834058006599) (lf 8412724220483030745172) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040039) (lf 6051252714582900473878) (lf 2040039) (lf 2040039))) (node (node (lf 1187975) (lf 1116992772475125814) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 9150638997438796218412) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 7231799291609604079624) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 6789140497428692369440) (lf 8523800663) (lf 8523800663))) (node (node (lf 3691175955) (lf 918820090991149084) (lf 3691175955) (lf 3691175955)) (node (lf 1499191) (lf 9150539923744552026166) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 7969903241739952013320) (lf 5973401685) (lf 5973401685)) (node (lf 3227927) (lf 6789194543922755797030) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 9371981903129110954012) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 139652204838996) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 8781623033578455236620) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 7305793463174249873470) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899020805) (lf 3449251) (lf 4899020805) (lf 4899020805)) (node (lf 56628003282983) (lf 1053968763756265512) (lf 56628003282983) (lf 56628003282983)) (node (lf 40136939708425) (lf 1117018059967332438) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207784521898) (lf 7305658333195195957270) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 2214731789) (lf 14630469643) (lf 2214731789) (lf 2214731789)) (node (lf 11611185293) (lf 15435874356) (lf 11611185293) (lf 11611185293)) (node (lf 12396576851988690042896) (lf 720650712538939400) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905708208312) (lf 7969822190140798730272) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3825475607) (lf 85766739230748) (lf 3825475607) (lf 3825475607)) (node (lf 101717107859607) (lf 119859250413626) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 7453151215494289850380) (lf 8120901705) (lf 8120901705)) (node (lf 3490077) (lf 7969876236634862157862) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 5771788328) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866551) (lf 128657893703776) (lf 140200551866551) (lf 140200551866551)) (node (lf 6913024067) (lf 6789122476433113088020) (lf 6913024067) (lf 6913024067)) (node (lf 3342667) (lf 999907975236288582) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 14227767336) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 128649974693960) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 6789167512429386874900) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 327687) (lf 24740957921293) (lf 24740957921293)) (node (lf 26940786663433) (lf 9150422824656682041388) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221763) (lf 5682227753418909384712) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994831) (lf 972859988790345750) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3422740499) (lf 17046790270) (lf 3422740499) (lf 3422740499)) (node (lf 12819226791) (lf 126450683002932) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522515988) (lf 6494019600652427411464) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3187075) (lf 7969759141945038684196) (lf 3187075) (lf 3187075))) (node (node (lf 50029859659795) (lf 136349911810076) (lf 50029859659795) (lf 50029859659795)) (node (lf 3825655849) (lf 9150639005135377612858) (lf 3825655849) (lf 3825655849)) (node (lf 122060489244826) (lf 6125039685380314759180) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260715) (lf 891809488611885104) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 139646433034280) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1117004865827684428) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 7453376399873705295892) (lf 16577781927) (lf 16577781927))) (node (node (lf 7526974222789667537028) (lf 1116987274916986924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204361732267) (lf 9150539918246993887276) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 7305577260705321746440) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 7453250302382673575962) (lf 2023635) (lf 2023635))) (node (node (lf 5704491029) (lf 1117012563684425818) (lf 5704491029) (lf 5704491029)) (node (lf 12550856883) (lf 119858981978166) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 8781478916191355863048) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 7453367401470543560740) (lf 3195149) (lf 3195149))) (node (node (lf 8043618171440365453450) (lf 9150566931048665137180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814629418) (lf 125358016593996) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195679) (lf 7969759128750899150860) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473717) (lf 7969885253729721565240) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 1026940568519524392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 9150611997831264501844) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076604459) (lf 7305631311597431685142) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 102260353220619) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458380) (lf 1026920777309929524) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 5903651732698609958920) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 8191093047033168429088) (lf 17114800375) (lf 17114800375))) (node (node (lf 5838921751) (lf 1008892084880736284) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 9150566945342316298294) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882121) (lf 8781623031379431981064) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424537) (lf 7010591501604692099110) (lf 3424537) (lf 3424537))) (node (node (lf 10537361549) (lf 819749693805658152) (lf 10537361549) (lf 10537361549)) (node (lf 1417373) (lf 15435874390) (lf 1417373) (lf 1417373)) (node (lf 53332287299617) (lf 7010438369321756573716) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342661) (lf 7969885257028256448574) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 819749693805723692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852101) (lf 1144050653250650198) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076833871) (lf 6789194535126662774806) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 15033524320) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 112155286896692) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 6272631650169745866760) (lf 5839167571) (lf 5839167571)) (node (lf 8523604031) (lf 891800692518862880) (lf 8523604031) (lf 8523604031))) (node (node (lf 5973155863) (lf 1144000075715215388) (lf 5973155863) (lf 5973155863)) (node (lf 105015642841239) (lf 128655343566906) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 8781316788803793485836) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326241) (lf 6789194546121779052586) (lf 3326241) (lf 3326241))) (node (node (lf 6375858207) (lf 136347495333928) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833759) (lf 128658162139236) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789635) (lf 7969714097152671875092) (lf 15369789635) (lf 15369789635)) (node (lf 3539277) (lf 999917870841004112) (lf 3539277) (lf 3539277)))))))
set_option maxRecDepth 524288 in
private def p37732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x402e037900a82c701b40b151638c1200da8b0c7bf0f5321843d4515f83ca042c04a82f701790ca618081030651457640084f88ed3023c3b451058b6616c488283f0a2b7081c8acc5e30445455e2f1822488e301c42385155840e174a3b4c1a90ed20aea876c6910e251da687687688fab20bc3ea51538d7e1c423fbc7d70fed454639e876390fe1d8a8a7c35d053a280a8a6c08d01f20b6c02280a6a297049401b51498472451e190913980de44e28a2c20301e11e6e3cd82baa02b026480a5143863a1aa23a7c7191341034e3a780d28f1b0134035878ca2830144812513f80a24072040c0270042020289ec78f015502260298088a27711ec27b51398c760a3a89bc091217942c63f087328e93034c8588748a26b018c0498727222944ce8228650a26318ac897c865108544b640085db09f544ae209910ea17742ec069509f860a427a3f9c8810fe544a604c831101e112b604d84aca24f018c069874910fe1ccc03f80072211449619980f0a247176c2db44b1813612c2890c06f062603c288fc48109e944760fb808f023a0d8485e5113a22612c288dc03b01551d460698751105e2174345511982261ab288ac4d100c6104c88a511780c6445623d84628e9b1d340695113805203c23a6c74d0e6e01fa3a9c75301a544462968584a21f197c24b50198bba4062392c0630e4944363a480d2a2170b4c1955109a1420a02882d10501a5219644188650d75441e2ee84faa17742ec14251058e9e1f4e42d87d2a2070b4c19a50ad8032034c85687208f4320bc3d050f98bba43e2880c06d042205923eec86f0fb91fa63eb87e8a1ff420c86f478f8f1e034a87ec05705da43ee11d82668e971d2c06950af877a034c85781a2a1f3135480cc0d309f640643a450f7821a0cd285bc239216d425e0369096a1eb1bb41db50f38e6e1d0215bc3bd056d43c628185a90b1943be04882b68f97220c3e550ed90b61e7a842c33b210943ae37a83b6a1d3202c3eb8746a1cf1e844178744a1cb0c4c14647978f7e21843cb48239106208a43ac87710e9438e3a880d2901f220c40750e186760d3a1e0c33b0781437e19d834ca133042c84c472b82121caa86ec19d21ad428e036820f2145435e19d90d68f37034c856879aa1b7014482450d98466189c143478b90de1e2a39bc86f0e6d0216035804f010942f603280d3217a058286bc34d20f20f023e4c8870f914356605871718191ebe3cd87af06551cfe440873ea14f1aec8538834a1a71e24868c8810f3542ee85d878aa193019c86450cf83da071c85cc0d301521e3e3a4887f0e791e1e07c82db06551cae04a804d01791c9e3f480d30e561d4a38fc7870f1e1c7c39387330fce42e23f2c74d01a51c9606987490e9a1c7c39287330fca42e685c807ea19b21bc3f250cb89ce174a864c2330501431e028901aa18b029c861c32921831cfc3d7c8810f5d42fe02790248eaf21bc3ab50bd8eae42ee437874c865b034c3a8832d0f6b1c9c3da50b98012118a84cc09503c242623aac87f0ea942de18f806f06e20a3285ac85b0ed142a68548786a16721fc3c3476591021d92858c71f100213da3f0c87f0fc142be3b290ad91021d2a0dec097037942ae06c83348f1b042404041638246058a3acc75910b61e32854c87f0e65429e443886284e30264138502d813640b2852c7270f1d2136441884ca1470dcc0b150a18f1e034c393875084e30c6c166426984d2008413841c1812e070284fc23304fd070609581c0a13b0ca484dc0d30f5a21fc3a4509980aa02f284bc20f02c54256037831f04720a3a849c023006a099a848c0970381101627585e4880710140758402a11f03b4203508d8d2e1c3a83cd0790f91422e12182450d91422605984cca10f06740e65085869e420e43987bb91061eea840c6d920ff116c2a3507d8426101c07785d0a0f740c401b47c5910e1f1283cc8870f7141de280851e86cf057c1b34365867209e41b2486790ce1aea83ac773102321dc40848219042221c3b750738dbe1c3a838c6df0ec31a64387472f8e5e1d82837c45b00fa34d2398c7311042162a836c80d20d7221c410506982260cd2396c547091e20742c5872d1049419e35d882510ee219a832c80d1033221c40c5063a0ba1b22830c7730f7b21dc3de505f8a06163282ec0310066183282dc249063a0b2a82cc31b0591415e18c82caa0ab10fc262505389461312828c553209f13fc28e504d803e00cc224504b84760bac164504980d60212823c1270295405e2109016a08b026c27284210961410e091814aa083052c018826ca07f0cac81ec78710fe1eb281dc0d901ba172a81cc0dd01da088a234c07108d140de42d875888d711ac81ac6330c7a1b22819c2110b921b9c0b55031847a08fc364502f80e21394234502d89ce12c2815c203044140a627780f0a04f081c2e55025821e406a115c1230299089611580d90449408e55a83db1705408655983db1701407e36f86f6a03b01ac0888082a03701ac041501990fe200280bc09b09ca12a22e6c071083211aa2e4c5cd01da172280ac31d0599404e12082c8906f220c41b5011891e1642442c8871109403e09981baa01b143c2888036a017090418c8294a01316a4281858aa00f156427990028ab7401c2ad855f1755401e5d3857117b540165f18bf90ab22eca801c45b090d) (ReplayFast.packedGroup 6 0x498e6bd817d1ac149863fb8018a4bf042c6bc525d8b121242873c2d721cd496e02d8150a1cf029c87390eea4b3193414a5257a16a1d0c05450c3808a430a92ac3150801494e87980a6a4a3026418d80f0a49f046408e8d62a49b04c48485151a2a2029a925c05f006d492637486c8a48f0bf411882d50571430e25b82db218602aa040c0ef01ba02041475245841204ac0b5523389ca48ca921c20b07aa0c6c2005241821a030291fc5ef0c2548f627f85510a3d48ee4208834a47320dc3094155824a06e20a7c155003e053a91bc50d0a5d48d62bc9228a467108423852318c22114641c884e888f111c0118450a45f0164261841b089148b619c922b8f860d32914c50d0a61489e40788370c221ad428e45938b66164a912c50d0a651e9642587a4a44710fc3105221a0f2438290fc5fd0ce1487618d8406a437052429952198c0217fc01b52178a1a1672892c3312249485634d86992427483c2f452118d3603c2907c21f043a03c2906c1130441482e2818592a4131ddc903c14503a148163d582e0a4070b0c339520186760f0a8ffc23b059547f6049809123f717c433351f98a0216428fbc0670fce433485287e5001e0a028fac095021603c28f9c01f04cd47c620c8468a25f44bc31651ef80b202fa1f8c3bd07e147b625684b1083613328f5c05b04d942c623190b100fd47a6301867087d70c0487187d507d5479e02680bea3cb082409581b8a3c7165c80751e1822202228efc61f08954776092820103aa06e28edc4192309476607d8047097602aa8ebc1b9037a04cc2ce47af85aa1eba42ec2f110b947560888086a2c7080c11446498c16458a321c6430c921b228e9c6f90ba5474630686c8a33b467411051cf8dce1c32212c42508461b22857c091060e42ba3cdc091060e0ef43cd51cda1a20aea35dc6bb077d472e42b88250b15472634c870ca38f0c5419a51c5862a41a28e1c113205542a6854827ea38313ac23851bf89aa20ca8dec06d041e03c28ddc03102953bce0e38ef2a37319641db51b7842205aa8dac6a10e1946ce0f18220a3630f7411051af803e406a8d6c20f062a0dcc20051ab8d2219d28d4c3dd080d45160369144a34f03ac11051a58bde185a8d1c213080146861de81f70345467e1028220a33b0f7c19a5029842640a28cdc5df09e946662078460a32f1a4c07851958fae1e428c9c79123231f5c343518f82ca46360198468a31710742265029864640a28c4c4eb08dd461e2fe8676a30b13ac234518386760efa8c0c4bb015145fe1ab8400a2fb1bd41da517b806a09b28bcc10b044145de32c8268a2eb0d5c1d75173806a112a8b8c8330ea61ccc3f4807f22df0024230516d8a86058235dc7cf0d751a264178688a2bb4574200516b8e6e01fa8b4c4ed0b99457e39487b8a2bb0c8c386513d9066457289dc40f08c544d640084f4a2571c2c1918408a23f207c434511d8772100288dc61f04d1442688487388f5f0bf411887af0571107620f841d0d91445e0fc8832a21f0794110510d809e406a862c2ff052e03e402282db218944263da832aa20f015c8af439383ca02f21c5c38b0d820e4a862c08d21894366046913ca19f019c88450bb80ce42ea820c0f7219d11ae038846aa067041c89d500589b244d238fc0690e3d0ade04882b6910f040488f488389aa441a440c301065d21fe049910e90ef024c895486f86164472436c06921b121ae02d904090cf156c802408380e2020a430c4d3222d217e046911a90bb016c133485b80da40ca03fc06300fd068e04781a284ff019c13f40ab811a02aa15cc0910571069604781a48353023c0d4446380d2118a053c08d014d124e049849288c301a4230446780d2119a232c06908c9069e04781a68507019c141428780ce0a1a140c06705010a16033828482c301940b044918126124224ac093092902a604680a8815b023405642bb81220aea24bc093092d215e43b8866908b21dc422481d90ee20723afc8770ebd20e643b88388ff3220c3fc47a791061e9a3b8c8830ee11c8e43787228f0721bc3c1483390fe443238ec87f0e391fc643f88568fb321fc3f847cf8fb21f3a3e1c7d90f851eae3ec87aa8f331f643cc47798fb21de2414c8331051207e419881e902b20cc40a47fd90661ff23f7c8330fdd1dde419877690a32184428484790c2211a3f6c8610fd920ee430883a8e53221c394484b910e212a420c88710811f5e3eb885e90631f5c418480b8fae202a3efc7d70fbd20be417885c8f0b20bc3c2482d90b620b23bec85b0ef91c8644087208f0322043c046bb90da1aea434c86b0d75218e43486ba8e53218c35d40198e520062391c72300311c8639080188e3b1c7400c5167877a07dc18383eaa13f019c84f50e580de439282dc09920b5415e04c9056a0b3026482c504780b6411a825c099209512a604d84a8818b025406240c1812a0302146c06f051912ae04d84aa895f026c257429580de0a52148c06f05210a3e037828e852701bc14942d181320b42164c09905910b2e04c82ca859b026416650138132404a167c099059d05a6036816882d701b40b5408780d6021a05fc095017d02f604a80bc81870254061416780da059a0b2c06d02c9403e04b900e8377025c0dd41b9812e06e20dfc097037d11b6038846c88df01c4237502f884240ba8b2c0532049)) (q (ReplayFast.packedGroup 6 0x1f948668467002a105c20a90bd06c60d7c9c0c6ef0e5221c29bfc5e326fb331423c8cc2927b32ec38b870b1279250621585ed0c3618444a049158baa24526a6c0e901ca01ac297850d0b96357423a8d4c82af0bfc03090e3214a055c13f5041811e41029bdc06d1d3e039406b817504523c129bcc61f23d54dde7a7829b1ef94dd63dd8354a6e707bc7534ead88ee3eca6cacd951d5a07246d24d95839607146ca53718d721acc2a3536782ea3be299fc07100da397c0b78dfa9cc3128c3384cdf88261242650c3dd21212356037806b1a3a01b466e86e70e0a1b943848e6111aa351248ac8c90e36245264fcc9f196232740e38cae993f327c65081c919bd327e0e581c5193d241e12e86189193039406b806b1192241c37a88e726764d9c114933f08f611cc699852d26a14cfe37a933ea6cf01c4035802900364dc469a936726d14dc60358029003611ec23993671a654dbe9b48d34a163005c00390b0a6db17bc308536b89023a529b4c47b09023eba65ec071197a11ec2408e38997b01c40358cbf08e632f29a8c06d00d64d420abc15b02ae42b29b3c659089923561b088d4a6cb11ec7e0536382821492483c8e71246232407280d704524d8c03580711aa223c422d8657120d4d8e038806d08f63a6c9b0c1751e014d7e29d8e649eb701c4037806b1a323c4e78982a51eb54d76038806f00d611e42428d18a6b70a5c14d8d2ea6b348ac91f4e6180e201ac6af86271aa1232632c80e501ae08a4730806b0036009c13688c912464d646ac88a1853622829acc06d00d639c468781751db9249e14f81891c0523366688173196d232600d802704da4d6449388c90aba22a4466825912814d66037806d00d6347473d81751dc9249e037806d00d6249a49bc33904b217bc91f86db214d232600d802704da01bc036806b114e232449b8259124f33f40be8e649247249c49985731245249e2ae8561124d22b622d88aca6ab332c0bf8ceea6a34d349a8935519724d5e0bb8caca6ab01b4035818326a705b4669535180da4d340358ccb196205c4677534f804a006c0a8534da69a06340ba81811bb94d369a68df702f637629a6c16f030e396a0b0c2870eb205829a5c18702de3a229a4c1750302378a730c6f51cc14d1e1728334a68b050487087c1102a41929a1d2ab21c14d0607280d704514cfe038806d00d63a1c69a81751de14cf614f829b1e414cee45083a51181398607280d7045201b40358e611d1234e40ba8ef49cc301b40358e6119b605dc67b4e61831a05ec730533988b610c47d75337853e3e3299ac01b004e09b288fc6d9223e4202999c2ff219d1c7e38f8280a6631b0c363824aa65f0b441ed82caa65b08240b2532b881e11d42305329845e4c9e1868280a64b13d48b5d16b10094c8e0299048a64313b4238531f8c824a3298ec0ed01ba08a298dc0dd01b61c2c354531989864c5e20d84a8a62b046c0e481a4a6271b9c38753118b2e4242987d08b0519439e1de82d7261e068c002801321cd4c3e3b590b50f421d0c15b8007014d4c361ee80bca61716240d450e785fa439a984c06503fa438a983c4290d914c16182828699cb161c0e183b9033a06f46725193a3260a028c8c2b923221e8a95dd2bb0d0d4c0e222805b0c414c060ee8154a5ff13a4334842909554bf64288662904f214441352fba3da132297cc84b0f714bde0b2839496231f0c43e86ee935f2c4409e8141135d2c464bc813f16214bd60368165005603c2410c06f051e00b407841cf8b1a20840e752f38d2e4bc6372870c86a310c42928813102e20ec3e186170d6e0d42977c43125db17c430846b18d621acc95752eb885e1842974c20524a14b9e25184caa5cb17bc30884bd25c71ff441e52e18be248c69188662a5bf17c496ec8351096198a96dc05901894b666898f6108ee3d8a96bc5f125ab184c915d22b107d3c461ad8f1091c7026c04c867d0cea238a969c3e3211b1b9484652d184aa1862967c09b012e1682434c869259b205428e52cb902a21a2964c25d21bd4b1e13c8eb69bd737dc6f581c71add4a7694e87c0a58b19ec38752c38c264b0641d87bea57f0ce409e834ea57b0ce41a752bb905e438a95ccdf3038e359a95bc7bb21bd4ad604d809509914ace04d80970b7a1682954c5f105621992463c48f0b15225604d80972551223e447813f027a231a447c88f028222521b3c6dd06cd419627f85570a3d152636e815f0aae04fc2a490650a3d4ac62f882b1091e199a957c51f255b0d3c955c7c3102d4aa628685a2a54f18c436452a590761842951c255247d4a862f88612a53f026c04c91aaa53b205428f48ff8e3623fa6ccc1cb038a366294dc6910d5936a60e48da88e4f1c9c23052999c623b340e48dcea52f0c64120828e949f0c4c9464a4180b20302519ca4f148210bc51952958d5e1ad42a352938f920efa948c24704921b22947c09105fa438a946c239051d4a2e2f185d0a513077c17780c4a50f189c23252858126136c4195283861607fc3f252818bb2177c6ad425f853608bc12f527f86fe05aa93ec10d05d2030293dc11324f308140785277822649d610380f0a4e713b4237527186220b94937c23b059149b61029254a4d704740fa80650e961f9485e87210f16117414352698be2185a933c4b7096a35ca7f5c42f091e3faa932c811109d) (q (ReplayFast.packedGroup 6 0x8cc857926b22fe3512312c01b00d61894454816f02e634ea454c62504be01b40358cd308fa3a2a312c01b00d6097c036862519a611ec9a54625803604dc9a8825f01ca035c035816f11e2150c69e83638bc608a212fc01b00e201b4312825f02de3a1a12fc25f003618940b7807100da062474d425f928a006c31288a9128200f4038806d0dea0d8c46a816f00f63a647408e6f1b163a44491806d00e201bc0b78e77007a035c030808d05b637840e1813d22b6097c74e878309aa4a0a6f0c22f05fe38643a0878b1c49362e036807100de39dc1b18e6f045e0bfc07280d71bc208841ab81c304fe1e2439f8e191247248c6c54e1985b6029a6f0c0e701ca035c8d88400928b189400d816f00e201b49b58e989283039c07280d72339248e07280d7221d22a600d88a9026e4cfc31248d5928a01c47ad88ad85363c8a454c6250302006a453c1cb01ee02a2450c17319b1189600d806b00e201b466c862502e6354242ec0e5004a07641e481b88c4b01ac46a435f8d8614ca08fccf319ee11cc67a401b823e006c038806b06be22a469a435fa1d60d7a0abc47319b5047e08f848102ae01c4720806d00e23a640ba89411dfd08d616d80aa823f055c00d811f00e238e411a841712823be220bc2150b4e17a211ac07100da3a549a081750c51055e03e847b08ee047c00d806d11423a5a00dc0290036055c2258235082e194c03e88ad114d105e1af801b0052055c03584490a5a105c11a415786be18940ab445982ea35920abc85d046a047c03681570a86378a0abc85d023e08d426f806f00da248c6f18e1b03fa11646bc84c31c92104c6f08e2701260bfc14f80ff00c21f9403b90cd02ae119c009827b2179378607380d712670bd419a4459896600ec07a84591c4e01bc70d80e701ae018419a86ab05a6393c18690d888b303d401d806f1c36018400d8027053e0bfc22c90d91c1a0b4c30f826a924701ac661485d846a11ec0358417823e01b4656854311e108d620b835f023e01c442e8e41046a17542ee93411bf508d6038806b197e24cc37a806d1bc207f426a810100de38640308029003608d449187e50ea61e2c4058e45089612cc27c4e458c3e382c14d822f1c4b45d413f423580e201ac65f806d1bc208d437a85a701ca035c2c085270b3e35360ec8220999308bc13f493380de01c470c82ff061a38943558e46924703a4038808d012635d498c8e3e90bb18941af45d9902e1f0c1aa441786be01c403584170a5a14fe65c8e2d08f638ba20bc35f082e18947174417882e01ac23d934f1971105e1af80710c4a38b220ac4151a6a120c7d7441588fa11d4699435f823e169c1af84150a7e17642f280e501ae08a420b45d98b4e1794491453f80e201ac2d3806d1a9e354466c85d70a721794499441580e201b42ec853f10ba121474c8f9f0a72105242ec0710b4e01b474d85e526824d822ecc5a708fa11ec2f2937a882b0a7c453435f86be01c420a85d91c86121472045d988fa11ec725441580e201ac9be8cbe86bf047c2d3806b004e179442e894106be105420b853708f224cc2ec8cf686bf01bc036835f08fa11ec74f93771143150c453435f80e214fc450835e998f11ec7e54943890a3ef220bc06d00d633e46ac8cdd0bba150c49944158b4e01c4036806b19ea35449408cd90a7224ca08fc11f082a105c4a14cc18466433a65ec25d06aa32be960861892970c148644945864a0a7c7ad49438bd62506012801b03c6052a49ec2db2139116617f822f05b6436405584590e821e2c1404915852e4cca20bc11f082e245449e847300d643ac3128d32927b105c03590eb1a7124e694a862a922b01ac20b88d580e243ac69a4417882a01c40368417090211dc7fb8e990bc605d477f4417823e105c20a48c99dea11ec77846299df211ec77d46258a5a4d3a20bc0250036105c2968150882f01c4036841708f63fa474a85e326cd105e7f78e970bc605d477d44158c4a232408f9111122a105c20a806b0c5222a669984731a7118a646483b68c4b105c48a811f0c4a11ec23e88a900de009c31446259272105c48a88c9128a03a4072806d00d618946ae8cdd1a9a24f44a189330ba2151446a86ef00e201bc439883712821a5c328493d88b624ca49cd34f023d22a623b888d88f63fb220bc417119201c403583b71a6918a69bc93771151189648a88c9128a157c499453f80e201bc7bd935d1ef10d7e7a584851e91047e1af811f00e201ac65f8417922a10521afc11f00e201ac65f8e41090a390c722806d1bc2178c11ac1751bf5047e08f8915046a11dc23d835f1c75105603e88a886bf0d7c70683638c3e4cd21afc06f1c360a6c4544235823e11f423d8234846f0f740dd42359c9a01b472585e3269237f208fc06b198e047c46489230b06331208fc06b00de32d40368cad197203a4030937f196207bc0bc8cc5198632f42698473020a1bd408f845b0a7e151411b835f046a0234049808f193a3304657859926310d7e035806f196a0c3417f8cc90d5632da11ac1ef21c6429411a423780d6331465c86f500de32d41178237024232cc41a88710c3e1854377894a846b45d41434121846e08d4394411f80d601bc65a806d195a0184446893906be0d8c18583610fca42f48668015023e048423386290c4a4e021b1c06b127a33221afc627061a) (ReplayFast.packedGroup 6 0x2ad23fdc145097e1fec3ff88110ef2148ca26d20709fa066c2cf542984ba10cca145209833648243e0544b9076184aa24c7171569510e1ed9443288f248ca1d84aa924700d40118922a87703bc06e943aa88b17d433e8662a8870f6ca20c48b15ea17c4575843315060294a0fc4bf283e1fea4e3c719138d270e4e98719138550fe3e18352a87b097419c8352a8770cd49de49238852106c491543988921882a1bc99f286b1c6c4cb5433828a1c6c5a08bf506721b4c9ce85f50f721ca427f8bdaa8634f144cf542d907a20fc3e18815285a0d4a9e4d3c9133550be33e8af6a85b1ae4291542b902a1492a14cda9284f4b8c25f542588521832a11c39914595086605871b17ed507e41c8610a83b14540db859ea837096491f52e589e64b929cdc145273550661fb94178dce1c42a0ac4f30979504e219904ea823108427284aaa81f3f847ef84731fb5503632c93eea81708842f4540986461ab2a03c7191239501604d900d0a5e14c420d8147006d4d9e04d803702964d9aa01c219133150060768408a297026c29785310836452a9ffc02308364fea90dc44124354ff6427883925d94fee29993f9824a052a9fbd1dd0bcd4fd65f893f38e2e2fba9c6d38d17ad4e3e9c78bcca7df4fbc9f8c71b0e2e2fea9f7cc0f0e322fe2836c14520d94f4e5f78c0717f22f8c5a4850127a54fb69be8afaa7d72bec9f4c71b15e54f9e019802302a14f96011826ca7c700c484853e1873a2d0a9efc137069d03a601480e909614f6e1fb93daa7bb449435653db8dce1c529ecc81510794f5e3728650a7ab082409581baa7a7402419c85f520cd4f4643993cf8f76203c1a793cd8d72147a836d00920da48f2932d2650a3d4f2e37a8cee9f2b3e4477485dd1f294f2613c8368a78f1b7c8e453c58e2e26829e0ca2713322fa45a18bdd028a0e6495e93c120114f0e0838748a7831ef441253bf8c6e450a9dec4e90d594b2e19c92caa77703ac11453b998061c645f95079a40241e486f53b7979a4ed638c8bd6a7670b9c35653b188b618aa9d7c33b25954eb642b884f0ccd4eae5f2871917b54e1e9c38af2a75310c482853a788d219429d2c0e7006d4e7e9cf8bf68d770cec36c85ef0d754e8e2c085e4a74319642c0539f8e3230329cec39d25794e6e3e192bca733110c9cbc2650c414e5642b884ea7270804078445188a2184a9c8c39d168d17662ec8524a71f1c6c5ea4c15989e156460a538d8e2e2f529c5c71718054e262b28551174d4e1e38c8afca70b090418c82d0a707036c06c82d1006206e29c0c6df0e21308609281528acf15942b3855118414dfe11d826ca6fb1c5c57e42238402088a992c1012649439e18090e6a3bf017c8ef50af83ee42ba3cdc1f70f354b9621792e4a6f7041c19743f1860e0fc2819c4d7206540160809004a5031b1494051638226458a11ac04504694cf6150933ca61707e498548e38cf6238a943c4e1250d460607d9180a4f70c5493d454989fe1522945c2072515164e2818592856f0c1c15b4883820a220a440c103110121fe26e887e90ef136443b486d861221b2935c24324d5412e02f904a9d3f134474f45cf841a173a9bbc20d1289229e02188a6a6d7080c0b2532d82564cb292cc32124b144ae109912a90bf03d442f50c9841a4322724c6351c91250618d8940a3c708348f1505b8cd6416a809c31920254d9e20d8532a6c3189c38f5351a6a2030406280dd268212b29aec08f012248029a8c02300aa4894257534f81b60374165803509554d2e2778f25863a03c2695cd2b1a160a7c7924d2b852e0a6c695534984ba0b829a0c1b11eb5481611c828c90ab47f412e920510a94cfe19f838ca66b050483253278dbe4c662bc86f6a62320e4309530587c64c4a94ac31305254a0e018801f04d94a061ec83db20b524ce08689328727042c1c9526b86da0a428f3c2390521473e07f871ea1631b1c1c8471fa1621c7a8cec22f053209fa8bac23326093ac602d81529b5310cc934406180c236a4758510f8db21b4436b8c9a8317062c65650ef87522ba2518c433086228c2864c1332621428e117830b04fd415e08491e68457013c115504b85ca3fbe30f823b04d53fa603e8a7c9eb714342cf4f13841a055277dc6c9083a3be630380369d3f104425a84909d3b18e49904e9b8482415a748c30b06b242ea456cf13053e22b2740c10f010d39de20391cf0801173e27385990b9d39be09590a29c9f1824250867092e3393c737896904b225c2737c25304aa25e2727c95112c209744a94e4d82264672724c6bd0d86422c723c313051d1e063c087889c8b016405e4e39998a05ec6f24e258aae157462dc56318b5378620784d30976011c8ec90d90e82057486684608c4b021c82480dd004611a212fc627264d006e036825f003618946f0847d08f63a7a70cc1811cc53786036806b19ba11e466d4d9b830a332a3c1c7410f0609826c5c5010a39245611789148037006c312d0eb0c49339e2c385ca928b16640dd4941878e412a491c2670c4123c687787a1251d23561ab92429153145c3644061839607146cd401b803605bc00d817300c104661ed833481cb1afc363839480c3097c035801b02da33e46ac80e501ae08840e184d300de01ac68e811901ce0394030802703ca07641ef83dd1956339c164808d008603ec0fa8d23060a)))) (q (q (ReplayFast.packedGroup 6 0x8c1c94b55954a2f3c5e88b3b04ba0ce41ce935896a724546b44b4d828250ac41e496d88664bb229bc25913dd074e0e988c10cf614dc5e9941925e6122c5a68bd1174a2f242fa86db12d92d362458b5516a62d342fa86d912db116c331884f108a18aa43ac1b507f6454c2cf44518be20974228453783a60f7429b887515f22674a0c81450cb22d1c5d88be11b52302a43ac8c10cf60f74a0c92f3091621d49048993133625b44c05209918219eca0c92f3028a19644bc8b15175e2f7c6038da98aa613fc94e939c962b0ce40a285f50db6198c42787bd10ae4e746d4497996922d1459e85f509fe1554932496d8bea1b6c19c84ff259521d632c93a327d520461e487108a6f074c1ee83db0a6e2674460867b07ba122c40888750be2198c4278839162a4bbc4b6487587ba2662408d2f3091625e44b4897b0be2198c42788392546254a29bc1d30a6e506497983db091621d40a2881117fe2ac46028b4704ba0ce41a987bf107648fa408c145118219eca0c92f324121b7c9c083c90b3e13f496a85f10cc6213c3de88111c12148c12e843115414b565fe8b430bea1b6c19c92cba72a198a932d2650cc54ab619c86db0e5148260a292f3183617c4331884f0f7a20e49048ab3287a2d22904c145273a2c545494c1b98022ff45a185f5165b2cb49ce4b1584ba4a82460c7130e1a1afc58a487595f24bcc24588750dbe1c3433d8af515062bdc2f88663109e20e495189f290eb5064979849b0136122c9f585e50bd2153c57d8af511822bdc56d85f118361b3c33d8663109e21d41d186ee98371c4c93d86ac83a7074c60d9208a457211c2fa867d276148260e983db09164e345768bd7154a2f3c5e9825d254220d432b884b288a2f427a2c33906993186960835483a7074c6308dada7421792633c6e907213186a0681d387b6074c1ee8999278a25ac63089748e9f1d3c4cb4c6184ba267424592a1106a212c4cf89a10cae51144cd4c478226469c19a4c3b8be2195c30989c5106a212ca2241d387b630ec0a281d3188e2ac412e8a2b273e17946308bb0941f4f341a941d387b614dc61d8145141e311c2f88c671b5a09747a285e50bd2153c10a81d30a4a147c21584fd0d7213342cf8353013a48227a2c1451b660d4c19c8b4b0e322d026d6c3b920462a9c54984ff0dae4b2c99a4c678be20514633825d1b5a1b8c9618e0986aa0d4c1cb86b90dee153c28f93d90c2536ce2f892c29b5b4fbc2f285e90a9e08540e9851f1b5313fc5f141d39026205c41d877903a649a2633c1450772408c4f1871904b22aac2f28aa118c3153c1d28350988f05140e18c4698934ab499a4c47955a300c38c8269144e2fcc5d682530bca153c0a7902f1c1638341d284730bb1283e0a287171806311c55a825d141d11462288662941f17c40a292c3273a0d541d38a0e988f17c438b86ed09362ad412e9311067e17c404d848b0ee6213c8fd8663055e19ec9f7891b0bd21ab410a927b039a066c1ec41d383a610ac04e84cc98772be42458af526fa30ec32b8afa987717c45468663109e204457493a915dd2a36a178afc8ff71b7c386453787b614dca2387fb151a2f4ca0c8bcf154a2cec12e833918761efc1a68399143d30ee2f8944a951b0f6ca238aed0ff70f6c29b83dd0ff62a344ce83dd2832122c61d8999133e25ac4c785f10dbe09743868da90cf64b7261dc99912d6263c6238980951b0f744ba47fb8a6e4bcc1ed848b151a1fec5e18ab117fe3014219825d014a17bc4e9c4bf25c6185a3fdc3db0a6e2a340a2941909161fec4e98c3b08662c9c3df88130a461ae427f835304ba2a9a61dc5f1178a2ce455186df0672097438683530cf62cb697e87be964f20ec9764b0d8f7a0d4a4e9c48b0a6e50641ed8a8d0ff6274c60047fb828a4bcc58685f1164e10cc3fd80a515264e7496092ec964f2ce4551939d04ba4b0a586c14516862ab45df8bfd06721b4c9ce80a50bea1ee43e087290eee5132546d2f3091651045868a8d164e2cb421980a50bde507a58ac3c90b3d274ea1d86df270212ac2138429078a1b223ffc4bf25c64bb229bc3dd0a6e264429b8c1b0a6e1ffc63389d316291ffe29b87ff183719649c647ff8a6e2bb43ff89d387ba0f6c552943b176e2f3c25580a504ba00d40118427018a09bc2cf8db307921bfc6d647ff8a6e122c1ed8aed18762b0463080a504ba306c217942724d11bee12e8339073a4b5229bc3dd0ffe26741ed944707b60f743ff897512d6122c4c78537133217c412e8433287636a42558835006a008c20d884b04de3d1437d86628a6f263ca0889d32876097421984ab1b5200d4011841b107a09bc79e8f45102a26f427f85370a39311e12e8339073a48ac6d44c4586720e741a647ff8ffe311432c90d4988b0f6c3ff8af9028a070c2458c45156202945ff84330ff531161ed8aa3188a311c6244c2f884e4c1a3ffc3db288e510c61787ff091605140e18e09014a50a43fd842d175938265df8c4784ba50741ed943b095600d4011842702a609bc2cf8e1107921bfc7034c2f8ffe122c1ed9443028a070ca0e8c47014a50a43fd842d185d311e623825d287612ac01a80230836054c1378e090862304a71ec25913d11ffe1ed9443154605140e187ff155a10cca0e83db287612ac01184270836054c2cf8e3d07921bfc71947ff87b6) (q (ReplayFast.packedGroup 6 0x316c6264c1d8aaa15ac60e4b2d87522cb2932cc2b0aa631c2918c1650715482625691fd89ce13a43fd51198b0614ba79cc38b0dd538f6277902698e70d141a38036985b0e6c1d28a0296cb1b4c3688b3c965b508c5a44acd86220b2a54bc3ad0ded272e07785ca92e7416c3644949887e243620d84aa903b123ca0a481189fa1ae49ef853288a3094c1a641d3a062099a074c547103a209204fc055017900a601480e903a500a60e984510e9e074c22883db0a1a167c0da941d2682027c04d8c57005217a42f2890d079a153c11080db0216044c26686ad085610fc22089490d52506440886cb15f2302c9c886ef10e620dc3dd89cb139e241c4b949cb959a241c4e58a96959b2d944e5c13d2739252631b8efa839b08640e6445188a2074c286859f013e0f249c0939e88a3508404fc1d308a2027c3a7c5790bc9027e0e9809f01d303a41ee9265223212c204fc45103a614342cf809f0dbe204204fc1d30a1a167c04f934127fe08fe93284aa813f4e1c228865703a64d043a784510a1a167c32c83cd07920f6ca0e809f0d9208fc22089ca847f1434378852e813f48cc9dc85f10966122ca12823f00424fec21592ed106a20fc42587ab23fa47ec331867b06121ab4192809f0e324eac5da89db1812116c7a685db1e91027e71e8c73185a2b346498949165a116c171867f1e9a3ce47a4809f03fe44f271ed44517e9272e378814b24511bee12e8e3c88a311444e586faa233109c0118033006a4d9a708c6b706a51bee9f5845103a64fbc37d86bf0a1e472425846fb88a21bec0e993ef07b638445f7848b283230042f883b917f22d24810833904ba2c34412900917c542660198023029541b637486070d91419e02a810d0179382603e81988df71bec22889cb27d536a605b8c97888213324f3c25d13cd1bee22889cb0df60f74a1a46fb8386114437d83db192d1bee6d485f127de50641ed871b15561bec5a04da988a20f6c0e18c971c22271a64bc5e91b52315e0768c9698370ce41cd834c961b1ef441c835318ae185a4e9c13703a126fe286852f2452106c460c05d0895114622889bf13a62bec0e989d308a20f6c245843f0a1a14cc60d81370ca6167c60385f527de230440894190cf61af45a4866324460ce4427824d16192cb6566825314d9274e22881d30a1a122c4e9843f0a6604dc3298e0907b6306c38d93ef28322fd44608b410bea19ec5964e09887e143429983db27d6306e2f490990999274e4df8450908b2f1c0528ab488a3074c9a083db0a1a50742cf81b5108a382483389d309164d04286859f036a306c559848b27de230433d845093a7074c9a08845133e074c2869341283a167c0da802920ce17c41ed88451c12122c5e28bf91566029412e89d308564d442998225029608644bc8d9ca0cf21146004e0989162ca470493eb183717c460d85e898c331849344c1b8442044c08586ad099a19ec2159230908b0f6c0e9850d0b3e4d048338c1b13324f141e48844983714349a0859f036a122c60d8717079241b4422c5f109164bcc46087110cf61b2c331884f108a11445578aa127622a9a836d3ef156a17a422882210cf6446260dc71718064bcca0c88c10cf604f460d506783a614342cf81b5283a2ba438b816515de40bc57e92f328322bdc56d83b108b60e8c0af8e869c134fac014cc97095600d4014802326cd325e06e940a98af10ac58ac1370a652af69618354949b04dc91449798a1a017c429c05b0a65074e4bc8bd3162a19641ed929d12f2074c904885325e64eda429d20909162af433d8bd10bea198c4278853107220a45268bcb20122f2255ed209287638249db4a4d98ae2af49518a4c96ab0cfc37186c8962b25e40e98b15192e2f5497e897928324bcc1ed8b54992f25e49c64c81864a1ab25f6c33f07b12c56576897992f2074c2458b1507ba2be45fb8bed17c241b44ce4b618d820f6258ac1d3139525e60e989cb12f1272621892ef259a20f24e0c4ff18d525e60e992fd12f126fe1ed944692f32704a0c92f303a6122c1ed89790dbe4f1c1ee870d096219ec21384290d920cdc4df89c90be2198c42788390c26276e12e825913c527269e08b611916320463686dd0bea140496549bfa5e6122c5778af315ea2bdc56d8af109fe40242f886db20cd25e69f581d313824a741ed941925e6122ca1d8e090cf60f744ed85f10cc6214c4148c9712f226ec4e49009137d25e60a28979162a301a64bd4332869276e4e389db192e1b6c5b34e098962106c074809b0e260fe41fd80f10d5a043426649dba7a6271e38d8bf29383074c4e589c11c12276c1ee89c693b70f744ed4c3b8282147a4e0c1d31382272e1ed920893834b5470481d309160f741ed86591381270e1cc834c9383270c2f889710c2620f440a89c10e3230ea4e0c9cb1382269c28093078aca10c428e52fd87b6384296ace0907ba50c2913c433244d2c9e59388130a3938261ed8e0903a648249cf4e0987b6074c7048e11924650ec2584e0987b64b540a281d31c221c6490493b927de2aac2f8825d1b660d4c70483390dc62d02708c3db25aa074c0e1943b096200d4019802304de054c904814527722ad412e8e111c1a176c5fd52dd81ba03bc19a4da9896236a48f652d583a60f6c9c39209a876482294ec1d3095a49961ed943aa41312c48f685e91b53) (ReplayFast.packedGroup 6 0x19dc11d8ac69c4b127c2624c559a5a3e7423b8f9e9193232467749c1a5de168a473c8e7138231520d5c1ab0b3d34869de84ac81cf0f740734c9b8c4e29e2606ca3d14d613cc52340e78ca6039a56ac6e9296a1b22560cafd21be2e0a073cac105a60164073810d018210fca5d491b97060ac460640e78c3e2b04169878d03861ab40739233245e130c9de8a41129203cc085906f0cda077c0f383b712361c5ca498afb176628b4129944e92370edca4e8f8312363ba416a8f311a063cb47598e0500c6134c08d90ae9237348477381811c3d039e56082d327de1ab430f861b00b21e3404a81df072617a4277891b0e2e326c8c392890d52030407380eb06420c8c21d8ad5075e513499e8f832966283264dcac105a617ac2a785e909de169c02c842b012a526418e8027006a3ce422480b301e216fc9fa938d0a02362c5f18bb3180e3894406491b95820b4c9f786ad00b20e4c2f484ef03be187c30d878d012a246ca4e8c9b230e4a2435480c101d60c8421d8ad5075e4cf45174c9ba93a246c56082d300b20e4c2f5854f0bd213bc2d3861b012a526418e8031006a3ce422480b301e216fc28b92910d96530440d88730dde31a463f8c37193613fc83f54c19236025402c8449016603c42df842b101e4fd46c5938c9e7300c494b843f0a4e29041db9101252241bc79c54bfa966280a7c1cf831e520b547c55499859e2b1c90f533da932340c99e8f0e989b313457654bd84a6437aa4ac391286704bc364506f81b603642034ac187be0164560810d0182130c19a8313062203bc07580e7087610fc21580950c36187c0ef839327de17a42f58ad5289a153ca4a80372662092c2d1833727ea4fb49c68d8b102e1f0c0a0834e95ab52d41259495006d2b1e33b869505912b061ef8ac12466529c3c683b728662ae44f78ad520de2b1a560c61f0c360f7c02c8ac1244652ee9f78393297316042f554b5868252d2560cac107be2904a5bd2890d595256a4a85d2a513036c06e86a89583187c30d83df00b2025490f86770d261a542e682c9004e4a242599223016603c41c98ac1294f527438b9492958300d401892970f1a529c2f485eb0b4e16fc2a7851725221b2c56094338e2e2aca560cad915822ae45638ad50dde13fca199080a94f07ac2bd8567076e34ec7e38f931f7e3da47e5806301fe024c26c82ff08f61d22944c2c9006a0164520844901b2042c94493ef0bd217ac2e985270b455266a539498a96b0d0c01b54b387ca2842a58c321051d076e28685a303b648a2a57cb8107ca2d22a56cf691e660a6c69d54ab9f963f1c7b48fab1f7e34ec7e98ecd061a189c0fb9004a953083c2034a8d951a2be2a40d48115e5529e15282971a255296a3d8c1ea947403401b81470a61528605d84c8a93f1b1c1c6549d981e526e1d48afc8ad72ed42b58bd69dd3388477481811a4952667ab933d1a49525e37586c8a92b14542d1549395f60e94516549196e60f9459d548f985a27caa46c6e32911522e09381290d9152261a1838ca90f081c2e85485840a101a599c33b06722ccaa41c3b7071552065fc83a714491e6e119879a9fdb13cc7f64c9194d609e4648547f876e48c263dc6cf18f55136932944c9fdb10b42b28feca4cb0ea4932547da8fa3a5e2b68e96a8fb2f242b08ba4a8f715bca3d4e978aae2e9a628c5130955307e74b855717c5126626491ed093240b260bcc170ad6155460f4c17982e157c628547b974a157c5e44e9798a6158460c4e95995e0d3266bce9719ae11ec74a547981b60364204547784ba09644f654758bca17ac2e0920ea8e73c6c79b865f1e5d51c620c846ca8df17c4331546d9a0639ac0ba8ed6a8d7123c61f54698672502aa33c8730ddd519628084ff17b10d460a08350a8c743a427c53d9a7b2362aa30d41505c5517e3f98802a8bb03742e9545b885e4b42a2cc6f51d09515e1fc869b0e1d515690a870c91cf14042818c528037006c4734827904e4042a17d42f06993be63028ef8a8a7169c3895451887214caa12c05f089600d413547bd90721ef41aa834d026e1adca128532a89f01f4681544d965a2beaa25d0e909e9510e3ec873ca8831abc30953fda7fa508a478c2fd11e150f60838303213950ee33d8664a867206443852fda5fa1ee229bc25d0a6d312619c839b189150be9609268a7b34f6493447318e6220d2a15c07d055941c69c090710b95444e04d9112961b13f458649e784b2279a42bc3390dba215aa14c7ef107914de29b8a90a84f17bc43254258856185aa11c5f10cc9507e12e82e122c20d52a0ac7ab107d50464088864a817097496b53ff863a41ca9fdc7bb0eb94f7e13c862ca7a7139c2e553cd89d230bc25853c1904e198a9d8c0350a2d4eae29193d925d912f624784bca74709747a24019906200629cfc6df152d4abe19c8501255d4e5636f857d152d4e4606e85d0a70f19ec2d387faa6cf04bc0b353518dca1c3a9a0c67b07c641ca99ac4e709594c46245842b09894bf6835858c93870ce412989c29893050462452ef89ce12aa96ac42d20a11c7638e87db086d4b36360870ea5971404808529d804200d42244bbb975210b45dd52498bf64922932c3a315b543be8778bb29c4b20648404c5b97ca2ed48408c08989b0e9c50f4c1d89ce17422b3cc1d0ace15d47128c52983b313460e9264989b))) (q (ReplayFast.packedGroup 6 0x37b26c9cde9038e37d256fcda3038a364a54aca7313fe09744f64a7f84a60954594492992522b7c1298a949253096412a8a7e8f0b197c4944783808a0b6c3c182348e8b1e143a247b384361df43d94191aada06440bc81771a750646ab68cd303223372ab6c18f031a05d47454e71aada063c738556d9a1e05e4666556b85260a3c1bc908aaad300bc2255567a916052aab2c11d0349420e94882c88abf157c36883a70dde420c228556389ce4c5aab0c5310a220592aafc241227155762c381baa0b34a4482c555b8c6a1b22aacc44b0066052aaa9c01f2aa5555e10681b8aaab08440b45357830608549a6935715813646048808f1b21426e181909b26f5554e019844aaaa300d401983490839553e0b681771add553604882fd1edf0b5484e432f85fa0cba732ce6b06b239926c1cd8306b236224e2c9c51ec60d847d349c586ba0d6c7b747df8fbe1d1a4c1c98312be09e44e2554b84820c641465549aa3a0a4c09780eb02d5410e0279042aa8f013c0a855458022005c86755439c92293c310519b88f2466aaa0c41b25dd54fe271868caa7b128c2d1553b8b7a167aa9cc12302cd54de1908292aa6b083c0b4553396720e74575510981fe442403f553189a213daa97c05f04dd54b6361859f0b4610a4977552b89ce12a22dac5b501a554a69de86930ce1549e349867284b7096c86f552580be36fa8e7c2ff239d548e10081b883af075c10081b9004a47d2a90c10709ed1d36031874caa3f19b4014831d0cda0b9c166551da1160a4244cc099012a0be444c551b8c821732995c4d30a764caaa8cc10f0bd5545e04c831901e1545626c841308c1092616682c9049219c29bbc12b26ed45b60fe916c8a37103c23a851b0869544e2fe8672aa231a4433947eb901e1faa738c1751ce1543ea8590e0aa1b4af4a85d2ab2479542607f807eaa0f180c901427d84fa18b2a82c66d095543c60ce90f0aa070cec39455019a26189c69a4197820204140cb54ff8d22487aa7ec35f0c41193632694b0a6f70c0c9bd43f183ee0fc211ac0f9046953ee091936a9bc301946f043eb83e20faa493c29b124d53e658890e0a9ef0174826814ca9eb1b7c3868323270153ce09e90e08d4f1b94353870ea9e3116c7df54ef828a4382a76c05d089153ae2e185e8a0c3421c83090e0a4231a649085409862a5022a74c5c1239141d6280813f0a3e41d484354e7862e49daa72c5bd0bd1538e71c8e311a7605bc74554df80b201740f450138ce6404c32850c59f263ccc6e790c51ed1132e04a809b0995537604b809b0b453f467e885431f7d532e35f86c10269030608480c0a1cf03e487354a7975e19f45d853a581c24e9248fc717123d524e36286bd071d24962b185771249192e32586c8804f0f7c01353bb8a1a144484852f981b64eea887c05d02a131ee7af829b1a61307e3008e18910b443c63d46ff9e72524a073c3a31405009ea53865301ce307c44280e70dfe153c9f78c1f29960f7401392f9181d307ea658c1f0dfd532e37f94c98e2e15dc5da4027804e48a4a59c1e30bd54d4e34a94d30d590b7615882dc8dff194c37f4ac1a69a33bc9a98cb88dff0f7437f8ac0a93301f424453e38a1a168c0ee85328dff1bfc1ee871725f32acc86a93ed180e2e0451685f50cfa3ee615894bd1dcf4be433246ff8dfe0f74560cc0f18122b043678b108dff039ca6e86ff110b10fc26646ffa9ba039c9f7802707ba1c5c2fe8ab327da2ecc6038b811f721b5486f87bf0f72211c40c88850dfa1bfc5f1845b1271221686f87b90f92221486b918303360abc7ad86730b4e19ec381402787ba17f4a598ee701321884a6593e32992487ca4c8695004e483c2f485eb0a5a174c10681e8a9bb17f407394df0c42133412694dd0e2e2f545d9842d17895386575842d15d153769f694dd2719537e21593ed271a1c5c5598fb929bb05042ec54db887a53662878532a9871a3c3394ee7a96649c477353e3a99653027dccafb04a628b27bfcf7f1e360b6c6dd4f81a7c60b2278fcfa51f6e1c047dc4dbf8136530a6d8cdb11f02370c16c8f269b6336c416a82db1b7d36c66d882d71e3d3fce06a80e106693fc67f887011fe52b0657e8a2f156a094c56054d7924612c2a6ac9230955534e18883170ce5534618882c8a99f3ccc6e782db1f2542ae07590aaa99b41bc8e354cb8bfa1884355921f0ce6106c18884a901ba0cd28c0c0472301517611d82ce9dcf3b9ca2e94c98d264ef490f4e399c72061c0b88cdca98f17f4a62c6ab0ce551ae1059090a3e700c48f94c6b98d651ac63e54c3883600daa60c41b277a12a2a5dc4af0bfe106c3104e19804200d4a1c4de59c3237fc66281751bc952ce2fe86730cee1a4ca2ec92309513866a278e1919b9513e0b6816f19f143f608694b69f3f197c15c4f9d884e12a2073c3dd294e039a62dc391071a083c0b240e79f3e039c0f3853318b61b0c3104c5ba1fa015c12693ef03ca3e7c07386530a6614d427e86bf0d861b1c286850f0a22153c17b83b704ce08e42f485a7220241fc1c880c11f3a19dc245944f15821ee440c8c5aa89f1c5c57d944f0f7241ac2c58beea89f0d3486f8339166942be69d8f93053e3da283fc0d928b93e7e9f781e529713e76262902d0bd13e0e18f828e9e730ea41d589f2983b30742d14ee986461aa2773c5fd243e) (q (ReplayFast.packedGroup 6 0x57d61ed8df4abe7024418387e4abe3497caf7c4d309a2135c6ba8d771afe57b631c9232abd70a9c14d8d6f06ee35a2925c41d24954066aed9018abc704ac0b25019a3aa35b4268810500d2024caaf95e31afa07cc80c55e3abc657a60f781ed1ac24cb46b155e3aabe01a404984d1020a1d2c3f988332bc5579e9919266abc7134404990db1ace2d4c6ba95e30baa4c8c0438d7301b203746738e9e96a74624311864116a5578e2688801264635cc933847309e9557e17d82fd05fe0c0c6b58d692abe35faaedc473264635caae3c2ff09a601a408380dd09de13a46be8d7701263a046b281f30bba20cc40095c708e6576aae3c4d309ea022493355318f6e01a46b68107054a00fc03f8733216654c46b482ff045e574413f8d7f06ae13bc2748d7d1aee4a14ac7c1fd03f2571c6b055318f6e35b408382a5007e01fc39d880b0e721ed439987e1099e578c31195e51afe13bc2748d7d1aee024ca8a85431ac2563c99683831ac635c40fb9530abcb35b4152810706064a5c19582d51ad5578e2678107222a35dc2748d7f0b5b16b427d55e1821e497c64e87b7054a00fc3f855cd82d63582947c315040a393242cd1d51ad91fc6080807e8f6f11ec2398c9d22ca35ca2e7c2d5052e0caa197d5d51ad208e408387f110021f5c3db8859219a20bc270806908f613ec2d68623252e4a346b5831f251e35c40fd8d61065e0a441bb8d6e865f0aa419745ad88f61384430911508ca57346bb85ad0b9e35f28c8c3092321577e2739580abbb1044aedc0891ae533060488cc0abb30a5caebcd671af25756ae895d3a1b63272ae8c107061a0a7cae7c47b26c14dde2698d78a39b0bfc86789150466359c8c9c9411ad5328634384b30cba12aa063c4b303d6031c6b881f703f6358c6b0859926ee04ac65040c789ce031c06681eb0e163ba4203865d0cda0ee427b8d6b239a200a2e7c4d30b9e21643f890cd1002118ca90840d002e103c25991931ae5173e0f58303020e134c343868b0cba1be4ae78463219a2014a9084fb0966175497785cf0066358c0fb81f51ae235841c1816aab9f07ac206902d0b32358c0fb81f51ae2358418f83830811464e18184d32ac64bbc2cc865d1ac6477c0fb81f51ace35c46b095cf1ad2189c14b9192ab9f0e0cae455cd881e35cc008840d0606041c26980690ea6438c3a4880b0fae1e8425984fb2b9a1a1c31186271ad2477c6b39247252e35aaae6c4b3082635dc206865d25de176c6be55cb8e161022ae4c1eb02d1571e9228d628f6748841e04329865207c43d952a78c6e4a9a6a5d2110d592236ae3888d1a95571e23984771ab14d564e38c009bd72b7c6f54e6396860f945bd4e5b9cb633e477b817b1cc5396e9aa817d0326396aa57d4af181d37662f7862e9b0f05f40c4818f1bb1360606c901a950b2a1416c82d51b0d2a166c082d71cd125be5ea899f028a2bea4b4ca8512de05044b44a85827a04fc54255c58a064f02ae1c5ef278154c6180874ca2d704048b595309c3300d41228e19089d570626985df08f213eaadfc1b90b3d56f620895bcab7756ec27b55bd896a54c432f95bb90061fcc249486d86ae21b2adcc05d02a554c625a9530936343a427b4015802a11824bdc9b1028225ea4bfc141027e25faadbca2504322552adac131037156ce1478394a6af27cc4ed8a26a69b4a8c50d4ccba69a2b049ab8cb102e2332aad8c0212b5f00d422655ad89fe155428f4de98a02247e09f851e80c301846f44911923e4a7c48855ab803a00b413653c1891e4f042c552b985b20b5c7014de79dda05d47414da3a572379a6cecd9d1d4a07246f94d9f8392367a653c79721bd32966ca8da299473294ad58ca305aa329aad5c2d705b23402ad4c0e101be1002ad3c099012e56961fb8becab47026c04c8676ab4314b42264d1f84b2341267fc8b111320ac444e4ca5994a33fc16d8d1eab3f1a449d99510ab3b48cc264559b806a00cc1a448578a06123c42b884f0cc50d7e21f835f2445566601985132b2f168caab859cab2b026404d9186a72f11149cb4b25a52e39243394b17964a2c5a56ec71b15b945ee38b8be4964b10cc5874ac98b32409a141c22f05360a0a545c9fb164a09545454a6780be45ec22646fb8df62b241298a66ab271adc1a650a7a14e1842140c2ff05011f6e3f087daab2317bc9564c59847654922bac57518b1563e0b580310529146e025851aa137041c84d558d8dd20e521e1c33b05620f0aac5c6030ce5562616182c704d54f7e36d93deab0f180c34e8672ab0b09641cc833925ad0df6328958506fa1b22ac2c31f261d560e1ff8164ab03109c2ca84b0aaff522c01b557d871a0e44107949502c93c4e2d18f130b3955ee686847d1e9145ce0109172aaf310fc29754e789de539aab8c4ef09ce47a28f5c06300ca01a466c421b8bba086a888c6f522212a7603180ff05fa034a060c23923d5013602680c095032a74540825913c11cc628085f1086618442478730a987017429748c78a06231a755c60329852b7eab88adf03923aaaabbc2db01f240faabac1250252167aab9c68f23d155c60e58ade9b1f072c0e28d8ea93f1afca4f556f98122df41f28b44a6c313849b0556d81ea01fa6fac31d05a137c635c854a9b47368c6ba4d939b2635a26f6c023203537a66bd8df1038e37fa6d1cdfb038e) (ReplayFast.packedGroup 6 0xbec012802b006211946b482ff060a35b46b580c90196449416540cb9ad20c146b5830b1ae2032c1ea80c9061a35fc23280d11afa487638595ff0a2a174a068cd69060a35ac1868d7f0cda35dc32e830b1ae2032c1ea8d63077203246bc80d1022e1624985876d0fee125c24a841324ce03368f88d74819735a417f8d6d08ca00ac17d80c92bf232741858d71004a49ec6b283051ad60c346bf803105a2100490e83432c4604bc32640c99ad20c2c6b882fb08ca032420383051ad60c2c1e38d7081930c346bf84e91aee13b46ba841309de35f46bc83051ad60bfc6b6830b1ae2034406680cb01920bec08b80310df21a8416582d105ca0ee41ea8d671ac608bc2c4930b0ece1db43918831007e16dc64e85dd2c6d588e383866b0d91585e38686bd0ce157ae3fd83b4abd307fcae483731ae156062328164aa9b05946b05517806a11b287cc1f321f1542632f8d6aa9b335a431d9296a387135c18787e4a06f35c40fd8d6103ee358c0f88d6503b2470a7cfc29f2a1121b608080671d0235949918d73110611cc6be88a521f11c96191806b08ca0444afd84090d3203c200ac01503fe07cc6b88d65062a1194726401588f6040427080690612024406988330ea640dc39987e91f3e1c943138d69149e4a546b38357007e01fcb118d610a8600548b6472581220c242708f9f00d2040487190a50ea61fa423d84650e4a58e46b096231ad221b40b44f9f80d204043a987e908f6119431187252c7235840b281690062007c1a1812f2bd649246b382f104d53dbe94b828f1ad608b45a9c3091f3d220e7408d65203235dc273809b08ca220c6b6811122421aac6b486271afd220e311888321b6359c14b8d69010e412406d961a91073a046b295e91106557c3118e811aca40646bb84d3020201a40358f6f16a635aca6c8d7f0c4e4a5c6b454d981b6139c33692892b021c14948932ea24f0f6c1684f6f89ce026c269810100d211940788f6f1ad2189c6bf831d2a9a35aa7b7c4652a2e0c846b58d7f01220b54a1e4b5381223dba4f0ce811aca040caf48b531107436c6b3446593c211946bc963b1aea03b42408d730b9a18e4a6c8d7e88cb35e423284d11aee58ec8178d748e93202c441446593c259246b28465011e358c104864c88cb11946b494d91afe1d2417f96168e9353646bf8d7902021d242328d6903d6449c14f9616ac9335e4080874908ca35a40f58e810402081464e8d631ae2023c1859127053e53646b696438d5635fa080c101020a493ab1bce811ac91d263118749193a58ec6ba80ed01b237b423847498c4658ec6ba8d7908ca35a403381eb01da58dc2389233083235dc04992670e9158de2328d69061658dab1dcd7908ca35a403381eb2c76358410782090422080c6b88d631afa3594185808f020a590c64e847b21f1591e2399198ac7758ec6b2817513c158ee6bc84d308ca35a47408201040e081464e8d631afa35c4080854310dd58de6b88205041e19346b25625a5220b4207fc10301fe493e6b28e811939119623289e1ac863272232c46504063594075818d2c4a35ba232d64308c92166320828e88cb11946bf94d919391196b1d80d90042406c2328c9d0c9b05d46b04465847209046b5824308ca359410082051ac60f646b883bd0d5635ac6b38d6d05f20b544f0446588ca358406c80eb0c9a327480d802100a20a346b383771ade0a8c42c464d88ca35841018d6501d653640c68d7f1ade58dc1bb920488cb03acb2383572c863274a6c817500fa35fc6b296370402081c11c928d249e35f432686231aea45b42a184df0eb61fa4232564781b203ac14680210472406c64e94d92c6e35fab22c20d0e21590e06c8086ac7703ac89c56379ace0a94b0b54d9a9b235ec931818f04063592a6cd4d92c6e3592a6cc0eb02ea06346b08d6f29b235a4b12c3772c495366076963f02ea35840c68d6f0dea03f40f58063041e35c418782091ac6023c069882d21c620bc1088d7d0e0258eca9f865d1afa358c0f580ed0b0616042ea8f5b0b6e16246bb84b108365362b20c4230a6558ee311862708de35d2b1bd63f00c6080c1008207040a35846b18d7d1ae258dc6b4963b061e1c0404781eb01da1d4c43787d70a861a2c6ba862308dd58fe27084dd1aea58f68178d76ac6f05d46b280652c6e58ee0808d78ac73150c2325637840a35c418782071afa1c0427182011ac6023c0f580eb01a61d4c3e987d70d16188c149929706ae0fc46b55635802235ac2338623252d58ceaa580911ad558c61ab828cac5f04043a6562da4be1162b15c6732b0158a680d8c9cac4f187c1365625851a00c40b356238626293c14995eb1acd58860899144ac3f178c08a561d89a21044249561b80420a3ab0cce8102ee3592b0bc6ab1ad9585631196139af20c646b58091062635b41908d7f00ca0bec07780eb020e135c3a9874b0fae1d94343868b0cbe1be43808d771afa174c2c385991ac6493cb08c3bd0351004e0fd806506c205843f290bd0f16004c1434161801a003c0b0503d820e0bec18f831b1ad235acaea95d91ace252c81e85ceac1f3584b06c3831ae150ce0969432ac170444b04cc9d2c0f044c22c5605a25635fab01c1752b9958062a195ccabff084c385866d0b46174aafec65d05a157ee00e80d5203557e6035811101e157de0f883011065))))) (q (q (q (ReplayFast.packedGroup 6 0x7b4416464381e63a0492f84958f6e4d8464e41a187da00ac0128465023203c407982b71ae203446b480670256358c047812f025a032401987d310fe19745318d770c8612545ce86c90cd610246b583570466427c3c4878b21a21fcc3f282bb03421da224ac465056e12546b8464388ca04b409782b71ae221fc5318d770c46190c38f8d7494c719a424a86c890ff1f4c08c82b71ae204bc09692a71dd11c7e1f6802b004a119408c80f101e60adc6b880d11ad204ac6b180c909b220b40f68d651d02497c3db871f193920b604790bb06ae54d23e9c3ed00560094232811901e203cc15b8d7101a235a4033812b1ac6023c097812d0192045c01980310e0e1c2c3648d7d03f2192c6bb84db0b12034c8718753216a42943fb930b07721da41688d6b22fe427a3b4c65d0c0657fa1f6c119025e04b401983ed0bb711ac6ba43ed80560094232811901e203cc15b8d7101a235a4033812b1ac6023c064811700660fb46bf86272bb213846b695f924f632746b28d79054207b46b780d321c640141b991ad216a20bc6bb83b928f206a437c85870d1a197425843ed806604ac096812f023200ac012846501e203446b492a7173a03cc15b8d7100ce358c04780c9092a1b242ed870b1afa07e40698753105a1fdc1f68d770c9719a4a9f45db88ca102435583731ada0a746b744958e0e0e1c20443ed83f2104c2c484970cba3ba437c85b70bb635e208cc2b71ae203446b480670256358c06480dd099e58641f684951aea04646bf84ef09d235e46be8d7703f244e4942912c823357646b691d5193a0a846b78119235912561f680d11ad2586424a8d6b0466133c06e82b71ae2019c0958d63011e032408b84eb09ca13b46be8d771afe07e42c4865f0ea61da43fb83b910fe577464e82a1053e35bc8d68d6c87db03446b49619092a35ac0958d63025e192c6ba84eb09ca13b46be85a51aee35fc0fc85890cbe0fb4531464b9af203446b49619092a35ac26782b71ae2019c0958d63011e032408b84650c9635fc27784e91afa35dc0fc858901a6438c85a882d214a4c2c84f83b906ae102c37c91228c9708cc267812b1ac6032400f825f0c4e1e4466087e903f2192c6be84130f37139c6bb4495899e0adc6b880d11ad204ac6b180c9092a07e40f68d7d1aca13bc2758e811afe35d46bc8c9d0c4e1edc38f82a11ade0dccae44495899e0adc6b880d11ad2019c0958d63011e032406990e30ea642d441787f706b235fc24a84e51aea189c3cd865d0d0d1e6e01883c705a1192e06e88612c5112560958d63011e032426780d11ad2019c06990b50ea61fdc1ac8d7f0fca433406e8117003e00c46bb83ed05a20ee49858d7d09d635d46bc8627222a58a21f6cd771afe133c04780c900ce1d4c3fb90e3105e197490f83ed0b1235f42758d750c4e1a1a1f6c4cf0066007c24b8495082212cc2258d7286b3133c08b803109da13bc2748d751afa35dc2c4930b082657f215bc0d11ad2019c0958d63011e032408b803103ee0adcb0c864b216a0fb426784ed09de13a43a98d751afa35dc3fb85892616104c1de8359092d0fb615b812f025a4a9c32590b5056e58640958d6303ee03446b48117006600c45ce958907da35dc8ce932f205a35ac2c3961087db00cc15b9589264235d4b0c812b1ac6023c06481f701a235a4033812d025e2e743a987f70c961f4c01884130f364cbc3548d6b0df20ef41f6479b80ce119432e84970b0e588c364866b0f35588e38285d2ab130adcb0c812b1ac6023c06481f701a235a40338033025e2e743a987f70c9642d408b80311afa56246bb858926160ef46b5932f0cba57fe24b84131d2156266b1919d2a7f167c258519d80ce1974336879b8f3635aa748d3211ae92e76990879fa6ee35d2325c2b72c3204ac6b181f701a235a4033808f025e04b406480d31af2134c2688d751aee190c91942b7ac320ada1acc65d265e35aa15bcd7f056e04ac6b1808f019207dc0688d6900ce17ec871882f214a00cc1ac8d7d0c96189c2368d748c971c040688d69019200c4232953f0cba4cbc6b5917506f70d5c0b4435981a235a4033812b1ac6023c06481f70bf6438c8528033238235d4313837b1ade0d64748919d2bb20a846b38d6d0c8f44fc64e437baaaa03446b4862700ce04ac6b1808f019207dc87190a5025e04b400f803106ae0dec8ba828721761b246b5822f2bb24cbc6b38d6d0bfa562493845fb89c213746ba92331aed0ade23282b70dd205a215bc6231afe04ac6b181f707c603446b48067011e04bc09680c9022e00cc00f80310d92180c2fd932f1ad60f6411983bd0c8e0adc15d82d30cbe35dcb1f80d3198242d40d4826b0b0e359c81682551afa1c543808b9c8c8f023c06481170f3e434485a874b0352138426e85871aea41146bb40d18256358c047812f025a0324aff835707120e0c3648d7103ee191c6ba806905f603443018d7f0c964e142708d6b2c32438c3ea9166ac3304046bc4647abfe04b409783890d9200c4323828e8c9f191c32786c8abfb125c1dc95fc8c8b11940b440c9819219146bf42fb80620a3a064c0c905f600c4146830f1ae203241c183711ac235bc0bd9619193957fe018828cabb74c2c6bb513988f6576c64e464b868604ac1c180ca8c8b032417d803122710346322864a81970f6c74d83d88193) (ReplayFast.packedGroup 6 0x58642ed82fb824235fc03c8d6103ea023c1418d7500ca032426784e909de1d4c6bb8d7d1af21fa417d42bb824235fc03c8d6103ea023c1418d7500ca03246b680ff06b21d4c3f482bb09d213bc6bb8d7d1af20bee20985432272118215dcd6d01fe01e46b081f50192023c03283590ea620c43a590d101a235a417d83611ae20d5c04181211afe11948958d7d06f635ac20480d11ad208cc1418d7500f235842a181f5019200cc23286f90b72161c2c48d770962197488e82ba86f70a0c6ba80791ac211940908d7f1ada020c17d835701a235a41b08d71225635f42a1802b004a03c407f81f50192023c03283590ea620c43a58765022e00cc1bd86f90b72161c2c48d770cda12c21bdc4652512102c33683b92bb50d6603c8d6101a235a417d83611ae20d5c6b68083024235fc1418d7508ca137cae58d7c85f70a0c6ba93771ada068c6b880ff024235fc0688d6900f235840fa808f03360a0c6ba80650192045c012802b08ca438c85e90a50a8614ec6be8d7b09de40a4385931b251648746bc81151ad6220c8ba41a3810603fc0908d7f01a235a403c8d6103ea023c1418d7500ca0324012802b006211941f6874b21c621bc33581a30eca1fcc3ea85431ad60ee46be835905a203c432e866d1aee104c24b858720fe1be41f7408381fe04846bf80d11ad201e46b081f5050635d408b803308ca03bc191831d1ae235ac1b083bd010619ac0d484df09b2161c6be8d7709621a8c2e9412181a235a403c8d6103ea023c1418d7509c204841bd8d6c824304840688d6900f2358418a8d7106c2586417d4121ac3201e46b080d11ad20bec1b08d71050635d427081f50192023c03290e3105e04843138465065b102437c868a85f70a0c6ba84e100f235840fa80c9011e01943a987e921c642940688d690c4e42ec09ac2872bb2005c1178d6d08c6359c03e864682430a0c6ba84e101a235a431380790336532c6b081f5011e0194064811706ae0d0c1c88135072e13f4b0c90e30ea642f485d90a50fd21514aec8287002e08bc09084630f2650aa068c031065a034407f8e471ad9034619683ed00620bec18c831f062635ac6b88d6d01a219aa17dc32d05f50fb6141879e865b00c4196831f051a0dc41f6464f8e1641fa1f6cd6f00f235840bd954f249d0cb6b0c86231ae218d431d83ed050635d46bf84e100f2066ca658d6103ea023c06481170066007c012802b006242f429d8d7b065a35b4872834315aa0e3c80686f50b010cb603c8d610c4635c431d8d7f0c6a0fb41418d7509c2193c018866b1ad6068c1dc82c905a60a0c6ba84e100f235840fa808f00ca032419641a3850635d403c8d61011e07d408b80c9217a14ec6bd85431afa01943a5876507d6068c6b281c322ad19ae1418d7500f2358404781f5022e032485e853b1af6150c6be80650e961d948d083bd03860fac8ab8d648c9f07d4b0943ed850635d46bf84e100f235840fa808f00ca032408b8033006211941ab83ed1ada03fc146954b0e96438c0778d6b0eca20bc1de81a90b0e19cc2588d770cbe4c2c34691d31af914e609881330c9d0a0e14180791ac2056c03c8d6105061da46b483611ae21d6464e866b0a72188c1ab8065019200cc00f8025005611943b58d790812100408086f90dca31cc31986390d9235fc0998d63011e1d423b5c315063635b46b580ff053e33023b4c6410a711d6600f90488cd7007c335871fa0923272335c4cf05060d5c03c8d61004a00ac018846502ea58fc6b28d7f24b235a41b08d71064657c40784539806611b2141c03308da46342758d7d00f2358426781fd1af2040408b80c909ca35dc04990bd0a7235ec03290e3214a037400f8623203632740bd8d6f0c821bd46b4858122ea0a1414185111ad60a7c6b38533209635b2321c64300fd191614f8f9f0c87001c13f45fb8eb245d22edc0f12bf258221f6c313006258c20d0d0bd01a30d5c14840838ed61f541b0916680f300cc03c8d7f01063a4406880791afe0c846b481a1063a35ac00f80db062e35b415b909f06ae191215bc29f2c51068606880791afe0c846b480670256358c1918d71063a35ac1de8233062e35b407f81a101de023c064811700661e243c590d10eca1f9415d81a909b2197415b408380f235fc097812d254d01e60d080d10256358c047812f025a03240418d6d06260fb403c85db206a35d22edcd6900ce1384b0c874a80f30fb43c480d1010635b41898d6900ce04ac6b183111ad608cc0d0808f019217ec3a585db1aea097c8ea80791939176e06880ef006611c21f6c12b1ac603440418d6d062a35c41888d6b077a0c4c6b48233034203bc0648117006643443b282bb0352197432f82b78b0e12c46bb40838256358c06880831ad20c7c6b883191ad60ef415b8c9d006204b409783ed07b228421f6c2a91ade0ddc148863f2ab50ade06880db235d020e06880db003e0adc14f95d9193a020c6ba437b81fe189c48a95d6856f58fc07f81a10256358c04780c901a203bc019846508d235d4313837b2175068606880ef01b604ac6b1812f025a00cc012802b03f207b40fb8d7d1aca35c48148e8124f60c7c6bf8c9d1ada35a42358d75023357446bc40d1825e04b401981190bb606846bf83ed00560094232811901e203cc15b8d7101a235a40958d630192189c27086431aca)) (q (ReplayFast.packedGroup 6 0x1184b0083570c86431c64e413583fa00946b0413385fe0c942748d7709de35f489c80930202133c07784652b8e327401f95310e9a07cc6b241199afe13a46bb84ef1afa44e42098093045a01a408084cf0022119413982390482359c6b582fd05aa046487187e511e21e84866924708c2118c33096010a8214f42a1912f1ac20eecb064119ab1e07f40ff960e81a3545c42c40c9802211940898d652c0606346b783770c99031e2fe86208107106474e4079864218ec41040258022560200bc1fb2a99004e0f9928480230a0c6ba93771af2004408c8d648023068400980d11afe06a40088d7d2c3204d40998d69050635d403c8d6100ca0324012802b1d02539c3db8c9d1ada45c400b87e70fd2429439d815b0c89005e1418d75026635a43db802b004a03446bf80111afa539c6b681a11d0232748e7862300f235840648065026a004cb0c81a922e213bc0418d63006654542308d77002e166406384a8834303446bf81331ad200446be8025005604646b28e8129ce327414f8d6c823301e46b0801f02ea1c7a068c0791ac2007c08c8d6d01a235940ba901d193903460688013002235f401281191ada35e409a81331ad203241418d750c4e00ac74092770f6e327427392dd250e0a6c6bb87e71ace20bc17295090d0d03466bc82831aea04cc6b486272c3204d403c8d61019203440f78d651d02125208cc2831aea04cc6b486272c3204d403c8d610192576406881ef1aca3a0408c8c9c802704d40998d69050635d403c8d61019258640d08d7f0c4e004c6b883151ada40f46bc41a1826a04cc6b480791ac2032408b8323063a35c46b581fb06c244da09ad619050635d403c8d610a7635ec0998d69002235f40418d63004a00ac09a81ef03f635946b88e810bc6068c64e8d7f034235e4ae88d6d263a49da0d0c5e301b603bc81381af044504d60998d69050635d415b8d71026a0c5418d83231ada35ac6bf80910466189caec9332826b04d40d481ad1afd04d603c8d61026635a409a8357056e35c41418d75002235f403280c908ca1d4c3eb81a122560cb46bf41a186ae189cb024135856e35c41418d7500f2358429d8d7b026635a40088d7d00ca0324012802b034204d46bf81a9034640a43a582851af21aac22e8115050e21b215bc2831aea01e46b081331ad201940648361034204d46bf81a90fca1d2c39b878b050a116c22e82872146190cae98d66850f04cc6b480791ac2019408b801f04ea1c8403a871e850b01e46b080c900ca1f943c590cd026635a41418d7521760a1c00b822f08c6359c03e95d2826b06840998d69050635d403c8d6100ca032431381ad0fca42ec866878b026906b61418d75026635a4313867b002235f40418d630066009401584650122024c4848d6b1aee139c2cc84b101e241fc33793d6834304cc6b480111afa020c6b182831aea00cc23280ef034202440498d6b1aee0c742cc84b11afe174c337862727ae24220d0c1a11ada036c0998d6900f2358403280c9003e1f943c581ad1afe0c746b582b7213d06b61418d750192189caec8284834304cc6b482831aea01e46b0806501920c5c1888d7f1ad6189c04890a122e904ce0d080791ac204cc18f8d7103f658520d0c0111afa04cc18c8d6b064235fc04880c9062635b407f80791ac2019418f8d7103f61d4c3fb81ad21c61f540778117006211940d081fb0ba61be40af83ee835b020c6b182831aea161c2cc88771aed04ce0418d63026600cc00f8025005600c4146828f0c6a2b520d1c4ef0e164a2a0b0c4e71591004601881611ad2068c18f963102c235a40d1831f00f235840fe82831aea150c0418d63026604c40648117006245b43ad87e92c3242f40488093002235ac6bb846707aa188c9c282950cde0e1436441a39ae20a0c6ba811700f235840d1916d0eb61fa43ab81611ad207f42a180650192586485e95f32c69068e0b08d6906ae01e46b081fd00620a44b0a828c82c301e46b0816106c2068c6b84161850635d40d68d7f0c4e01e46b081fd0a86032408b961902c242f20d1c1a31ada0a0c6ba81ad1afe189c17d85a700f23584232835706ba35bcaf5840885f70a0c6ba80791ac2045c18883151ad635c41b085fb22d906b60d18d6d00f235840fe82831aea150c0418d630192045c23283172c3206a485e82fb06ae0d846b28d71022610040d682208353020c6b18033006202440498d6b035235da17dc1a31ada586403c8d6103fa0a0c6ba85430192045c85e817506ae0d8464e87251ae1068e00f81a30e3d0aee3368df4834703fc03c8d6103fa0a0c6ba85430106358c064803300620a7c06886271afe068c04880931ad635dc18e81a989d219b416881b70961068e03c8d61019207f40bd8d6f050635d42a18117217a498c090c35722f903468fb954508cd020e1418d7500f2358403280c9011e07d40688d6906b235b415d80ff0c46020c6be854309be1d4c3f48467002e103c8678d73053e4c8c64e4083850635d49bb81211afe068c6b8870b00560d646b68083004a119407f82fb01e201e46b081f5011e019406481170e961d941bd835708160ee40d4858720fd0dee04780d11ad201e46b081f506b235b407f82bb0c4624546b380c921760a7cae941a386b235b40688d6900f235841b081a286b304846bf80791ac200940158465062e) (q (ReplayFast.packedGroup 6 0x35c40fd801501e6037409a8c9d02ea359492f81131ada0a7c00b8d7323e235d423d81010006003c8548f9e802f01040cf84810e9a1ccc00790b304fd005600a8135193a11940128d6103fa07bc6be8d6506c6498a00acd790266005c6ba8071002a01e46b482ff026a327414f80ff002211941358d6b02b635cc0208481033e1d343998093001e42cc6bb827f09ca0d5c928828682b7005c6ba8419002e35d42348133002e35d409a8c9d002a01e46b4829f01fe13946bb809308da188c0ad91cd1ae109ae6bc8133002e35d400a80791ad20bfc09a8c9d053e03fc031809119821f943118737033e35cc20c9321213635fa0cfc04109021fc20adc133002a01e46b482ff026a327414f80ff0022119417d90ba826758fc6bf80171aea046631c927281a30d5c008846502b65732036c01108ca0574aa640179af2114c00a80791ad20bfc09a8c9d053e03fc23295d1026611ec2698d7f002e35ac04c831d01e201b46b080d11116040603187e50e9a45c43c5800702be09fa068c1fb020235c200bc0791ad204d464e8015053e57446bf84530266004400b8d71064603440808d61237a025c6b181f9220235f2080c32308ca07d40f78d631aca025c42e80f081a301e46b482330122134c09a8c9d08f6005417f829f01fe018c00884650fca45c43c5827f02be553200bc0791ad208cc04884d3026a327400a82ff053e03fc031801108ca005c3f2878b05f609fa00bc01108ca005a03cc01500f20c8464040cf80be589a03ccd79002a04d464e8465019e35d426980790c4618ec31f86351afe0c0c0688101054a0aa46b38d6f065e42dc90283770d161a1c6b8836d1ac2197438086c903f635f48028d7709ce1654889410181fe04d464e822300720024020803f10c235cc6b387e70c3e08e43da910b04d503462698135193a11ec07f87330e761f8440585ac80f3033c6ba8015064a04d464e8465251a359c01f82a504461ce43da95e5051e046441040159ada005403c8d690626033e32080d080f335e46b6801500e2119403c80cf09ae13446bf8d77062e026c07840cf9ada590c6b6819f050635ac1828d79020204d464e8063019e02443f2878b22ea0d5c03c801500e2004423282851aee026c0788315050f0adc6b842859ada067c1418d6b060a35e40808135193a018c14280cf80f20a0c6b582331ada0054038819f08ca033c81b831501e21aac19a809b1afe0b4c6bb865f232101e61418d6b060a04d464e8079054235bc6bc81011ada00540cf8063099e13ac27284ed1afa35dc6bf82852bd207f46b042858cbe024495d4283826a327403c829b1ace0a1c6b640799af204046b6801500e2067c23280791ade0a148948283099e13ac27284ed1ace35f46bb8d7f045e024c994830d214a0c64867428580f235bc6bc81011ada0054038819f026a327403184651ad60244182894b0f164294184828501e2133c27590e31afa0c66af493091ac10a166b5809b115e0a146bb43099ad602440808135193a018c18b83151afe35c481b91c2850b18cc31c86791afe197c45842839af235b400a8071026a32742329129209613946b98d77008212048b54079826a3274008846502f6553200ac2831aea067c09a8c9d08ca35e4080847b09a600546bb9115219a201403c8d6b013244846b486ab09ee35fc933830d050a412c14d8d6680f30abc00a8d771aea04d464e8d7908f60a0c23283091ad2392403c91210cf21e146bf4309833e04d464e91150fc643441198305200a1aac6bf903716a60c5488142fb86ae0ade1b095cc802b0a0c232809b224235a46ba8135193a1aac6bf8d79061a0a1414d8d67050e35ac00a8d7d05e209a484995130c3e1334977428786224d1a142c135193a0404ae742839aea4b74169819f099e04d464e86ab1afe35e417382f11ad6359c1188015232235f432f879a844711ec3f8419f9af2067c18882e7066906beb018d64833f04043558d7f033e35a43138d750c4648cc6bb8135193a35ac0d794711ae506be26e84812b79067e6bc8623252e35ac23286ab1afe0c240488313104206bc6ba8135193a293c6b3803f051e08b426780630022040400a8d7d09ce35dc20992dd05a63dbc1ed83df0f3a1e8c86881b90e461fdc3a58d63033e21da0d7c31301a10686845828e826b06846bf81351aea06a674e8023209104d60d08d7f23aa35b4aaf8d7902023a046b280251ac207bc03284d32646436c6b98d6708e606a43f290cd026a06b46b4829710d906a604888a51ad60a5ca6c41a1a3aa35b40d78d751af206a46b495d9034106be0d780932c7906be6bc84d723aa35b40d789e11af906be6bc810109ae00946b0806523aa35b4aaf8e811aca07bc2ee913d2c7a579c6bc40818c82020423741ad89a611cc89d41a99d02359480c8d7709a647540439323209204d46b680db01ba35cc01080230fce43341818473051e20bc40295210c4632820d0cd7506063a046b284d3020206846b495d50c4e359c99487910f161f5c3d88687065622042e7865d05a635c46b583c704e106869bd87b1219a04d626980872646412406d8d73004211cc207828f0c46118a099cd7501ba35a409a8d67026635fcae88087193904d617f80690202133c06e801108ca57546bf84e909de35dc6be8093082644e409a90e310661f948528733219a) (ReplayFast.packedGroup 6 0x3f9a441d36f1f7921fe35e86c506b121de0a481471df10c7e18f82928fc317bc2aa87e090df08644ce471da852401a2fcc5ef0bf21c72436c5c523911f863f0904e8a8b116c2a248658516092a430c33d06cd21762bc853090b3116c6a848318af20594091812f0a6105660ae8159215920be32c8446905b01641c947e98bde10cc3f094128fcf478cab547e1a54a204a3ebc0b5093101c60388ff48fab017c3e9d5af04dd1ede30992c10eb51ed66f38d308f630a5cabb47158b8e16842ce820b0d7e1c523d1c0f10b8a1a842d0859d23ae1afc36193db0e2a490c33c479f8dce0e34ac183908f3b57d417c479b83c608923cac52d0bb51e4602e95a08b9f173c5428d848f1747cc7584229822608a23c4d59b08491e1613c815f06d106560af81948ed70b1c125476980ba14b482681508eb70cec1a94757871e0e4418f81a08eab3b8c73a81751a251d4618f82948e7308946654733891e209c33147258f2a0aaa390c33d10c91c7e02384350fbe02a2352ce110c251a2e12e88370f76564c309468781921b0ca9e466b8c9219da330cf0f1e520d84735464d8646084c38591a88c8f04f40a089908c8b4264306905d0042052a321c33b1d2901e62fe80c9018e4b9c11d805705da01e231ac63b2a6d17ee37285c10d4a1c322a2c6d91032210449c418b89ce062a2a0c5410a8a29122edc05d27ce11322e7c09d150a399c16d8e7c8b73027416b8f7e8b5b1094234459b863e468a2bac0db234d15165198541085a28e22a0ca31146514f616d82d71e1513de4bd813f027a2c4a26dc1450bb1133e02c918a892f043c97444958dca1c42233d15d0e211196107831f080111761f28bb488b3136c92e440b81aa037c11343ed88664eaa1ddc12503750dee092820103750db6085836380aa02fa0cac13d073606549fd92bc86b31094236432f84b22af2196c03505920b3c18e8e4e835f09640d7835486571b9436f865a8633128c8d543098c16032217dc2fb061233b414d8ee086130a9414b8cea85f73b54674829f1da503de02380f7038e495c0d242b787aa4322146d4610c250a1e2e4828584264232141c6910e1d09fe347950684d71a548cb41fb8da22f620d7d2c10c29064612c92d68317106c258417f8ade15d20b0c09b09ce49d20adc15b1bc63a240c38cda82b7056c661817b1c5d056e0b8816f1a7104d610693d2826708348484025a9c600940998ddd0312334a099c17d02e632e2090c6bf0d8e0e3a038c88d09023542037c06f00e104060c88e5a81ff05149a1852481af158c37740d184261742066c0370c160b1c064c4a30ced01e605e80db20a60b2a036c6c50d7a0e32012ce3902fe064c0c5401789aa07fc4194015864649e2008c14f1581003e26a80fb096e16240d2876d216a1fdc3a18491001202a2006c105237d001e24e91e8800700946b08135193a116400180150226557c6b64003800657bc6bc4003800e35a400180251ac204d464e817b1ade0dc41d64007800e359c117800d00221ccc859827f000600540798135193a018c068800f106500460038d67026a327401f800d004a358400a80dd02ea359492f819f044603346b94007801a00946b0801501ae04d464e801102ea359492f80170e66067c6b980070f221e2c85287e900da02440498d6b18b235da036c135193a00540128d6102ea359492f819f1ae603cc03187e5261201b46be91db1aea11ec8b78222800f003400a80251ac204d464e81751aca497c00b8733033e35cc02f800702f635bc931812104fd001e09a8c9d033e35cc00a80d701aa00441168007006e088c20c8d74802f000c09a8c9d001a005407980632166003c41980d1213e464a007c091011e003c6b58d6311aa09fa006c0251ac2005409a8c9d053e03fa001c0251ac2005409a8c9d01fe000c09a8c9d001a0a9414f80c91ace08e46b4400d802a03cc09a8c9d00c600946b08d7103f600343f2878b10661ccc00180dd002e35cc03c8d6906c242ec3228d790c4601dc11185cd1ae901e600180251ac235c40fd8135193a018c00a80f3001a20cc39980171ae6036c00884652c06359490280791acd00360018d71004a358400a80db01ae00440488093001e35ac6bb800d1ace08eca928d730192005c39990b3020248146b4410186c209fa064c01501b604d464e829f051a35a200bc015026a32740088465033e497c0d7400d800600946b08d71026a3274152800d1ad20d8444d400dac66000e6b880031ad2005c0648d73002202446b58241012635dc00a80d72a4a359c0478d63001a0d5c0128d6101ba04d464e81011ada045493180790e661d548f88d7522da35f42f1816080f3005406e8078820300946b0960b002903260128d61002a04d464e80c901ff581c6b640c9802e023c6b180931aee02446b580251ac2005409a8c9d2c5a03243f08241002a036c94b885901fd032609a8c9d0902005406e87331002067c15492971ade18d4374836d0d9254842cd84b31f39005e0128d6103f6005407980db026a327403188330fca1ccc8668d79002e03246b68d73033e0a946b3931f251a03fe6ba8623035903260128d6103f604d464e8063002a03cc419873301ba035c06a8011002e35b408a817b1ade0db41bc80711ace01e6af0951b1ae901c611c924a802f005409a80c91939000e1ab80251ac2)))) (q (q (ReplayFast.packedGroup 6 0x43b438686e724d9105e5b783df294a2ea42808ae9131a06740a29077101a205c83587790b1a105c84346a59026205c41d87c30d492c9e817901296072c0c950497792ee2e8a581d0bb107d2b9600d94e927b928ee18d82491f3a41624bbcba5164e2eb44bb8ba922fe2ec24bbc4330dbe1a448c682830ff60f8c89b82af06362b9451d883512ee1f248c18b00947710cc9b686191476096458149778a020abc3fd85a7106a41ac3e4858b0b1a460c245819d04920f7c4bb4ae5970e2e24280936d107a2054291814115c944de8d591372a212c9e5938ba2a31b423434b86e50c064644ab94b2797522eb48c68ba50a0210cc5d98bb128f62c9a8c9c48f25c146365d28691231a1b943019573211a464680b8f9d06f946365d6843317662ebc3f08ba6a2ff10cc2478731270e4b828bec03127613e7635f8f9d218246d23dbc1410f6d1aee5b78ae9175e1aec5d34079a2fa1afc03c517d894617f433b83cf2a79033621c8441019945d605784c8a2e311149818532818b031496d8057018d01e600d83dd2b2a17f403c80c908860b1c1e590a88cd316f436186bd0b3a19a48ab516f8c361b22066c01b089654f40db80cca2db0d1c0a5516b8af2459a324c01b0c91459e2de85e4a2bb1a74a8351578b7a1c323d1c4a50f4544ee09a8670a2730fe4351870ea26f1824a95512f8d3a4bc27bac3d5037939b609181649ccb50cc0b2466188ee3dd21aec66106ba39947365075861a41d221ac40f086944b619d9358a247189c7e951219dae3cd42ee8f30a23b33bc69e85dd1a71384e7098cb70536380a88bc4771dfd413e05282e28aaf155c8275115999e0a5c6664e73853639ca889cca31b6205f42e7510b823a161c0d251038a8634d279bcf371e59340614e8d0099e705dc67950ff9e5a3c3c79bc6271e6d006e99d801a8bf31a749eb45f78bee17e2874c2a51a39439e36483d721054396274870ca19f19c433b831d2105330618d8cc09bfb5554a9a9380857317bc15c4da7827e56b26d1c3f705052a2e25b885e946f1c6c51b46fb8df62a2a6c6cd8d1b4507160e281c9038e37f20e2c003038a369a6cec097272536366ce81cb038a3632861d0c31b9a041c6e050c381f203ec7c850bb8f560b7216ac2d51b5513e685d84f88fb712ec0238473081e06b43ed84369b2f02340498d96a18316542738f9c8027177400946cd8da21b3285ec4d1096e13d485dd0e9015542de8068532a1672cf45f183a114410fc60fb83f1077a1f443b281a6a163140c5e550a98d92428e28a8513006d42865a18c010742289a772c70f0ba53ac626b84fa8c2b17ac10385e4860b3ac4adc8620857320ec3f688470c2a122414d862e846708cc18282b89ca339440f681f51cb139469b98e509d07182c16086729c5305f47724cbb9c5234c40b88cba9c5305bc0bd8e2880ff377c741818719a900f603f8ac1007a000a84dc4e92a09425e04c934aa0f7023c88b401389a20414009913487a7082c1e995b4a0eb03d49b0506d8bde096430a4f11a1fe1bba548d10107292806014921686bb0d74788406b80d6013cabf45378a6e280412a82591521414626b93c2a0974ae4001503d8e1e539c38850379d1205b477a47978f2e0ab23f5c4c91c8a1312399c503033a1cca243c55320a21fac243502781ba03b4110501d8bde4baa80cc6e70b7a1c42803c4a323d11a9e1fe86a6a00b16b43284fe585ee13327cfd5790d86488a7b7c5590a0616a488f4f2587be267a6b9c5ef1ae53c2e5168ed384320e947694ef9843215a483a4ee195e225d40ce8ae29dab02d497d4ed3827a43849fd8e098ae6382274ac2ef05ee188491786769d2309645124e7d8e362de23c3c23521821e1a733c69d23d1398e00e95689cb704f44c64e539e663e4c14b8f689afb03ec6be4e4989d212a2723c20508cd38e665d817d1bbd32b60bc8cac9c23025417c4b19a812101a4bfc97f136604f458c4de78056052a0a9c0330046054a6f0c2af1d55364612c86429aff0cc43564d7d896e134486c4d7b8c6617326bcc6c50ead35deada9063037135d619d81909ae709643db4d719d52394c0ba8ce09adf10c407f4d6d8f1a4c8c2664d6b95ea0e945134d699c523bb40b68e829acf0b4417c4d65aaa614ca6b1c30b060e3d526b0cecd1b9e071c8624d4fa7060be2437c86f17ed352680582950642544a6a3d2ff0b391d6e29292ab0eb533b6955835299bf10b407f4cdb9cc6300a660c6c10d8e5892650c12d212d2d7628185b30a8d1b3636986cd16b91cb6281872c993b0414ae04c59893e566254ec09115392e7626b952096a707dc8734b1389b2337a564c4b52c39125e035849688cb134cb23438387061192560c03b2ad92af618a9484910b1bb4442436d83c20db21bdc1d506f52a160468d90838308240e04a6388e63782527c3432929291626b943c94731b849d34a3381f2430a1f5c10307d528c60b9944e910b1b3444248758b8e21d24f0c34120d925ee20c9640929740bc264493d8ce219dc2768f249273042c8f741358b3204d248ac05b20f523c60a5814f00ba48da46ac03302ce0e041c4842491630f741ef94d0915f016420d84c30895229607c893c91371664816488d863a19b48ff488b8d7e42c2038c071111a11f423c84751a9101c6038888b090611fc6a7488b9fca12146a3407180e2) (q (ReplayFast.packedGroup 6 0x55ac1c74937867e084410680cb07291f9e19f83f70dbe15e42e1901f10620e543f380ca832b15743bc86df082e2a5c2bc83dd166e06544c6455d882e1de449b855d18462eb450786df0a1a22541418b2723520ff482c83e12a2246ac362860b137e0a3c37a879f003e051caa9801a8abb1de449b855d175a308c5868a0f96de2ba450d8a0f17620cec1d292d6961b1b7c348929f05061fec1ff91f4926f2eb420b87790dbe24dc6b98aa115d2286c59b9585176124de5d6855d24ce2cdc5d38ba915d22ebc49b8a1a95431a441418401146b0c54356455d975a308c20b87790dbe15e48b5874f0cae407c1cb8b6f231a157451a8ba715d22ebc5d18bb11542283c19d86d9161946368b58579231a0f822aec6910aba0a0a933d2f324324232611c77907be2eb432b8c2316dd35ce2e3938104163d6a611cae9175e286c72d8d72832b2e9c574819517552c062e58466946b28d45808d751845498e36f869105061fec109925f8d224a7c57249378a0624da586c2b10be24ac4247884f161a4eb26b2d00f03760eec6b24b278d221b943018b272ae5497615893ac904f140c41350ef86724d623ebc5c10fad2c4633485bd14011de63bc8bad21de49741ed8bb3174e2a8457485630da2097409e8b1106a949765d990ef0ef22e9c5b78ae924b3158c368813d29f1209e41392b08ef3404c3bc898d175a0f7c92c83dd16de2e9c5748aa1274609743dc87c510c20f8c846925ca4b30e8c5d94779931a0f7459b8bad07be1b9c3bc9259211a2dbc8778aa115d2097492ec33b26b22eba92cc3e316de43bc5508ae90676097486f87b90f920efc1588bb08ef31a44334877914770a0c386855d947644da0cac2190aba065292bc19d25f9494661482f8a49f20d44259422a4971e8c298521d8a1a48a4a9d85bd27ed4866109921593961002909c63b0c6255f2908c713040a39da738c20302d1395e73892111dba05f472b52119ce233a27d8c33b2815372e9088dc79b9612dc25a8dc69b973ec425d8dcaa42337347e284b91f65334e73f8e6b054a334a907d46b212248162e187109c7b1c4471e870ea3f731cc36450b784ba190a802d59b0b59283e4ed8ae88a931b0c3639004882f2e9420b8549175a2eac85b856915d20f7432b898d175e051450d8259247e20f441f88150f86283a8fbc3c7226d47d62e580dd23af4b746a550b78a92404a00dc01b216d425e00d90969b3b006c6ce50a9803642a2851c01b2145245600d8914a07b006c81e493d803624f243bc01b10ed19ae00d866a82c3006c0b051d38036484a135c01b04d5473e00d9524802b006c00a4d4b8036352a56ac01b15a9473600d9218a387006c90851bf8036539a6dfc01b1b7d46f600d94a2a36b006ca2a51af803652d2639c01b18e5452e00d914aa35b006ca024efb80363bea894c01b25d1449600d9128a053006c93b500d8036494277cc01b24f5314600d91249853006c8fa488b8036483a434c01b2429218e00d902881e3006c0784037803600da3d1c01b20191d6e34882c30eb515265d384ff175a152420b947d07ba263409f851f102620ec1ed865715424d345d746a5909a210a2a4c417175a2ecc1ee898d0a922ba40a28ba728f656b440b87c3273a2cdc373941929d216f45d487d70d4a2a822a4cba308662e9c3f08baf25e642342d383f70a922cda3add1370e191aee996838e8aa3006ca3a4417974a2eb45b786bb082e46b42a8875b1756195c5d384ff17622ebc2f886d91df24ebc574475b80361b7c43685bd22ce1c44a7a92f30eb654ec38a85130a2a17a4614936b040a47d437a84cd1116586c226475b841606e428a8d768e2b16f4a9d8c510b4115465d68b6f0d76105c334871517562e9c2a88ba3143626345748433028a09643ad46bb974a46b41ef8b6f175a1e8c5508ba717622ba432b84ff0be20ac419d8baf0d761b641f1886320e62144a1d47a3882e2dbc8d687a3175a2eac1ef91a90cae2e8c5748ba7175e4e24219833b09fe1b642f788688f47006c36f85bd2566515238ac01b0d224a7c25187a323521c549ee51ad882e464480951a98d22128c18c8e6104921af48d3c31b05054686061810d0d59467681786508f47006c07780dd01da1e8a8cbc69121da1c3435f86bd0dce167c9219510a32316048b3517f80361b9ca2a46698d2216f48ab866921da1afc3739511248654ea77cc98d15d2051491e8ba699db0dcca9a4977a3ae16823dbd22728cd105e5d287b7082e2dbc5d48bab1df2263220bc01b0f6e105c36f897729d20f843eb87fb29ea4e042f48c290d220ffc8fa92fa8faf006c95a85c3224a1ab434887d7242130a636f93811c8e17a23dbc41712ee0f7c8bf8b6f175a2ea45748aa104ba195c19d87b70ad233b23dbcc290bde1eda8bfcb6f175a46342a7917f1751463600d86df29d24ad454b85eb0bca0794907849907fa0a0a8bfc3df15d20cec550825d19d941de96092a299db14040a08c3b99da30ea352c25d028a1a9483b50bb8d2e196a20bcba5082e404a843c2d11bea0c6c387501397662e2638d8baa8f4b55cc32d441796de25dc20b8779175a2ea4a528ae917622a8412e82b127b210ac26684c5013a122c9a487a523f50e4e2f285eb0932042c1c987eb004640b23bcc6911c9e1ab43bc85c108d2196c1958b878c06404a3bcc6910bd2) (ReplayFast.packedGroup 6 0x37d637391569b4f20dc42692ed262251ba622c4990bc92d1e28685050836168a583c195160d10ce5de843317992ac6558887096630c843874ab18bea540a4edc9db29f9280e35a85228f6f15543db49db84ca006a44fc6c11bea0f443874785a57e1b22397c8470c5d1a06a3290b08cff166410690ca8a0b14344e08f5a88bf10cc8c9401980320e8e2bb8563174d006600c8b4708be0e8c36986ef10e61eec00c899d07362be222fc3a30da61bbc43987bb003228ac1ef8ab113862be21b4c43b1c490cf612c8f44803300641b4845f1302280c1d58a9315b60cf409e825306aa1f0c329887d168a1b3c377445f86d20064932833d14062a4c56d82530ca62d141ee86cf1e222cc219eca0315b60cf45a1436980320f7c56d8a030756260409e83db16622d94a7c433d84b24a8441f883b0f8621e4128c34d0d661bba0cbc71b1449006600c8251032d096e816802884a30cf436983a30dde21cc3dd825104b62ba436986ef10f2211c43987bb0cfe194c57b85f50a090cf61d186d30dde21c43e288730f76117c12886d307b62b8c33f833d02be0da4329868088bf094432987c508be19fa282c27908b618ba22fc3390736057c9e4427d8042412212dc9c304f909464f9839b12a9006637681970e5e0f741ef80270df2194c2ea86d324ca1bbc43887c510e61eec00c825115c62bbc57b833d0f09094619c89c3154e1e1455740198da61bbc43888190f8a21e442388730f76227c45189f31422278c5148a1b14423114128825b0bea4ab422d845f0a0a0062480c149028e4732430d2952a6e1ab2397c3df07ba1b4c93286ef10e61eec376871b27d62aac51294bd16f11a0613c8af684f70a7c7c541978da6499437788730f761cbc13d86d324ca1bbc43987bb0e5e19fc40781970d02191c95e468192ea369c57641978da649943778873106e4bb421585f10f761cbc33f868110e21f1437683db12024fb4571886125a6065a480c7bb06725042397d2650da61bbc43988370f760f7c340c681144e2ab44e18af48d034a842dbc9db26ae0954541454b976e123c5e5450785622de21b3c717178d09f695e813d12d509ee57a839b133100660af83670a961534283850303fe00642db419796b21bbc43d872f10e220643e28879108e1fb443988370d0210ac9768bad17ba2ff4481890115ea116c801815f0bea09f422f92ad06ce18bc244854d032e141c282827b00ee07fc856468196b21bbc43987bb0d0217c49ec867f27a62bdc1cd899aa7a721e4423887127a64f5c574468197fa1a0457a53d996b21bbc43987bb0dda17c41ef8b0d27b22bdc9d18aaea7b321e4423887127a62bbc9ebc45b27ae18aa340c5f527a519fe577839b1325117e2fa867f08be18aa13ec5f50d0209f29ebc67b10321f14546815f06ce15341f19452a7a721cc3dd887110224ab29c3d40317e53ac6211852e926f0fd449b47d78b7a1f5a70cc1071d612d7636b8b5c847308e470c532989ce58aa325c6c30c95466e082919a8437041410d52bf8d824e1a7bac52b26510e6e1cd92be9b2f082c7ba4cc1811e365a1e8c3d1198132861bf8ca0a787143ca28415980ca05623d8c2ff0f610cbe1d3832ea0a30c0c8284a6381f6298a2dcc3250b71040e08195f6801b07cc0064e1980423862194c1030651003e0fc800e8c9710a432553bb862655aa8cdc4d32335086e0f9821a8f031e0413048458e2e2112975c6bf0a914b9e97384ab01da055497553878d8e4e1ca9d53b18d92107429594eca4831c5c2b548a5811a22926f8c3e510c10d9e0af8df106cd42c68588bc89c8f391c38842f385e649029d7c211041e1c429d6c1b50b453a9e01485a09b3f171c90b4d938bea215a6c7cd931b1e367c7534b598d9e2d629d5c0d92775246e48d8ab4a74f016c01b539d8e2e2d2a9c9c0a51b55497619e925c96b31b443698b58a7231c5c4eb4d478d7a351a9c4d2e724514e1e2de83d30e214dee9f08af4a6ef048c88049cb81d6272a94cc3b72531351e36185bd1a8e455a58fc6d10d9e2c7a9b9c6d10d9e2f7a9b7c71b15554d8699091c10e194d36a8991870d4212a29a5c12f071d4d1e1fe869b26254ca6094910e8eaf1af436286c30eae048c0b280eb041e4ca29a1c0eb23fd211642293c4a67716fc2f45333a52e52c4339532f8d264c5a994c601051e01b298fcd3b1c62060477b4c938b52324a985cbfd179e2f745ff8bbf17d213fc2fa93c0a40b4174a454c4f8dce0ffc902456f8ac615bc62752fd8cc619ec98952f18756289a090c12103414bae7ad84e725cd4ba62548035059109261248674a5cf143478949f993ce27e295dc0d927214ae628686c8a5570ff407852a587e60fd407846bb867e1aea943d36b07154a1638b8a2ea297499c8a5527b8ba208342d152798d8621dc29852779d1205d469c52758992167405790a2a4db0cfc99f86bb8d76032a267c4c5099e1322933d4c30a61495e83485eaa3eb495c87051e9867e0fdca0c83950b864cb40b283d900624cba8cec301002d46360918390987713fc0a28c3a984746bc3644ba9966e0e8450d4b0d8aba2eca507c71717691de625386708abb1c5c0ca8bb488bb2cdc22e8b6e882f46748f442cfa5220b3a0cac7790dbe105c2ae9457032a0fdca0c908d05060f743f38937067e0fdc36f90710a1a2d5482e8165072a))) (q (ReplayFast.packedGroup 6 0x4a148fdd323267944be96d90e90d22539c334857b225d1a4e3768019018e17f4aca843d088a546c51986929f8f3bdca4c95b6946714341f086eb23f51a4e37680192a36031c222843d25b643a4a2683af0bfa56541f094e718e61a4c3559497262e3e4c7998dcf1ed23f2c7e382ff052e28caa8dc019018e4b6c2fe8e5d21d21bb4a2683af2a221a44a73866907c20f3c766c5831d995256a4a921ea92f149ca4b5517a67a4a12a84d1e1296e0222a83d2dd0d59030e061928923415416a6990f6a9cf487c35692dd262d526669d8f3305360a947b48f930d562c924ebc9bd13ae116ca4c4ac785922b1aa63d4d1298d31ee63d8f28a9c7405cab954d9832e28b244cc0951e322262a65d17d211522666d88898a9471aaca5150d3a1a61b22a61c4c9185217aa869c24b0f45427e1ff92aa8467427c8698232a96b3a042f54d2992ca291c05289ec9a3322b468c82971a51528e08a91c2a9231a443728d689d9b08947b48ef71b9e3f4c7df8ecd038e189c4cd47798d221de220bc5fd0dca1a7420b524fa49e4a82a29c7090e162b923adc2c329461d6a930cbc51816123c5f751d1a0624742859c41324c22c4a350c6a30d4203c2179c05705e504e609c872293574a4484345018a0226ac28189ac98f33e6c00c4a0780322d224dac71b140d140628084ff13691b7636e8b5b0db22da236ec6db0dba31e25d4c6812922206c43986ef21660e845d494530a8d524640788230a4a162c5e5545388b62d12122c2912a960914a884c638d2246ac33886bd18c54d4634885fd2a264d4c9a85451803228b29a8d26f183e0b22897c2251b9e3da47188ef72b6e072c4c0827913353e6e34e958b225e4d4415f94909a4f0884089893905f1315662a8f9b1a4d469e221862098c709c48d38db898a7116ca294c1998a6318c22d8c18a7bb51442f24ac7a7ba2b1a6dcc6911b720a0a90cc7fb243241ca8c3c6e7071e44043884b31a69a106c8c34751aaaa119a14ac2950ea22cc2a51c6bd2a2152563829216a923170c2004271a02a09c43875475840a1c426ebc2050801182633986750c1212a26eac1bd041659126e1c5c7035536e68d1870c9957375c6e18cab1baa374cae88db8844700fc11153e18952558c9f05467989e470a3f0d0fd017910ce376871b271e4d545ed84330fc22fd2a32c6ed0e2e4fd486a848f178d503e017844d09950cb6324832d006d3c9ea0795a2894f00dc253866a8ef33c9c04c86490ef200daa30c5cb21d95156a9584a90e2603b473b5451a0fe4b3aa1dc5ef0c59503e36194dca22f1a74372912f0b361c3a51dc691147537a65f58bd11bd2266a678c9bf271118a6678899e823f047c3148481222d4fde6198c11091e30920a9c52d02a5397691991690ce137e627785d28b9f173c0b78ca29ad3180c20b49cda7ee32aa4dbd233287600d4a284183936e116c4e6415382a627ba0bbcd691bf2060c0bb8dde9bf337e40b88e5ca59f185411085ea880b101423743e596720f945b84cefa81e33bc7ec84791fad33be23a847f1fb932ee96790a30b3d1ed667787b51ddd01fe65d807e836306c428984a70b4550060779400a8a717bc31584a1a476184a196c32d094151463048ac6a89f2f9459e83e516e92ed65da8717176550f6a488bd699e308645fc47b588ee3bc20c6c7b519e206340bb8cd499e339740bd8cf0a87711c4990923301de0922563cac70ce150ce01984a72b2d4f8635087128943128433b4c1d983a167a66cc88327c23362a14c61f0cb5509623b8f48a7ef4fdc6ea54238a5a53daa09c313261d331e6638c9ea7974f2c53d5411a4664c8490f4f9b890211ec7cd4cb599660a5c65a540980661132697cd2f1f4611ec7d05405895a4cd48e454038ba617a25c3c68f170d4fee31a86aca7af4f5c5064d8f8c021882663cd8d0536363a4a1c943198d4fde242847b1ba54f76a9384a8a1d3552c31a951299af43a4689415799ae4f740ab4cf38c3e509266cc11f19e605dc0abc15719b14da602f844aa6b715dc9b4419383263da40be8e748327064c0bd8e7a8e9b58bc3a680f51b994b7e75595130cb5331e7df8cc71a7543a67b1847b1ecd3d768178639243d3c9e33986750136192278ccf1926b6343c14f8f269e333d748748f18a15f343c7a7847b1e9527be02e844c93d327bc38c89e89fdb111c0384f799e5a11ec7984d1b947e345e38b8a3c8fa7187c3e942a18542346c23c8d18854311f42428f78853b42bc68b829d054234ba68bcd1d05523d7263ecd1d1ef611ec7be4c17982e31f46328553186519863308d168c7b18f42d64c138e2e304a7b9cabf15963fb455d4f0d85520a9c1508f0c9abf342468684731a0d345e68b8d1a9aaf4b7c9504d179a2e11cc68c46618cc2120423d8f728cc319847bc4d239a46357c32f8d569a4f349c2398d28a7c305ec9ee8cd699e733cc66b53dd890211dc74c53698ac2296a756ca5b14fa16cc532488391064da47568d389287250c69c84791a69250e23e8942a7b7150c7e153d9a31249cc3fd53d782be296a9e9d5352aaa1c429e5ca47091e29929e4d3c91f694da69b484731a654d969b28fcca79334ec23b8fbea6233e0c1c84487885a121a969d3cb19f14ab63eb85e8a2f318548bc50cb8ac62ee2858cc4f0dce400c2de915712ee13a42558715006606e2801c3f72031) (q (ReplayFast.packedGroup 6 0x565406385fd088a10f48d786c925721e8c59882c7058228ea144c28906f31c6c5de42898dda1c6ca1093eb286a2fd45f3813d0d9e17d424794f90dde2de443983f7109a4bf2062d4c90dda4fbc38b80c5110a1bbc43987bb17062bf4a7989a0818b149438b80c90dda1d5c5e380c507b6221437788730ff210ac1449465108a12fa144c0c50a4a10f411f844507b6032419f88950a1a14143f68a01275a0f3c8e680370b76092c95c828907120de44109509296e41a40a58cca8eaf0edc3ab49678b0648da3f6c1b7168d17e61db895c818b53240648525018a1bb41db9285018e111482485fd2b2a10f48d794990bf214b4293951315ba1b243558939267a1dae1c48cca8bf34a5c173933c818b532406283e08b0b17f433b932f2a25031629280c7088a1bb487a90490bf203142c185848bf317f40639521298219dc94b9516818b14940638445209243d40629595087a03248d785fd257251242fc80310ed60b1c0a583892a261aac7bf85cf209517e6a248525018e111482480c921ea17f4aca843d110a1bbc43c87ed018a00dc99981b7283a16fc38b85f90d5609acb0f94ce8bf3031c2159513058a0f1c1c586ad024641a46f585f912cd16161128fc68a972bac77092cb15e1149679c947b0192152c56f852507b61614376938f21624dcc5e98b7317a22bb43408ab10ddd149637680c90a962b7c1ed85248b0b51ec4eb86d109fe1bbc439880f14d9149606393470a4a19a42c24adfa4822b7a631c4ff2a052ea6281950296b31c5c5eb4addaa261aac17c49d795de1a744c9454b8dda1bfc376854b0ace2b722a5c6ed294a275c0648adf26e61b9c85894e90dde52ec439880f1bd21a040a78a6d08de2f245d28bd315da152c323845b1c7d2b7e37693ed271a1a749e24adda7d650d434e938e94db147428f94e1028a2634216898e8b0b08940639323076e1bfc2b385851f8d28ce3738282940b3e7433849fb81de423a4ebc9d707c203241fb80c7253a17f437683b726661bfc99195170d560f1ca8949d781921bb4063904d253a53dc06285fd076e4ccc37f838b246242ac10182090b02529403090c4936b116c4d6c8ad1a323422480c6c3120214ca4aec6c31af121969c49229246e106c9734305a9160c123bcc25f244915261a08864859f1ba474d82cd202a0b3c07785488eaf18843ab94fc8d635224880838a8bf3331c4eb89a681931ac406485f915ba0e9c4da45f981921ac41ce83a10bf11ac606486b1032d032606486ed07be006406380270e8b19a489746b181921bb432986b1004e0f7c1ee8019075e565406385fd0d221a346318445225e12942868669232e370c09a86ad29a641a4afc927d03d214b42ad94988d6303241ef80c90dda1ac400c46cd8dda009a358c02707ba4d4234ec1450d624f4437746938bf61a743728e6722ae4c5a346c6912a2517e638d89fa8a0317d48af44f99e6634ec1528f9284bf426497340c980321bb4063825f087617f42809399087e56542fc80c928f613e2064c4a31cc2032416080372146168c09890a9254e1baa27cc6ed289a0064063850104be17e436686ef10e6203c1d7843f08560f6c201868d1f5615ec2ea8f29018e10fc16985fd1d2a252c7d38dc5008a12cc7d484d301f613e2346d43d1b164fd22fcc5fd2b3d0986130874510bd1386a27845d08b655ba12fc0190dda513487483af018e140412f932309c24ecca8944e18d56545a20bc78d23c20be2186cfa71f5211ec698425f84be105c00c86ed1a361a4a12fc50107b600642fe825f1eba445c2fc425f8032105c063929d1a9217f472e904d0d261be432e86ed0d2219a43bc83af289a15ec0298f331ed23efc7e99499045e138412f830d0c4e465434646938a0200640638b310586006428080c71662006415f85258d22149420d921e882f140400c80c707b6105c2a78693243a156a349c43d0d26006220bc50100320f6c4ae9117082d257600c85010bfa0f6c4ae89ad018e1bb472e83af289a43a4a8886910cd2465c17781351d9926b628685fd1b3e52542d195b52571257600c80c7087a14041ed8693a69a0afc292c69128aa487a280c65300321a4c280807907c1140600c86ed0a024fbc2fe95110d221ab49a9833507c20f1c81d90ec8a03140400c85fd018e4d4c87486ed289a0ebc29291fb20d20cd483f85e88a4b4a14280c019018e1a4c1f085fd26a610fc376944d075e10aca888691078e0f3c90f86ad21da122c2618b5920d2495c2d3854f0dde21cc3dd880f1046149428081370dda2d645d445019bd6140428e858b135914964ae8adf0a4a281495e89f492bb25746c589588d2700642fe80c721d21bb4a2683af2b2a1a4c2a78a33183e41345368d1b250a159c1f092572a4a014c99e5257a9a6495a68dc6690acd29b600c80c7225e548487486ed289a0ebca4b4a338d2600642fe80c70dda565421e844514da28cc00c86690ab529b600c80c70d2643a4376944d075e548489794e723f61bb468d87170ae229b2a73c019018e44bca9086930a9e43a4376944d075e17ac9679285021e4cf2897c69129cd1a4e3768019289a0ebc0638693183e53dc826912f2a364a14a2683af018e56541f0952500a61604a4c5525894e36fc85183cf0b45548635594e6aa37006406386ed075e513434994f7225e43a4a7386ab292f) (ReplayFast.packedGroup 6 0x1e342664a05886210bc5db49a1803a503a4c8c0eb01da1aa2492c3f7267d1e9604c8e10874f155406683dd0dda00640668925256a183c4c887a5074e180c347957326a61ab424e833520fe474a4c8cb270cb5249637680cd003224949f747a589461e92492d29b21564b741ee91a924aa51820b0c16121c9209e4138e5503fa3b3a413c1f503f23a323dec78512291ede7278673058e00da3c2c03527c91cce2519388819b4994066466b855e561a066c0cd0aab006437683838c1e196c0dfc68f27663aaa0d9d2b50946414c2648059016a0bd417786ad0d0e19ac0d9826a819b033400c89d70c1e0e0a066c6ed27de06fc00c8adf07c24ad430780cd0e2e155434786032ae61ab49a9849d215641a4a0140cd8a1a033482945638cf6369a1d3c60f0cb50e2612e8f1084ff1f6489a41bf8c1e06fc1bc81bf2a66006413f80e7049a2ce419c9359178209a438b8a6d178d09fe57581bfa4ca006438b83a701ce09340df871b04d209fc1c48b4106724d644eb8bf4871300641348a6d049a1a443348e83104e09b402d805f0a66158c19c935917a20e245ef456396760e2459e427f80324e7459b833904fe4d6460441bf80321c5c07386ed15fa2b6c9f5866904d24a0c1d789f313ae1d6c57b91e71dc206fc96343a792ea0ea44ba871701ce09344c089a106724d644cd9435003229b413440e7818a039c5df80e7018a271c07380c515ea1ccc1d380c501ce2f7436889990e2e1edc60186e70f0a2fa42b192590dde2dec43983f72832208c14185a7118e2ffa399c0c501ce266457a8bdd26f61ef455692590e65209e3618a048f7b0314073899926f61c5c60182d3014a006437689990d2246845a18af517ba0ec409e815f000654e46c447b7979e15bc34e473387b62dea1d3c3a7144d1a862d995c48d27313c37386a10e1a4c4c2e092aa81cf3ce4073898f15d6432c5dc8925027a1b4455194f907b62dc21f6c6e7189e497a197c25505c1039e07386ed065e0cfc34986e707ee0fb438d9419262613bc39989370f6e4faca1a908d0b96143495c83db2a5a2aac0cd80a50d16097443987bd0d761dcc2a78a4d03a11ede07386e70f0a506449b83f726260cfc0628d6517da032c18e91e88e67039c219c3f714650fb619780e70d260fdc37380c50e66506498985a70cf64234141843320061a049b9882707da2f445e995c317950fb60a287b707da2f82413c9910f6e264a399c32f01ce1a4c1fb8aed211a2bbc9b987b68d270cbc062871726fa4f141ed8ab51562152e09e8cbc865f152c3498733018a0cbc19d92d704b2255455892ed107e1f0ca79432f8be2261c09e832f14211cce4ce8b7f24b22f822a5c69315f217c407386ed118a25d4571871715fa1b9c2a58aed104e2a0c9f58c4f0f0a53a46288aef15e21ccc4b6c67b0d59209e571871715fa1bb49f5878515de2bc477088268a972be44b6871b106a2bcc83590b10a951e162868d470f091a4e32e80e7018a1bb457283e10e2e244456e8259166e2cc43494b378e2e2e0c598cab10c851a4e373865d12221c6c3498b7895cb197407383e10e36244494286e70d220a0c1ff8ae514492b7657e93eb0dce1a4e627869115c9039e932869301ce0d9c59c801915d6096419c935913ae2f02536d15d1f351a4e34980e7018a29b412c833d0f7e20ec30c8ab1885e1572536c019018a1bb49be89d70cb52806173913693af3aacaa594908d27039c00c80c50dda1c5c5a583af15b6096438d8b41166e10bc32d86931e55039e0738a1d0dda0ebc00c80c50e2e28bc38d8a250d2228044eb865a940325549ab89e323424e4a4ebc3db18f11556376939d27da30242aa8ab4924b09741d4813d0d160d5443987bf0dde20eca2048ffa252494244fc53124ce5564297489d8a1a50ca303c247113d0cf61cc833c8a93181c2a448458d864ca2325c4e90c951fe66b08ef68fdb1ba4909475781aa49d23a2c10521f103de0f680f68bf30ac4949455584ba43ba2a8c5f52b890e262aa869c87071bb432d42899a0611dc796419784b243ba064d59b185d03163298f39018a0f7c14480c5032e032431088ff120103262a880c9018a0e240cb83dd268e0b3437683b7088a412421e8389051203141ee80c90dce23fc8d78583237a186c018824b2762461c1c18024832f0a2406283dd0dda159c376871b27d64dbc0cb8bf516f2094c3678f108aa303141c480c90bfa1b9c9a3868d0d220a0c338870d07ee43041ef908287131bb49f782898512032406293470712153c492855087130e24062828901921bb42fc86bb10e61f2c3ab934707ba0f7c6279323076e1d14016802b1fe60a3c3cf947f267a0cdc1f1889d19fe0efa3a2c43d088a1b9c9a38551235e149c8b745f981920a2462786e7018a1bb49a394e90b02154400e802f01aa50e497a85f88d774dcc37745e7a9f644042f3452581f642f21c4c0c5018e0a241ef8744858305bc72f42898d9a031679c83890ab60b04062852501921bb41c482890b0614349148865246e499c3f6814a897f116c6e943898192149406282c10dda313c8588757088a0e241f083b7264612fc04c802b1a4e052c0b28cca897f10f422286e729d2313c9a380f118a246bc25f86ad0a22149c2f2864f230d12fe37391af22dd0e269a386e707ee47a41db86ba8583032406286e70a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39ac736865121563ca45a98f208ca3083c736461187ba0b32145c1490516143444a921b0032184456a84391c490a2e14586118d8617b495a927910ee14cc21583df0a9e052400c811f0c2220fc41d87c310f21bbc35986d107560d34577428ba56a0a2c90d83a715aa10e49e181e709990a2e0a4860f0d8e36a495a83a70f460a2c32893cd226519466d492b50f4652841ee82cf04d215220a4c3dd02921ba41ef85b68293180c34795731d56183c376954b074e194493283af116205242969049205e34f64418b0c9163183c1d395730d1e49943018eab2a9634f4299955322e635a43728dbf00a6473c37683af2a9622c4a8b4d698d920f741a44d3d8d7e35a2328c9bf202e194435f92670a5e45cc8d64ce39a6e34f42c48ce2990f50c40528bc496bf321c5af827914c9380e6e391771c061a4434780270cb5380e1ee92710d5937ee96e95289bdf3d7c6988fa71b8a41d47d64de58c7a11c26e3c3dd28b92da61ed8b35075e513479283df16d240bc2379471084611b426280dd01da2d7c0118b51037a067405f8dc71d952da65ad8b69169e116c50683af289a379432d8b511bf6380c7968def1c230a6c14b8d3523c23e32701cb5b16d2116ca2683af141a37ec796860105223d8c14d82971a6a47547c64dfb85ee187c6e48faf09763ef26f2ca0d16d22d3c5ad845b075e513432d8de505e2479c30f8f8d1ec628cc14f8d349bcb2d3c5ad83af289a28343298b6908b6308c3298f2d1bca37be4308f629bcb0a6c14b8d351f1a47845194ddb84aa28322b1c5630d59366e12e91a49b0f40142344d81910e517c74f40cfa2e6033a68cc0db01b210023a8c20f0ea1334637385d2910f134425a88868fc7042426347db835a1f8c39f91d904aa1f6a667d17d206133360b38169003e3602658ccd11962333414b8d190a76333a666cd090a763332658c8ad054a0a7c9af4cad840a081c9c049278312249c0be8dda946337946c38cad1462366a656cd87195a32c26bcc42526c133466bc853b1cd239cc6684deda97e28ba6f4c5e32a46167a6f1c189090a05f46f14cd59c7206240b98cd49b4f552c94a82f89b47007ca0449e793ce289a6cfc0db01b210048384d9980e21bcc1ac4d8b9ba63d2c16d8fa09b130c548394d2d88f234b26bccd191e4535ae18f953720e52eae10c8baa9acb327c0e2847b19493586237846d01ba37b220ac415279135265f0846c9a8f338c765847b1d8d32a66e48ca908f63732693d099029646bc8c64d1ba31249cc3864d1188da3efa680d3651a7919be33782f885130a247954cff8686418a5a3c6bf168d137e7b184df1ed529e67178e2b08e638b225fca3d14f2296c694935b097d32f623792732a0d30be30d861f23de17949118580823f30bc08f4c4d989a2f520e2c1c51d5e07146cc8dee996f3e0ca5890728c031804131862099671b0c9cb87a2823f047c6b54a8d8dce186c5464c79a6961b22633c5a92781314e85592dd0ba530be32c86fe8473550c11c828e88474624919846d08461672611d23328e2131260ac92507c130263719318927b1b9c34882830d1a1c3490f83ff07ee416427385958b2a172a352c6a50cc924062fe8e6089cb139449e45658aca305244ec61b1201214e28685fd257222748b891ae84df09bca97885285530a3c8be81a0854f0a9c154443b8876110c8d74a8d888a149c21e8c22949b36fc26449eb8dd22932290d42d0c310e963e4867b260a460a15cd1e32115061e0a28a50823f1bfc0c3811f072e1b8c37b85790a9e195c5468c0908620e9457782b913d5061e1cb86e3023e1bdc2bc86570a9e287c50d8a2908624db441e87ef102a288427f845b0a42061c2444a8d874a2bb2544ca23074a2bc24fccc2f12a90ae69d4845b0db20ae20b8cb4d26d9047e0b8860f13f2065463383df0cae08949ec811f185e0e94577807d043227ac22d871d19ea35b4575411f93e60f7cadb83970cae4f641128c670c1e065480f8a211452255422d871d027a28746fd8795023d27e64fc871918cd27e651783a515f927ae1d28af685730ae440949e7943e10c450d454d95f209644f5438f93f2279c12a8a8882f7316c84a928d071e03ac0b2411f899a13143c69233023d05c61d5865718ce05c40bd93d90c1e065413483a500fa2bbc57b871d08b62bac6b68d0882f7319c307826918120e9403e8afd15de2bdc36b871d18a6116c575867b151a393c6b6846d1a1105c61cb86e30cae1bdc633860f04d205c49ec860f032a153c5108a290db248fc38e8c5308b620d450e867b10321fec6b685a702f634220b8c3970dc6195c37b854f18ce28bc4f98a1b144228a436b85ab247e116c41a883f10321f0c2a6937102e20d4a633ca25074a2bca617c3a512e930261d28ae893d72be412e89ea82431b8c090838a8553380c1548cb2854f0a8c1538cb685330a647868d0119f90a661518299054e34425f0d09912f52f4e0188341230d2ef6732905d02c92ee684c93c2976f30bc2574b4b84ba314a5a3c6c30d8e55f259bc837247d05ee0bd854c966302cc1f04ae5891e472c19d93ec8e3b10bc38e901c93bb30ec4ee4add9e7a3d0423d8d5e924b1b9c4924ab58dce368c51d4ab18dce0fdc9364a6d81661262526cc670246316a4fec48b0fd516deab9902f170d0eae30785b687530eac1d489fc9467) (ReplayFast.packedGroup 6 0x3854aba823b274d104600b8f651ece13547cc8f5702263b8c20881811c293e662108eeb06060bf479d8f6d1eaa201484d873709662b04193885e9b2f071c75b441180e6036420840179ece135406c8f99100a200c39b87dd0fe61cfc00b8f57021a044c0888db51dc612dc4538e15082339b43aa40179ece0c0418182fd1ebe3db47aa84111b6a005c74f91810b0e16240e18d971d6d10460848d131eda3bac7b380831ec2010425a819f08222b2421b82a5249d3e667758f6701e613d425b84b51b6a3d840868f5706063e62000cf671ed613540008db50212042c79d8d1300c63d9c26a80f310023dc683d8f9b0ea93cee7758f6700cb03cc27d40019ece3dac26a8eeb01e6037404680011cea01940fe8833100213d425d8f3a80033d9c7b584d501e6037406d80d500023b8c08796211a263d5c0318f711f3b41ec7cdd32d1d6d3e660418f6c9ee33bac7b380f3100213d470c84bb1eda005e0418f608017344c01d80631eae02347b384d51dd603cc06d84b70a4a13d499282d305ae20041678f5520f6005c9378eb707aa3d7a000c08d1ece3dac26a8eeb01b63dc43ec800d00c600040058d1302223d5c8178f65096e149424982d305b60b5c32e8f0f23fe3d527b8ceeb1ece03cc40084f5096e3d768178f649e1b38544a28f649dd73bac08c8eeb01ba3db47868f3ba3e23d82786cf0d1ed63d9c26b80f30902344c0888109021e3d5c6da8ee309763b3c2ee94629e1b3d9c26b8eeb01e6037406c91db205e3d847b284690902024c25a80330046344c8128111021205947718f571b6a39d4767830300ca07bc3c74eeb9ece335c7b184731dcf4c8c7b04ee18836426c255844b1eaa197430f92471e1d3b3e11a90db1e1d25160e181c71d6e04944a24ecd911a3d5274ac60f03293a4e7368e749d1f1d540c093771c293a3606c8d131dc639ce3aa81811cda3852734ceb7265a39d20b1cee31a261d540c081631c29399e36f87fb23461c3a677c25d19dd2a463738a912701398696090de93eb1bd47d0495992b204f44fa4c578932315c97d4e5f812642ca72ec5a31cab4cc48514e3fa01a425c7724e3985ea132271bc0191815129e0db84a6940720545014e3585fa1d12719cfd527b63a3a712cfed0329388e4c894b7044135667be8fa3053e356270bc985028a2d5a290c1450a4132c66588f189c0f291c58782531575377e2cc952a9ba3104425c8459288602a26d4c52d221d319e2818c6698fb00848dd4ad195a231f467b847919f131f623d847d1e092b4677f8cf5090a3c02150c2a118f92a562c385c8897f3c6425f4a7f94fe2a52539d47714e529fe5398a7f28ee2a3a539ca7314fe2b426c1c2b11dce43826b4c873049a4ada677d2c321bd32fe1fb870e993742bcabd848508f23422450c479114232fa61bc50f08d213ac3a7931c8d4f17ec62786a701e130c60f183e0976f558c2f24bb5818a2eca4bfc659176915ae4bf856b1c61283e1db8883141d2eae2f491452905268e1db888287d7245c1f542e58d560b94a89491b9f4a3d7c7d38d311f16010417f8477053e4422458c26504c600da43bc3ad0dc60eda3acc11f18590d6e6c1835b06c236d23a8cc7307b1194636490310262473a31fcbd515f603fc4cf428185020a0c36f868d0dce43b427386910bfa026c213863f04761ab49a982e52052424c133952b00b625e42de857b0ace51341d7931e8c7f0a042fe8691084e0a0c36f868d0dce43b42738621262e171c2de929b224a0ebc0898583095b05a408044299e6234e47b38fbd1f9e0a6c64d4427884e18848f086ac884f44fc3564281a11a026c31f80350066106c21484270c420a0432c84e7266a53542e383db18a212b49a3928d28fd12b61a486c90e0a1ab2140c6210ca218fc2138033282e1c4c01484e9095a0f7c14090c701b256fa140c659289a0ebc00c828111062eca31fc63f0955194684994d50c7f4bbc27487128a0f30c461b867d18650a06329923284eb4a5431f941282ef0bfc14b8cc8827305dc09c83b682ef08540428177010e412406c801f02c904e60428139010e085406c81770eb2059209cd0db0272188c3c686f50ea20214043865102220ddc1408877030a141c6e882751e7521de0018e2304ea381a140cf71030a385a13ac22f0f620a5c14041398dea09d409c47ed87564d5c57a8253155909d63c68215010a194499681e882731bd409c82150bd504e61d686e30272013c88690430296036c01881272b6504e637a83ad10ee56dc3c6865106ee4c8c09c8e371c6a38cc2ef847f0fd904e60c28dd11ee2019c13b82750086072c04681851fc23f6c25d91810e821cf40068fe323121f747ed8cef1fbe10d4207813890ef266c10c8bf48fdb2eac4d14751810e412404280d9003e05ac328c65102da05e471b46519bbe061474945078dea021c7cc810f030a3baa167c29926790a2e36f95550ea24e020a4c14900321ba41ef83ab07ba1bb40a48019023e183c13483b7059e3c6c145871b26de141ca10428b82920064307828b0ca209a437683b707ba0b3c3f687172646554c731811f1e36246c9a392f329d244044458cca8fdb006408f860f0a66489479586c7176e1fb4a39855d085e2f0a328c1490032047c30781c30dda0f7c1ee81dd03ce078c13483b7010a0b3c1d58d031e3636ac7598ed702ea)) (q (ReplayFast.packedGroup 6 0x15f2002c0051d6e036406d80dd185236d47b384bb011a043c689806301aa40a47ab80010d8a1b043638eeb1cca39d40c9816f03ea178c70a90512076049c7b681a31ebe0c0400582d305b60b5c7878f55047a245482382c90362371a005cf6709763bac046806320a23db400086c101b21b147328e750076298c6be8f632bda3d92002c0d901b603746148db51ece12ec06a90291eae043c68980010012217c39e80050fb2178c81d81350b0e002a002cf69000a064a004c0010d8a1b0436380db05a60b5c004400b9d3e3d92004d0e71ea900160c492451c2a0cfc8ee40018002344c0028f690326062470a80d91cd900060028f6900023bac7b380f301b204240878db51dc6177c0058f61097600240e181cb038e385475b894507763d942c384d104fe3a7a004c1091b6a3d9c0058f61097600247b181111eae3bac8c0874710162e740d48f6c801700247b180dd08323792004c1091b6a043c77180051ed200047b3800b1ec2002425984b71eca106cab18ddf0b0e3adc0e381ed01ee069408b811d220239d207bc76d10163272004cf6709a6043c77181091b6a00147b480011dd603648cd8805100643343f9873f114e385407b800908c214ec74940f7821236d40878ee3114e385407980d90152088c0e181c70b0e02b61dd8eb68017043c77181091b6a3bac7b380f30976011c8cd8805100643343ee873f265610d428d80a91cea146470a81c304550016000800b1ec602b46da819f035a3d847b384bb02223d5c77580051eda2e74401873f1d9d00160348f6709a612ec07b8f5f000a193a07bc10f1dc604447ab808d02061cf47674005808e3d9c25d840f09a601a4775858701ee3adc2cc8f651d3e1fd43ee80051d2a10da07bc0471ece12ec0878ee302223d5c77580f3038e410407b871f0602045c08d85191ebe3854326804f029906b6991819e800b043c7718f6709a63bac07980d9257641fc2ea858709ea200c3b287f30e7e088c58988a7000a3d9470a8599128a4ddc75b8e510349067e0568db51ece002c7b180011dd6037406d80d51a260f5477190290826067c0d684591ec106b612680d501ba036c77190291eae3d9c01d8eeb081e12443a08747219a1f744058465035a10dc5ce86d9287648ec91f44918bc600ec07980a9038608920cfcf571e1e067c879823488b3187c0ca928a882712cc00080ad1b6a3d9c25b8f6509763d84aa080d501ba036c1ea8ee320524a6c94543d5842a0032111c0f301b2229c0548b131e1902b6000810902160032009c8e9020500367718e8f1a25002e00080dd0c7a4622000c0dd0002002c7b1811908de4bac81a400b81b2036c06e8f671ed617747718c291b6a043c689803b02263d5c775800b1eca003425984bb015a3d847b6841b0606004c88491df059d004e7b384bb1ec23d5c16982db05ae3c3c7aa805f1fdd00360058f6501b2036c06e8f670bba3b8c6148db5011a043c689806302263d5c26a8eeb001a0b4c16d82d71e1e3d5444691ff1eda19741819051206616bc3448808801b036406d80dd1ece17747718c291b6a043c68984d51dd603cc4d8885e80173d9c2ee8ee302263d5c06c80db01ba30a46da810f1a2613547758413096e002c54587410e7a43343ec95150b521242005cf67096e3bac07980db05a60b6c16b8f0f1eaa47fc32e95ba80033d9c7b584d51dd600047b180131b6a0034771810f0226344c7ab803b04463d9425b800b0a4a0c9c9924223821e344c01d81131eae088c7b384d51dd603cc05684f5264a200c167873f10be0b4c16b8ecc815b044c7ab808d00d23d9c26a80f301ba036425984bb15923d847aa841b05fa12ac32e80ad21a21e843a5930903f239d4af18eb6815b106c92391df1e1d0036111808d00d23d9c26a8eeb01e603740f980ad001a1d2c400888721a213d468984b3096e12ec0888f651ec23d5c0298ee0815b088c7b384d51dd6221c68981111eae0c0417e8f5f1eaa3cec4028803219a1fcc39f80ad1eca104c25b951508b212442a18eb70b0e39d41ea81c0815b3d9c07980db0cda2b2411a8f0f047647fc15d82d307aa365c0564ac9896612ec84d841b1ec1221e039821501b239ca3a2cda91ec1088e7b68223096b3d5c08881131d1910462c39316844702340348f6709aa3bac07983031c322004419907b00cb07f47344017a062473a009c0011ec601a47b58eeb1ece04340858f571dc6005c7b2809300263db4181874480273d94209810b1dc604347ab81091a2601a47b38f6b1dd619ec00980651ec1004e26a8041110e12d499288051006004c15287dd0fe60bf421b924f159101967b2809302163b8c0868f5700d23d9c77580651c6a3d52032c059021a04247b38065033e0bb47f7419f9a260b3c1118f0e802f005c032c73b1016019200bcf6709aa3bac079801709f501967758f6709aa019200bc10b021201a47b384d501e620047b8810d1eae0c0c17e8f6d1eaa19b400b82ef269d005e0868f5705fa3d541818f6d0212344c0cf8f6680033d9c7b584d50002005c7b28421082236d4084810d1a263d5c18182fd1e763db47aa880521361cdc0cfc0b5098622347b082cf033d10467b58f6709aa10443a3880b1e7510467b58001002e3d9421080d50822344c088810f1eae3b8c18182fd1eda3d5484d866d0966411411a88a71e1e) (q (ReplayFast.packedGroup 6 0x229489e82d31e1e12cc679406583f20192023c03b01f61fc439d880b09f61754112400d8002003424080871a2500366da80091dc6003402380df01c23932023c0091dc6010425d80fb008e0b4c4d891d8808f00247718041097603ec02381c313624602023c009188e3b8a006c00d1a2636d47ab80730fba00346898f571b6a011c039c4bb0e821fd4402885f046a2e7416982d71e1e3db47aa823b111a0c741658f650cba5872023cf571a26018c25d8047011a002477190cd0e6e2b0416782a500e6385402d80a901563d8ca7d80631cea02b482881191ed902b60ae8ba6815738540048ee3081e134c231843508ca10dc36c85190bde0534a7d923903aa39d44218eb703ea4144a1d40a99c2a018c01981170246049473a8eb703ea41447b68e9d1ec6103c269846308ca10dc36c85f7094250ea039c0091dc605bc73a80731ec604d49b58033025e40d42364073881e10dc307928326d5013e3ae81988083135c26a8f6d237e3daa009c001203500260048d13001b00040434009842a01cc0c087551c2a048c004800d02ce05944f580ed08dd00360048073042a063c7b4800d030238543aa812301fa3d8c0278eb70152004c0a785190a5a3d8496c840f029601546da81c70e3e12ec7b34013841e0f7409180731b523d8496c816706ae527c1c681ab0dc616047b1840f0082070c1078f5f01da03ac75b84df1ed607cc07e80630a32079c6da80131ba21c7c1ef800b1eca12cc97440a980e60854739404f80e608549968754801301cc10a818f1ed200347b581811c2a1d5409180fd0d821b140048db5007602a41ab837f067e0d046d48f61015602b47b184df01623e6c01d8f6b03e603f40e38dd1009e3d92058c0eb1cc9013e0cd8f5f00763dac031804f014e002e7aa8d630015029e04682c905760b4c7b680a7061e1e3a056d32d1d6e071c6e88f5c8157048c6d48f6109023d9a054c073042a060470a95390ea9013e3a280139d6e3d7c01d808d1ed6018c6e891991eca4334af987e51eaa0c041878f572a3e3db2004c073042a063c7b4800d030238543aa80fd00c6046ca9c82091d6e023c1078f5f01d6015404a8f6b03e6048c1ab833f068246bc0a58151081a070c65d852d00123d546b183bd00162e3c2c48f6508423d8c26f92d90e4d002e1de808f220a0ef404781a707e242d42da40099ebe0b2416982e905da3d5c1678329144616a4510400181aa036400086c100263b8c0048db50212344c00581c30302058c70a80551a4d002e00080091b6a0424689810d1eae3d9c0028f6b09aa004c77181f3009e1df454e8f55048e002c09680d901b606040b18e15067e015416480b10295013e0028f6b00263b8c10d8f66801300147b580131dc63d9c2ee84d51dd603cc02784f5100e1df410d80a91c2a004c771800901b2070c0e380ac809f3d9c25d804f1ec102a67b380051ed6004c77185dd09aa3bac0798043039604747b0804f289602a2027c0091ece037425984b7262e3d92009c0131c2a043c689800102de057a009c0d901b603746148db5021e344c01d8009000a3dac00086c10d8e3bac7b380d5024e0dec75b81f90026013c11e8915081a09b4133860f0c3e0b4c7b084bb23b21f7c21b404f81b2036c06e8c291b6a02340878d130076044c7ab8f67000a3dac26a8eeb01e60b3c7878ac10e9a0b6c39a830305fa1cfc7b68f55151602ac5648f648027044c7ab80d901b603746148db5021e344c7758f6700b601741678f0f1ec22b0416d90f323b1002600280010d8e161c2cf80090386000406c813103720cfc0098db50212042c0b14013896a000400481c3026203640dc83d71eaa02441e98f5f1ac600147b581ff064a0b5c0098d13021e3b8c0e5804f1c29004e7b380051ed6135400086c50d821b1c77580f300e6018c01d962f1afa43641678f65097619447b040099ece00147b584d500023bac07980131b6a023407b8ee3021e044c6898f5700c600ec0cf81351cea034cab28eb70012068c0538f5f233a1cf2069c03b00c602343b390b50e6e1d0c0698ac1064e029a0d1c10f1a2600041e981d502de38520cfc0051ed600040fc81fd03fe3adc73a8f5f06fe49120afce75026b04b49b5411d8976512c8c040f7800a3dac7b380f70435046e3aa812d02c903de0028f6b1ece3bac3a4877e80273d9c0028f6b09aa000407980d9021204340858d131eae3b8c031800b00263d7c180821b1f3a1dea009c12d24fd002e08581090ea9001600580f7000a3b8c00080d9021236d400981c703963adc70a95b5009f013c8b6401380263d847b381091b6a12ec0888f5701ee00040028ee3023a3bac8c0873d0e8e1d8c4058b9d1eda046c65083d30c9e39d48858eb6823703dc00086c50d8203644c98e650d6239d40af898081ef004c7b08eeb1ece002c0848db5097642245d1401380020014771811d1dd63d9c07980f71a26044408480531eae36d4046811b1ed2476c7b1806909a604d40cf80851c2a07a40218009014e1cf400988331ebe0c0c3268f6c833f001477180f71a26014c0848db502363da409a8eeb131904d60e181c703963adc70a852d184104760f881ef1ebe328473a411b800a3b8c00086c50d8203640bc8e651ce903de039800b9d1a001600086c50d8203640878d13000a3d847328e75032605bc2f18e150a5a) (ReplayFast.packedGroup 6 0xf643a8834700ba014c00c819f01061bfc1d781a71d6636ac0e48e048107020c355912b0cf6195c0d2819502d6326c37a82cf06ba282c6ab8a08834b4a248db915919362e9c6588a1a833f46dc0a1419980aa13340ae8193027600a424f889b003201acaef849b07b60f740bf86ad23c206640cf811303461c241e286c91af6069425687911b1a069c32b905d02d6332a0d3c97d13b227444c2958512c906961d786f5193606520d1d2cd07b1067e07891c716c2515a0ccc6ad07b60664a3c91c68333015426686ad23c201ac0ae8193027600a424f889b09160f6c1ee817f07b21d441a3805d0332044c6c683ad236e27e40cf41998d820cdc26686ad23c246dc0cc83970dfe1bdc8ac8d8d13f106660cf83af0332195c37a959d19362eb20cfce6b1a0605bc7024199875e195c37a959d1936067a02ac06b02ba064c09d8029093e226c1ed819900aa068c356810d261a007c0b541a3a2560f641a3816a833304ec0ae81930052127c44d849b02fe0cfc5f683f7254a43f4057810d0a921ba485486310d5901561ed83dd0e5601ac02a810d20ce06620cfc19f294e355c5d8419f95722c1ca058c3480ab0f6c0ae819307ba1cac09d806b0052127c44d817f0d5a44ac3a880af00aa06661108143875a332a035c15d032604ec014849f1136126c1ed83dd02fe03ac43a82130422081c8558bed07b2006436086c5068a1ab435486570dfe0ebc53f806b0e5651b2035c06b12e23acc7948f1b1e422d4c6d5406b9bd61fb4035946c827705fc0ae83db07ba13243f580db021a1ab40cc869702762184147824307ee1b9ca0b82b907b104ee1ed815d03260f7426487eb021604340cc86ad0d2e539433d84c5010603cc02c842b0e56161c2598e5d036e067c8f187050e160f3420e86c9006e17b411681a3034a069c17d89ad00d24e1c09d8af927fa4b8404884d916261fdc0a1875305fa09dc1838f588287085c579413b80d20a6412c81af028604ec72f8d2b1e29069e51389f313c6069c51041a5834a25444b0895b12a6069e36c8b4b032906964cc899d132e25d4ac2871b13022a444cf41a394522ff457b8c0517ea1c6c603958515222d120ccc4c907b605740c983dd0fd6043435681690c7606640cfc59d26621d5a0ccc4c9098a01640ae83db03260f743f5810d0d5a05a431d8e5d036e18dc8f183cd1df5064e2518f270d0e0c2433a84a7036a45d4135417f803a2254a074169899243f43f541679bb62d9a0b1cdb1156505761e5815d094600a4aef83db093e126c04c816302ce0c445669029025242ac87b803125221334088832b0ba217ac3c8857902ca0edc66541678946126caef86ad20b64a9c364832b2285058e1e5815d094600a4aef83db1d36127c24d816301d60364108820721560b2c948802108d6113480d81690cb627840b341698de21bcc080416382ba128c01495df07b6127c24d816306220c7435641678dfe00641d78a7f059e0a2451e416381320b2c010929102c61c149df416381e21ab4086815f889a13320aec3cf0b46143435f83cb099d054e1c281a0829b159c718413584f20002096c9bb08b62692095cbe308b62eca094d2dd2156449208dc6ed02350476616948f073e2b6a08dc0cd2141040e69f829f1f2d03f6a808d3e81f7346c42c40f79c5233aa069c9f704aa2a1a058c88b015b16f48ab83230e2102ae14986e5261d029e1538e051c420a9465c4047980e0ea427b817f1c61010e277870b1dd1010644081030f5900ee93d85c88027161c258400f82564daa006c1c71ba1002e30d948a800300047b34009829e052c094852e8003000400780091dc60884005878d001a3d8c0048ee3040639d4103803b1ed5003e005800903ca3b8a006c00b0f1a002c0048ee31a2600340078e15205e13141b6400f9a2600347b080091dc605bc73a8203026a4dac019932d1d6e05a45a38481205e463c2368ba71eca13ac9248f6b0b4a06542c48c270b563602006c00b00123b8c000800d1c2a05bc73a8203008d00360f0822101da47c2005c00d1ec2003c07691f10016004c73a80091dc6003c1038f6b1ec600ee66b8543174d004e0068ee6801f00347b0800b1cea002477180012646344c0b791b31c29002e01d800d1ec236d407d80091dc6000410194fb02d205949968e1506ae00c401581171d6e010c02081c9015a3d8c03480131a26335c0c48ba71ed202c42c185e31ed6003c0fc8f6501563db406983870dce3d7c00587010622269c1ee80a681a7522438691b1157902c610181650066007c0b486f1149e458c30d88310899004e0048ee30406059400f8012815b002477194fb1c2a36d49968eb70392080c0b28117001a3d848ed902f1ed6003c7b240ab862e13a48a24073ab561ef201dc001001a3d8404480091dc601cc73a82030076335c023c419026a11b40b48b47206900ee02381c31b6a00040068f610112344c01d8f5701563c3c167914d21e61fc2055c047001a3d8430f80a987be09a2039c047000200347b080891a260024771816f03c63852032c1231b51011e000800d1ec2022468980091dc6011c8158192808f00040068f610112344c0048ee3008e0b3c30f81531c2a05bc8158e74808f0024771800122b63dac26a800d1ec2022468980631eae36d407d808d008e335c0418f6d060608942ea8065148a)))) (q (q (ReplayFast.packedGroup 6 0x18aa0d8c0fd027600020d6c19f0b4e003c2e992dd09ce0f6c71c8c0b0bea2f8c0d68c4b19122e842818ae4835b17d433e93f50d422f120cfc6d50db231fa0c9c653001e19ec8e192b5018a301c4a7892f127e154449d412d8bfe1882053c3b7014e044c096928f0326409c2ba8221188e36741038203033e4b3c7ad8580833f1c4c06f80870dfe194c00782f507b64b3c23792fb018a301c792819f1756550c3b481ab174e141c71941ab9952351c0e4853e833f4a54a57842901fa31ec7d3847b1bdd064e0538113010e4a3c37f8653001e009c1ef81e303ca0764389870f26264b742f191890b7a1afc94a91ed0a625294a55412d8d56029e05386ac81570a4c94b8bec814f194c00780590d361a6405380c50032313c61484c9099a4bec4a49190814f194c02c86990d36029c48c888a814f194c02c869b0dfe04b4085810f076e029c3108d8f099a4bfc1478dcb059e291a053c65300b204b40858699001e186c05392fb24464642053c65322d204b41db810f0dfe003c0558af91866276453d813d1286508c05340ab801e194c02c8699121a45a409683b7021e0354603869b0cf61bfc2fa80ab0b4e178c2de8943174e3044ae28c248157194c60385f5076e1bfc2f28581242e16042938a8d015600041678b5f14b627fc5068857148d04b63298c0700b21a6434d867b0dfe003c6ce82210b86313c10283b10e221afc35e953b0c42022431a8c2f23da000416784c916be29ec52d89ff141a364c5234059801e009c711400f8cba003c02c81930d5a4a6c32c80271d02067c0d5843f105a187c264866d025a4b3c07981b10dfe0edc0a7896f035906c637f8717076e053c2b5412d801e04b40d541ad9c3e029c71087af1c0906ae02c800f0bfa18840d4d1070999067e02c800f0326196494d85fd2a5206cc8aa85e50b0210fc7f292228327067c02c85fd26a641a202cc0590bfa4d4c4998192833f17f417394c48327003c2f584cd025b10fc9d04059801e17f402c92230cb252e205ec0bd2722301a05ec12d110a1c5c37789bd0a8a21c202cc00f0cb24a6c01385e90c3e414c26682f700ae41fc05e400f833e17f4007805900be19640d481930ca60144a94846f0dfe283a0d4c0590d1a1a4490f89410501067e2fe800f00b2196402881930ca654a423781a7176501660cf800f0cb200840c986530bfa54a423780c50c424ccc0298059088a4a6c01394a50b0212fa0cfc19303524a6c0cf41a9801e17f49cb8dac833f064c00782650bfa188402c82f9057e031432c8f2500a6008c9cb94ed07b60f7c00f86532a5211bcaca95570352081c6b2819e83531bfc07881152516529494c400fa092003c0c9929b12fd067e32c8bb48257047c8a7400f801e064c32985fd2a5211bc32c81a6801f46e432c81930ca6031460385fd0c42067c00785e32a5211bc37f88c9274214b4095853f034b060469a412d92ca04b44d6400f833e19640c986530bfa54a423781a50d22009c2f485810dfe069c06286211272508c29381a90b3e1674007866d076e0be46808ca90a7e34a42e7807d19a6440c56241a98bfa188406286ff0d22194c2c29297076e34041678eac834f1bfc30f89a2834b064c356419f8cb2064c32985fd2a5211bc37f8199876e250a0c9c199205e17f4a69819f0cb2194c3558b250dfe544c93e81a5018a1884603841b08920b9c83492dd24ae17a40c9852d076e16640f48deb000228b40968e111e6d0696355951305ca43ea0cfc199033e19642fe94d30d56480c83492570bd243048b88580833f008435594c705ce544a0ccc6ab243d064e2fe84a9262e248c172862082ff100c48d888308b905a613d8d3082a710fc32d4135815e133203ccc0714b6116c51e404387b6010c1348079026a00a40a9413580860f6c134815302d2010c1ed826900f2424c04d849b1136577c30e86530cb204d419f86c90dce4aec2e8934300a904d637f801923ce51441d78c07026a281a0b4c3db008609a403c909302a605a444d802882d30f6c02183dd04d201e475385bd02bb187c32984cd00ae1f820a9c61f098901569528bec8087015403c80550086194c00c8659180e0ebc37f9451140e09e4430800082770a6c79b404380aa0f7432983db0276010c0b491b91249010e02a8153088610fc1b492b502760cfc08f83dd0ca60f6c24d80291136577c0ae86590c365424364817f00860dd41c386ad238a00420bfc75122861ab456690ab006251fa0aec33f07ee1b9c38789730ea1054e02a8369256a194c1ed84c50c42363c266849b0052226c35e893702a6036c87e82cb2b49054e95280f125022fb418886ac827701541ee865307b64a5c09d815302ba50640b4415d8ca6478c0ae80db0fd505760d086e702d1054e02a83dd0ca60f6c5f683f702d104ee94b89230052226caef8bed07e6054a02ac15d032604ec24f80291136577c02a817f067e2fb41c283f32ab6054a0bfc0292bbe09d49fd4083925227c44ef825d141101561ed87ed00a901ae29b8a7515a6094c595405582ba064c1ed83dd0276127c014889b2bbe01ac0418bed07ee0154266817f067e196c95386ad23c247149f7811f0bd61e441db8ed71a060604702417f867e1b8c5aa86570c1a00848c58c1d0c8a2172041c05500d605740c9813b0052127c44d848b07ba05fc26681992256) (q (ReplayFast.packedGroup 6 0x59e33485bd02ce08140bf91570d7e1674a9d80291a3235320bfc167040a19a400c92b30b7a1a64191886923863be4200810f0dfe0ec45888ea7052600044b7932d02fd059e3348019000a4acc2de87110e26059c35f867b0d321a6c2ce953b1b3a222c24580292466043c08593830dfe0ec41f082f91e4a0654126853f1c6e355c09e8b2882cf044c2de87110e261afc18b859d09d2059a0cfc9492449064e323897482ff388465c8ddd053e4f5a0b3d2b30b7a367400a91532a7505760b38a9881ff488c06240e18086096a061cb5507ee0cfc072812f1521027e0ee953c80db13cc26092e3203901669548af8801f00843ce400582fe194c04f8659000a057407094dd035201b402c85e90bd64cec00785bb06264eecaa181a12bf2508c3b5400f800a01642f485bb2676027c329800f296e1ab41908820813f027c32c86530326301c061806d0352003ca1886ff035a0f6c5e2819f034a4e342168be325aa154c409922b01fd06b637f8a2d178a4e349f6842d1566094c5f1855309b506966328c1715f2337c5cf409f813e030e0c986591765027e0c986590ca6301c04f845b17c5027e3298005084619640d4819300da003c04f80c307b652743bc83b71fd2542469a40c3801e064c32c809f00da312c53e80050352194c60394310846030c56c80a51b6e09e45b6811f2372372204fc00f0cb2435432c8653000a108c0d4806d00b2003c04f83db0dfe1de412f83b72a123bc40d28e2c813f194c0c98659180e067c2fa867d0c56211c44488490fde210c42687bb0f4e0014211815d29ba06a40368059001e030ca22848b0b3a168c2d38703035a565c789886523ca00c400f801b0a9e10ac244807d013e34a400141ad8772408457d86ff178a321c4898a2d04a63d1424682e307d636920aec0050cb214340ae41a982fe19640134193800a0164a7286cd00da003c376800503261bfc00c90b115bd064e03680c5000a25e4286800f032614cc84c825f029606dc282419380da187c062417f800a0164a7240e18dd6547204fc1810581001600280590bd10016007809f01c219643299189000a170c4c886ad0dfe05fc6038bb303da2f8a002c0051bf2194c0d480e102fe19640d68c06800b194c32c819301c201b402c800f0b82314435691c30e0a1c2c00283b717a652c435840058dfe169c00c83af2a6e00145af8c070dba2da42f582790a9e291c53d8a5b00f21cb20c9c6590326027c2d3806d001e194c0da8c0683db116c1db8fc2836b302c5f78be30aa22f120d4cdf90d59064e00786530352314c0c986ac8353003c00c865300da031437680e10b82170c9a380f1251a06a498d817f0d5906a68f9947e832726446fc40e18cb2194c00e802d00da03847f982670351038607180df0ba6196437f80e10ca6169c0368059001e064c0d483db049a06d20c9c6530b4e01b402c83db03e5038607180df0ba61964016865301aa00742d381930e16099c02c86ff07b60384016828f01be00ac00781ed28fe006204fc659013e038401680e301be174c329828f001e07bcad383af0032235c37f8001129a09e445941ef813e07bc7f9809f03de194c03685a700b21bfc0f9c2f1018a07b20f7c09f01c6037c2e98653003a00b433d85a700da016400786590352093413383db036b0f7c37f81ed00324c4c1f181b483db00bc0718469012a025c4a6893f127624b44678f2511ca140c22d8d9523e906a6070802d051e00bc071846901aa007480d80c5129a24ec45989b51259027e8dc867b12da05fc32c8653180e01b4007933500b246240d486ff0bd6027c31380012a8621841898a8d0471027e37f806d001e027a0d4c67b0ca646248dc896d02fe1964603806d001e4cd42838be308b6314c17386ff1f0a3eec32f8c0a82ff01b406282f100da031489f82f3001e016496e801921563344329861f23e6424c8e0817f0e1e32fca3585eb07c207a448a85290a2d05fe0078019023e01b43769335076e07b2053c3771461027e9308fba80db016400785e90bd601b495694e50cb2027c82a8580813f248c816406d8cb2009c05380590bd6194c00781a921fa01b404f835f0b0102f670b8ae080db003c0538653035243f404e80590bd617a48c4854f0b4e4ad416983db05ea02e4177878d0dfe1ab433d84ef0d52264443185d3064201b4215843f245e186c72e819b23c656d436486cb02fe1bbc38b88730ee202f49f69207271905fe31f8b8081ff2e8463480ff165d01b6310817f076e01b20bfc6ff075e05fa0d4c4cd087e057602c94b8817b02f44d340a7814e187c26640a7801e0bdc0ae4059814e187c0d4805883db372c4418c1283972e2c6198ab7160a28f40e3c5f51f7101663298659038e1ab402c8659014e072c1ed81c70d5a1a6c17b83df03da0edc08c86590dfe029c8a0861f049a220c0f0cdcb03c22e9a0f6c00f1a420a048588dd683c3304457f8b8521961b4478841cb814e071c35691492282187c32c800f03961a6434d86ff212653548838e9d076e069c6e58c11124200644458c148397071c35686530cb201620e3c1c7014e003c30f91410d560bcc17892dd238a19640e5870f26261bfc849887708d200646e588831821072e05382f10cb2009c62341c7814e003c17892dd29a906d646d889311f2437446240a78cb2029a0d9c5f50d4a) (ReplayFast.packedGroup 6 0x1be04f819f217e0f7c1129027017e01bc2bc8575024e32b436f8c2909920854038412787be0894037809f0af20f7c1ed938927b9027e1ef822500de15e430a819f07be0894813806f0af200942ba83db044230a40898127056a027c0028cf0824f026c2bc83db07be069c9ee809f0a1a33c447892670bfa00c409388772151069e84c80ad0dbe12a4266805d029600c4a4593790cdd067e1ef822500de009493183df044a15e491a93dc817f2f84234406f804a01bcab983df044a02e6002865a80df0f7c112800500dd028677c903c80df0094037866d276501be012865b0d1e4b7a012c3df204e08941ed801b004a178c037850d12f237a47ad9217006204940cf826c80df01bc1ef8225004a15e400d9141220e409c62b91ed014211a41db80b90dfe09341ed861f034e078205cc225204e0edc234865b0dfe45042f182f107b61ab431d9283250e06b2050c01b07be4264a6d878480df0f7c11280250af21bfc00d91410bc6441c2ba902707b60814a428e770e0e088420080ad1baa19ec06a8c57014201bc84c850f29b625ec2998195085610741b581ab1332263c4ce9193132901be234806e814314440028343254e33fa037c6ff11620edc0ca93691105009600d83df044a028405c85350a621afc36385110bca4b3c9ee9165220203540378025039a0392012c5310a22179488083ad004902e600d83df044a001443540a180360f7c1ed8865245248dc21f886a80370f7c2ba9027044a0f6c0eb801b112a3d6c2df90290bc630a417c922905a200c4478401b87be0f6c813857503ae089405c80bf18ae47b40738cc103de15e437f8f2501420acc089801b004611a404389a28037044c11080df044a15e437f9027204a0ae400d9099054d0ae637f8031006a052c23483b703550ace11285790dfe409c2ba82f905a2008401a9025054f11a44d141ef817e02e41ef8575044a0f6c9678009022600846b34173876e009205fc3df22ca02e41ed90270aea075c11291ed18ae039c8f880bf076e15e415393dd259e1b7c089821505f221749c281ef02e63c62050c92b18662c145c58c11184a04f405040bf87be315c1ed82b50dfe3c9415980be856b15e499393dc8567250c2bc852d03563c9205fd3f7171630940ce8ec881730f7c2ba9027044a0f6c04a810b18524514102820705661bfc1db80bf177202e474084690962131421f85e50a4e06b4a498ad502a506b600c8b0d061a52bc24a865a817f042c04a836323de02fc82b81ad004611a469e42b387be1d3c11241d79b3a075c0898d4e854f080ca7d95608533094c561427f8b8651d4a754277a38603c451a870e82e709ec493827702e6445213dce13196a0a9414f8e0084ef249c46642758c7246143fd425f862e362212dc1d5029d091e73c86271d3103de07b8e5884873b7467481891be5090636f8b00847f1aac83983151ccd08f69508af8847700b400e8266813f15e491a850d013e1cca11cd1fd095508d62f7833d04b24b0a004c0090a6908ae37a8f2c8447326c0678d988437051412c8355035e280c3e0421792b204fc0a08952841326bc2178431135204f458441ef83de286c2bc83ad0c2a14348138c370d7e1b1c2bc88310bca3b941ca91550c7601c465b800522e507be50d857903de14bc29a8085041230dc03842098af217aa0f7c5792646082435f885d03de1b7c37186f3020208142ba8408841315e437b8ced0af2085429886c324522edc37b93230412286c5188939251e08141d68575204e30dc2f2822106ae0dc48aa80d501e6193c15080c3042e34bc65582ff0436017c64d817705b640fa10dc2a10a1e1b1c36187a3089608b4307861f243e326c86982cd05a605dc0228780842f15846f188a114a63394509421580ba42640a5800b118108264a98957143615e40028657113e25844b18d4912b613f4287842f0db2116c2f78561214e3f9c46080cf1c860d2c7a540e181c208fa08dc11f023507f68f38da683f31af44ae41f5815a483a0f9c379178907c608f8b2c800f1a7c00341ef8246179a0f6c099113107362e1945283934f8425741b78dce47a20dac05f0fa506b630089da835317e43dc41a5827a07320bfca3d1a2e28fc0ca8005146d05ee6488b6281f30ffc62840a39ef2340a050c48f033a41843d990e103e21efc3dc87c110a241ac3e487772022163c90081d10d6a142428582b3056a028c050866309c642b2025c25d0be20cec15890df20f250bc3df87b900961ea442887c926920b743328667230603e40e484b9061e13740fb90b882cf0ac408f90e11b060e943dc41618f2e437a0aace2f0dea392a07ac42f04b232bc19e40b184b22cda056c0ad0b7a4bca056d4e5256616f407a8155043e0754a9d85a10d7e02b40b080b082ab16f407a957502aa059c72391670d7e37a20b3c0f51622053a0aac5bd01ea313ca0c81551eb6053a07ac5bd02ce506462792b30dce03d405892bf203202b46148ef902fe05ec8f29523006206920bdc5bd2832313c4bb92bf203237d4373953b0c96145473283b7034a316c0bd824105f20f820d2c3b7262103d60b386991be900f607a9253007905fe0b38df50d22059c8b392b322d637d437385bd000a45fca3392bf2162042c26686f52316368c62d8021196d059e2de866902ce1b7c9e39381195a119c02183c90e29))) (q (ReplayFast.packedGroup 6 0x183c223865727b2220c3c68dcb187a30e499c8c40801f1be40ca86570dbe01dc80f857907be2ef49ec822506220ccc356831d11061e3486d800f20910c7610a8317a646332a188c08711060c3e10a8cca861348fc184842f18810c26934923f19090c0e37a8d50860334d486d91d51e5a0a5c7c642fb80ee0d420cacbf105f60c040ca4287850e4bca180c6591849074638d88730f76074217ecbe9000a1c6c5f342fb832a00145c442df84d20f7407342dd8dbe1c445e98cb70d610b660028582859309e405882590e490ade0a093ce85473dfc2dc82d91e4105362bf814c830f061c4b2429f94b6259452881452a1e48f459a939b102d07465798b3305b9061e0c389fe839f301c5b38a0d15c22cd40e0c2591cc2506a0bdcc0716be05ec2d48124834b542c1aa412596b62c840d38a5a82131b8c1fb9419086624dc83840e9876e2ac2049c68d29fe0f1c1404091829e089431482c8811f30446128c3318ce30aa046d1231f7d000e09280931122042400289031186000c46881a5011a02449a491612745000e00180e90382230c0928109000a240c047809108660fb446c82fd116d07064618109000a240c0498891121e0c0c0d2c3df116d0496001811f11a20e844514109824a000a049c003011e02444618109039e024c83c88d9034a243c21980e8834b069445b88c300060c0c0e041a591860244084808f012641e40d240939186024c47e80051206096445141cf8386000c06681c192060014092c71b11f90426001811f073a2342074c7171239024e38d8003824a000c09e88c28007024c47e89171146000c45b80050cae240c4848309282a4a8a049c8a3024a000c45b808f011a02440e887730eea1d7c3d4809305c20a8c0eb88e88127000c45b808d01220b7a045c5a92012140c36c845b0ab203a2001c0031122042447b808b011e023447e88f30b52140c10c81ce8117245c0e081090006023c049829f0af24c9c1ed85e5072e169c045882b0b1e225c46588e1027a0c02045c3db0f9e022a14fc08f01260a7c3b7906b0f920adc8fc85910a0624c215bc10911964d741ed88e0853f000c047808d1122230c90388ec8383247408488f7011e024c1ed808b11e61f344148592821304240d2c3db11b104960018890821304242c38003011e0bec44888c326ba1f343bb81a482131be4a0389170006023c046889111fa0f6c46c88c326ba1f343bb920711da274c91a408b91b24d744614003922e0c3c1ee8003280e23f2001c3df0116023c04886df062247f4001812527021feca7a81c11d86042468c80c9002a3aa4348953f09623b0428685dd179a2bcc4698c49126904261ff8108838319b41384109811603c408f808f01222a1475d8c2902120dcc6b8412580060c441ef86df011e02440928a85038241cc14195df056e047c75d878d19c241cc542869b21ee02440478eb91d82195cab592331d6a3af414f847b14350ade0648a8501160adc2e392ef0166470a15bd3cd2b3640b20e0c00307be0c440928a8503821c2c10991fd0dbe022c2e582b72a5a02cc13b42b7908a023c04886c9056e047c1b58eba856f02440478ec52b36166c75a8a39121248cc3138ebc83830c441ef8003024a1c2c048808f1d8a19cc04780910c06182c48492331d7a189c7c18eb4824b47f436f82710cda41cc109859520b1000e18886df07be000c138866d0ff641cc15b905880070c440ef808d01220c5c2cc81c1026636140928002862f0234048938129ea082c200811f1b7639bc6c281dd00070764001816d1b410c461ef831103be0c5c1ef86df011e024c0488ebf04e20c6c1248093011e024475f83df0dbe1a44138431787be1b7c047809301220c5c75f828304e10c5e1ef81df06231b7c049808d012236f4660827106224e0483990c920b6433a188c6df011a024c0488dbd04e2330482c831b04160adc3488e76861f0f7c461831107ba0c3c1ee807711da0c8418b831d11be158446e4321811e024c45d88b526ba0c043e68137105248d445e920b0b4e179218ec3170cae0f7446e88df011e0234484840508b6374c0ef8ed0862f023c048907904ba094c00288aa862315e41ee88ed061f230c03b814106022362184c08d01220cba181c08d01222152180d22126b90bf612e907885f723dc48e80ad11f9059e066804b07be4dba025d3f10e362bcc37694810c1e012c1d38b41274607cc3df883b144a516c0ca404b95e60974376948105f61b9ca1a804b050610cc1f18b7921be0cec3dc93590f922fd433583be809723ec47e8af307ba2fdc5bc85f10096059a17dc2d30c1e070c066811f0e362bcc37d868b10e60e8c128c11f0dde094435792c285e7388473f816f1a490bc600e8de6823b14b42234077823e047203ac07700ea286a176cc9b05420a5c14d8f191a5a26b2174cadd1abe1204a1242e587be0892171c6731c9219da16ec34d15e50b36579821912e90b264b78df685832bcc86f8b78827704ec07e42bb851e4a346c742b988f2018215ac3711285072e0e58c06856726bc4b48255042d0a9e8248070853301f42b08cc484f71b7c6bc41ef9e963d0c2398f4e83c310fc10a41d7843238220d6d323010a14d20c2cf19030a09ea069c1ad01a62c720d6c2590531069e13c8399000101ae37d871900d5067e7fa90010c4e3df2093c71915e5) (q (ReplayFast.packedGroup 6 0x1e42e542c58126001404785670d8e1b1432986e7268e068415382a501ba188421d804c854f08ec0f6cff303d90a969a391d701e1024e37380050ca6346c0478567268e037c06c83ff2626505c35585c7040e0844154839501ca1b1414082a5012628c2152c6c5000a3c643108a1b0876031418d4281a18e02243104267a6de2aca107c0050dce011cad3941907ee24dc98991c30d3240ec021816283b71c6c160417b800a023c2bf41638ca6023c02380050cb2346c37f857b0ace058c13b85c70e220ffc1078019075e3a2c6038fd10641058e04780050cb215ec06c804d23e6436c0b141738cf601c40e54163a4b605940b9408d8dfe0edc0484079811e001432c85670dfe011c00c80d710e61eec03c808d067e50641fb86c90b2e2fb203cc6b3069a2c7a026c0d901b6023c00286590ace15ec3298d1b008e307c062828f0596301c03c817b009a57e40b1417b8ace15ec78c86ab033e2fe48098c9b09e6381a03cca1b14a2296c5238c0d00f2121a096c43d0259023e32c80050ca632f4047817b2026076c0108583054d076e13380510b0601c20bdc08f024b196400286210d864462047c04702f6511c3298cbd0cb21bfc1408125000a50a40628c070536023c96d804d1482076c16286ad207654dc80982b50e21023e3298cbd088a10f4a1480c5054a301c30d86ff000a0b64213867b06ea072c0478c7325710dd66038ab317f22f8c22d85591b150c6e52d8a6b00f230342ac8ff485b3031460382c5252e2acc4338db0858b03148098be308b626b451642a5980e50a401680990056025406a892d116622fc49d833d0112116c4568ca28537196416c42818cb205ec0928047000a1aaca238ff325ba42ac387870d0b960c5428685a307924c042009119151a14c20bdc659087e131421f8125008e001488c850d2bbe4724a6b4125800a1afc36f8125087e4462092c6e5197a011c37380190dbe1afca23817b0b46485c922870910c20ebc37f8c07024a0004140807908b609e45a742819d0e27145a4417b808e511c37286bd197a1b9c36f83af0dfe006435f800505021b9436f8c070dce19ec3829537011e0494000845b02f63f02140ccbd075e1bfc00c8005084e0a0430f91188503301c1408f2f1f763f2469b80790c4e0a9400092951f1d0a066038c6b27ee4f2c22d8f2d1a6a0a6c1528001252a3e32047cba7186617d40474061998e329464f806108fa286a09ac3b31105024e02d81d2811b4fa47888e7c808f011c002808d087e24f4897868d29fe0a04921831b1eb6024c8d1408d808e53fc491868d0bfa18846fd8e0321f625e425483e1058a04d419a929a808f1a342fe808d0c42380c3c58046811b1a4432c94ff0ca61a34002893d24664e84023900b00ba43ec2fe80050dfe0ebc9178567084e000469d8dcf295a3f4c7df894320e9011e9d08005127a1a4432c83af0d1a194c80586ff000253fc9198047180e159c04640478cb200141ba8567008d0dd6348837906ea240406240478d1a194c002893d201653fc91986910dda3ce41d780011f7e3f4c313804686eb53fc2fe8379018a031c1ba80ff07ba130c94d935320d2531c8558031212205440f443799c061a321bad1a701890db65c6869d13110da686d93230c410d8e55383db16e9035e38d80d7023e2f6c36882518ab61bba06bc11f000a035c1d186ef0d761b4484692f311ea2f7457781cd154e097412840d78e2e2f94020c6d101ad000e001804082b3000c0ac435f8006438a1a8c0030e450d2e001909c81a313bc38580d0868f096450d43458c1e1572189c31307150cf69d2828e865f4a1451643298b8238fa193c125180d0c86311831f02490c465978c7f13ba31a2187c00527dd06565f8871917cd003e5788195001e0e3c142830f247e20fc3e18a8927462cfa0cac6f9032a0c4418ec56117b10c4637c81950cae003c1c7828527b2183c134831d06223d2a18ec00f0c1e1be4134811f071e065432b828527b21bd4796831188b62f62187c00f15510a1632b8bea84331b645a54109850a4bca007c6df11f2042400786910506084c3fd400f87be265400786f9003623e40848cad01b2195c0ca830f28e201dc044821911921bd4568421984322f9a187c00f07be23e4187810901da2ee425884c4861f01dc5e586f9032a10c4578821b1445082e105820d27010426007810901ba352c8fe8e3886131bd4441410998a20c2494d81088613006c36f9457268e0902084ced501e1006e36f94e9255a1f5c9318ed5256a32b4a7a80f0801f1be4084800f050e006c0ca4287989e0eb200dc60f0cae498c1ef86df27b22ef437a822300e238940678215003628c2111c6f52969042614390710df2065400783ad06d6195c18e86f9075a042454481950c1e4f64187825906420c2494d86f523aa088a143c6f9032a1b7c143830f001e2a241d68311063a042412c8309064320fc3e190df16ed0c7658d8af316461c74585430f94a62974521871d14c10b46b12917d05a1003e37c86df032a183c00780d9062201dc18e830f04260fec3fd823f0cae1b7c1ef808727b2220c8b991ef2aa24da43ce430f8df2065432b86df001e32b406c9381231208441ef8087061e336218ec65707fe0b72188c0eb05061d6c1ff8db8801f003c348929b14021fea007c60f00ee482400786f9032a) (ReplayFast.packedGroup 6 0x1b7c5288a5b14d60f740c3950c834b1b7c3728235180d02f636f86e50dce28345b18b5b00ee096405e83dd039d02f65ab80bd0349072e36f85668383532c14a41b78d8e56d4acd89c08367091c75141999efe0a8c16a8dc0829b1bec160412d8db2318a04ac3db000a196404a86ff049a04b40a6801901ae21cc3dd81da825b0f7c0a686590ca6301c09680950dfe187c126800527d650844cf85f517c61b640cc8b7905820cec3dc872909fe140c5e68779190506668098f0b1701065e2ac9080829b025432c800505d61a349f7412d829a001432c80950dfe093409680d710e61eec1ed81da829b0f6c32c8afb0cb22e0432c812d07be025437f861f0c3a098c132824d000a0cec86f87b920d62fe438c800517f2267c5f1886721e22fbc62c8967099646bc18886e7215104b61ed812d029a00143298095049a196437f8b4516fa2bdc5d78bf50da615c4788414d812a0f6c09686590dfe001412686cf03a20942096c6530cb202548f386ff075e0314000412595c209e44ff409587b60252062c1b71459025632c830f008b03140928659012a0a6c7cf8005018a159c1d786ff07be12cc329860f05a607f46e78045025a0ccc087929b05f24e0c3fc412d85a6183c04a84b30cb21bfc06283af05363e7c00285670ca607f46e7804501121332022cf33000208bc0228d3b295a0982092c659012a0a6c7cf80050ace0ebc37f83df0ca602d43c6812501d603b4149846f295a250c50d4125875e1bfc69d82271dee053c0c0814c818b19640028583012a35b437386531a36196437f8125018a066450d4125812a4ad432c80051f3e159c37386531a361bfc259860f10da049407c8a1b0d5601c464d8d2f0876186c22190a9045a1e0c4e680b51a960ffc2e39416824b1b9c43692b501f21aac78c84f9252e0dc417c9417016a171c6a540f9a62603e435640c58cb202540028f9f0ace4d1c373865305523c6435582e705ea1c343468498812b0f7c0cb86530cb203146038005012a05cc373934726260f6c68d82830cf61aac5f186d9024a2bcc5358c2b16f2325422d833b0bea06cc89882af09fa0be40d0878d1359049632c8005202619640628be3000a049427981f2824b065c0b986e70ca6346c32c80c5180e001422d85590b063fd204ac0050cb24fbc0e08659032e00141fb8125025a0254809412d8dce5654a7f869110a6558c3864095824a186c0cb83f70dce194c0e0812d08da047c04a852d0a564ec44d5836b082e250a04ac6530cb203146038f2517c6116c09281c1025a11b40cb80050396074c04b809483a71114546924a812b02542058ca48397194c32c80c5180e3c945f1845b024a186c0cb83ff07ee0704096846d023e0014016803106822a340dc831b0396105c15a824a83974a5c17782e7194a0bb481c8496824b04940e0c0050cb2031404641978cb20ed40cb41b7980e09e45a441978ca6218432c80c5180e2da403b800102f709e45164173800a50320b1c3df011d03ee03b8ca70555024e44e80fe80af287c02b8bcf0cb203ec9c7405795da096403b80571676024c5e885ef0c2620fc9168aec80af03ec9c780fb179a4ed4049805717a103ee50f8005179e03ec12c8aec81f703ec5ea81631676035c4398837000a2f3c049923f17a1058e03b8005179e024c5e8819715d903ee50f8ba500fa00145e7809317a201dc5e4947d0db2116c576825902c605cca38846d246635843c284c501f505ce18082230605058e1558dd910821e4a07dca051a0d02c643980d68127195c5ea809311de02c45528b59211a073497940b18cae2f540498005179e313457687170d162f5c43980d713ae0062049caed276e194c8468bcf0126047c1fb8b730cae2f5406b88730f76437c12c8a1e8127194c5e781670cae2f5202bca1f0162024c31186df268e015c34880ad055206da049caed00ee024a058caed00ee41cc1fb809383822dca03cc5ef0db602c43e38843009a4d049ef4057979a2bb450f8659179e09643118ba50dbe15cc03e8bc90afa346c02b845b21b63d2a02bcbcd174a15cc5e88bc90afa03ea026c07706c900fe1d78326807b19640bd9347000a1b9c04785670ca6024c02b81cb03a60a9406e803d0c3a187c8f990930d92145c01f90f7099a058a01fc08f0dce015c01e861d0d92424c8f985170ca6187c12681cb008e083c1388d1b023e1ab403c8172807b011c373820f04e2024c02b8005268e023c2b386530396074c0f68d1b007a0aec0388f19143500f60498005268e023c2b386530396074c15280dd0dce01341078b31012600149a3808f0ace194c02b81cb03a60a9406e86e7009a110c30d8047041e09c40f686ad1a36528c01e94d7099100f602386e704e236c4364811f099242a41f08c312bbe092c0e1871106e234ec79984f91b9e250c01f803c83db0a9406e93470dce1aac87b870d009a1324266884522dd074e016823b051e07b20e5d5fb26461e3404980470dce083c13880050ca6023c2b3811f054a0444356867b06d218742668db1018a3dcc0e540578d8a0da400286530dce4d1c36381a10126023c2b382a7054a0374162861f03a6015c14e86ab0e1a13340b185ca853b1b9c00286531a360b1430f807114361b1c1268093011e159c10786c5268e068415382a501ba011c138811f053a0dac989941702e6))))) (q (q (q (ReplayFast.packedGroup 6 0x143c302837c82e71fec2e090730426544c80683c71a31024e03b80419442009c32b8bdf15de024c0208bdd04b2506c41f87c321be0d8a049c0270cae0b4c0208bdd17be2bbc51087ed254620fc3e190df03960d52020c659004f2f8c0b98027045e2f72013c02701ae21cc3dd804100ee23d457781730126093486f83dd16e908be37683a315de2f8c020807702920f7c1ee9373154e0e245ba41cb96ea04f41ee899282e705fc8bd40418dda1bfc4c987170e362f945ed800515de0104074813d167a2dd484280d682973b7c75285891db504d61ca8e6d02ca144429940ff8042008c3064027831a009c0bf8172804f063479c86ed03da072c04780270ca600642fe80ff212647cca08822f026a4c0c0a541358c3e424c2fe922505c643ec0288134845f063400c8653039617f407f90932822187c37680051e7228cc0f683b30b0610520e5c095031b07b40968b65019a1bb41ef86ff0aee0e9c3778873106e1eec0e5842f0319072e59c8aeb27462a8a0c6c3ab0c3104b65a18af5067207b40c68aad025a2f720c6cb4307be01020b1c6910e1904e60c3830e816304e4776405b9bda0632007c05b0cb22fa451181ed00fa01dc0078b3f00b62bc41648284801f2bc40f6805b1446058c5f38573001e072c02b400f83da058c5f38573001e02c451181ed00fa2fac02d8bd908b61bd4107c1ad1aa2059e23694711d61058e51181ed00fa02c45f5805b02c615e40d68bd90ac2116c6a891890e9d058e02d8a2303da2bc402b856d0395003e51181ed00fa02c45f58af1023e016c0078be71812015c5ec814108b6083c9f3808508da34d2007c5d5001d02c632b805b80b62fbc9f98bf102ce058c5f48bef045e016c1ef807715522bc459f868b016108be117823500b64fcc5f88bef02ce05245f5423580b64fcc5f88bef06ae00641ee869107be01dc31189b7045e0e9c51d86bd076a54448058e0300023cdc02d83df071d08be02d93f317e22fbc0b3816317d108b621781ec83f710c40f6405b83da016c5f782fd0aee07ec4ca8af1027a01dc06680d729f221cc3458b7707b62aa202dc05b1329075e88085e480b708b4117831d18fa23e40eb8af100ee06b4511807d1a7621dc11a852f0012016c687825904a62fa46598aa8846b31f410a9379087e343c12c8be8845f08b4578813d03ae2f640d68299144508b60a78af1027a075c007822d00fa088c2b68056845b196457880771496297c2b682fb1ade0e3c1ed8a14844752d466241d795e2003c2a7857900ae288c0e5c1cb0cb22fa20cac13d04b2075c9ba875c801f088c32c8be9001e0652111cbe70e362fba022c045011d083e65c8625264629e20e5c25905f503a637681cb086603a20e5c0410395046e305803100423a0c3db83e080830d5c066899915ea0e6c1ab80cd02362f743e1887d008107f623f81ed83fa2ebc0f68659175a2ba41a3923f107e1f0c03b90df06aa2dbc1ee8e5a841342941af41fd8cae07b65d99013068a00145d641d38dea046429f41cf829e3cac1048e0482ff1bb40bf81d3284205fc0e981cf0032035c43988370dda4a849f5871b1d21073e0e781d303b7006404a803c83a7061c0bf89c703a63ce40b3817f019a035c43987bb08661c6c5e68b79058253bc12c895e83a705fc9f441cf82fe271a0b3c17f039e059c00c8187138d073e1ef817f007a012e9b7804b138d05fe0bf80ad000a073c06b887910a20f7c0e992b52b4e244446d8905117223ac95888f883a702f40bf81cf01ae21cc1ef805710f62054438906b10f221449a38c4f29d2001405686ed236a222c07883a30d02169c28e851f039a2ad409b83dd177616340cd81e9021a1ab433d86972616489c5b88aa325522f0a0e7c6ed03a200620e6c0ad14da10cc59380b882ff015c00281cf01ae21cc0e6817f03a626644b5868b12e9074e0e780d710e6203c05683a30d02247a0e8c9d70171073e00280cd039a02b402b8b4315ea26645f481450ade4aba0e6c11f019a001497841cb819a2d0a0d2c5fb015a3b54353417f800a05fc95a95ab01cd05fe0bf9347017a53a41f6800501ae21cc3dd8837189e047c0568c5101e21ab476a867b0d2e039c12681cb0e220f6c2d383a300ae069498590df244e0db20e5c0e7049a001406b88730f7620dc08f83f70e1617942a78057034a437c34e8986834b08f457a417f817a0064141929f0d220734386412d8abe289a05ec6df0dca02e4046c6e7011a059c36f9355011a1b9c0c38018811b023405e40fb875e000205ec6df27d5023605e808d030e1b7c3728c070dce2d5c52882790d9602546328abf0bea270c3df8c190e5d023605e86df0dca301c0e586e70d961afc0468187012a04b419c80fb14d6296c4f68a7b02fe286427f85f524ba3dbc88f848b14ca169c2ce40fb84f206945ca8ba7158a094c03e80fa834b0ce427f81a5153e2e7c28089c2834b13fc13c81a5156e2b5c22d85f50e42210c31741a589fe01dca5e87b92a0617d4605412d941a2d6c0968b34830f0254023412d80ee2dac04a85f5153204b43dc94bc811b0f7436f808c817b1b7c0e580bd18be061c1ed86df0dce2d9c19c8c7714fe30ec1ee89d0830f1b7c03b8c77268a2e6a05ec6df017a1bfc19c86df0dca301c2f786e7034a29ac52d8a51030e0a7c50c812d0f720d341ef9476830f) (ReplayFast.packedGroup 6 0x183c1ef80e8819b010406680e71ad2035a020c04b07b601040f681a5074e035c439880f0f7620dc438804b0da24ea40a48717033a17c4976842b07be261ca81881102fe26ca0cec149039e012c1ef899c82931c5c0a4804b033a0b4c38d8b79015a408a0ced259034905260e781a5074e035c43988230f9621c41ab84b30096003c0da83df0126052428185f10be61c5c4ce819d20be48041e085910b6207fc18383ef09261fcc3e841b5874e035c43981a5039e20dc0f7825903a606940f78259039e285c1d380d710e606d402541ef874e035c43981cf106e4a845bf41d388564bb450b41cf8dda0e0c02541a58dda4fac0d283a700961bb41f693ec839b0f7c02541b5899a0bd42b141a580960e9c06b8873106e2be4976842b0996183c376937d27d2069432d418d8b3a003a0c5cf5b001d05263688ba88097062c0259449036a063408f868b26fa012e02592b50291012e0c6860f0dda0524063804a8293063408f81b50c1e012c0a48aa30d162baa0c6c60f031906d6307887301ae06320bbc02100462b1a0a4c1770dda21340da817f015a052437f800f00824dcc28181cd15c62a0c57b92b10bde2be43908ab515b507360bb868b15362abc19d9426836b1eec0bb937d0e2e5124a4d92c91705062e1f0817787ba183c0749449019a1bb437f80d710e61a2c9f6417387ca2f1a0a1c659191504ce5558a2513862d02083c56103d9031e373917f189e4d1ca7481cd01e1028603b8d90803701f40f64011814207b40998011046a02842bc8107230a4f9c2e185c1231e00442f186f51995004608385c10b8657ec008825f2bf10046050878d0266004408385e30b8607b42bc801b015a1bd486d8625028601dc0439049010a066406d802114f205cc16580c70566073a0b9c78d03d20f747c0414381421bd4050878d0266041c2f181ed0af2006c03b9049010a29e400f896903de07a2099c0a1002215e441740118036004406d813302863914264814302660044083801b015a1b7c0c5913907c104ce0998143814207b426284cd205e1e3411a41338266079c00880db01424ad408385c10bc602240a1909f0d4e1bd416e41439bfa050a099c0a1020e178c1ee801101b615e495a80ad0dbe132424c841b0d461a4c0bb8173026500460508579256a041c2f185c10b8602b436f80f1002202cc84483dd0992126420d817703d204cc92690c90bfa1b220bbc9ef1b5217f4a4540118022028437a810703da15e400d8d6d02ee195c8c4417784d201dc0a780a3056614fa008c1770142041c2bc85e30c3608bc1b4801082ef028408381ed0036133432a872b231208d2083c0a1020e1fec0f68579003601dc0bb9323036a1f543ca8447256a0eb408c81d3014621a415941b5815a02842bc86df020e19540e0817728e24c8c03b8dfd0ff607b41d686ab0c3e186c16782370a7e332c10b83dd1c8d05de05080770479041e05086f5020e53d43fd80a10af202b436f825102ee186c1234177820e1b1405085790f3e368c123410781421b7c3fd81192832313c08f94f50af2006c056822f046e091c37a811f06ae07b499181b50d5647ac68080a304a20e44000924d104e056c17984d5020e0bfc104817684a318ec15442478142047c11ec1ed0ff604641848e810bd108de0f693e729163a748879547061107d612e8354838b071415c8ca481434e7c0fa80a128e2106413a421f85da07b2050c5eb0cb2028483981f5046e036c10f9073270207d400d80ad0cae1a441c983e10fce111a11bcc4f23864ad473140a1a03e0dc40fa93230142006c0f685eb046e47141764237a03e1b7c00d80a103ea33b41fe837107ee08dc3fd81ed0b824c8c62783570bd64714614929b047a09c42b0911313c908f699181ed19360a842e08d2f02ee17ac61487b1195508de38585e483eb52d432b93d9049507be05686df041608dc0fa40cf83de033c7a084751e91033e23c847f1e7902868bb801b803608f405080cf0f0a46142f240cf8caa4f6200dc247014208f4056824b0c3e006c067424b80e207b2123c0a1047a45042f5423d8142436c11e93d90caa028411e93d90bf61e14234423d81420bdc05080ad0dbe15e466781ed047a08d4223805f1b46293211ec0a103da01dc30f8308845f1b7c6fe8c4f1cc9028611783330141004603b86f50021028611780ad0dbe028480f82870cb2195ca74801b18a2398c68d81ed003a406c03840a1845e02842e085e907be409a050c1ed0af2028400e802f2bf611a495a8449046b01dc18440a184be1b7c07880a129d508be36f94e90f4a08d436f82f9045e08f42f2857929ea1c44056824707f6058c168423d815a170c194422f849654641258235045e094417c823d03da10140384251849608d411784cc849715e406d823505f202b436f83db24c60b42123c0f1201a4ffa11ec1ed0bf602b436f80710c72538c319864120e64bac1e886c8846b08d43c687a50dbe0f7c11e80b504fe08842f485c10af21bd412386a7213e0b72123c0770dbe4f4c008423d846a01dc0f6878d0af21b7c32c84470cae346c184423587be08d211dc021003e008c07f8349115108d68bc85ea845f0f6c9cf9323015a1b7c62785e50b820be471f8115273e17942e080ad0dbe313c71f80db24c60094168413383d204cc864885d1b45084e20e88c08397)) (q (ReplayFast.packedGroup 6 0x5ec15340418082011c026c01d0cb5010600e82a90082049403b80fa8083007415480e90bea0134047801905564b0c020404d804a536405e801d0552013404d81ce809b007415485f5045e007415486db13861efc3dc88470f8a01341f192c527bd026e1d781a6812f025400e82a9075e1bfc000812502fe094c0d381ce8083010415981b4808301dcac290df03a500be78e8daf05ae3c8a00ec0b9064a042497981ed003a194c01785c518a2195c0208b270866275a020c04100321bfc3f6802501d207cc2179269107e1eac3e193eb04ce437c827826307ba50da017c00f25e6194c0f680410b4e009432b8019005e55c4074809725da20d441e906b0ffa08f440e8041004a07ca04bc01903da0104012842f03e500be01292f30212172a00ec1ed0082009400e802f01364a7c04b800f0cae194c14a80e90532006422584f31fd5025e02080e3004a035401784690ca6025c94f8505003a195c80d857b1c49010605c804102124bcc01280c70ca602b427384c8815b02b462840c78cae423405c83150ca61fb41348041066a044437f81ed12960edc05140b98d2e1ab2056c9a1112a172a020c6970d5a423418a8932804b07b4056800f0022031c02082650a0602e415f854f01d2001400c89c915da009426684c925f6126421c80e101de1a6490885e8804b00140088041019a0c9405c801901d200940ce85f1013a1fb414640cd8022010409c82648083009400880cd0082069405c80e9000a006409c832503da054c21592ed107e1e643f6942b13c5054e06392b5000a1334086832b29d209fc13b4139818e02e40088005003203a42f885630d5a210c33d869705521b64315812d88b607b2066c0110dfd01060088005003202e407480af1f620102057c25d1b6607d2020c041017200440748005003204f4a34801103a60f7409c40418022001400c825d018e4ad405680b901d2047c3739347189e53a407892fb015e0434356867b0d2e4b5c6ab8337091613140a9918a804b004402080b900224ab43eb80cd004a02f438840b98d2202e406386ad07b64ab43eb83312421031e00880418082091a05cc691008202b40078011000a006405c8251049a2ad412f850304c2097406394e9050628ec1e38608818f004437282a92b221ee460d40b9817200440e840b9802210cc06383e08083004402080ad001e0044074848f01720a8405e81770e1a169c2c588251072001400c8731254204b45764177802202b400780e9017219ec2478005003251bc427883909664bb4950845f054604b612c812c817302b40078011000a006405c867b0d2e1a4415480e9091e51bc4278839203a07b205cc0110172010407440b98cba09d40088177002202e438784b30cba02b4a0294e9001e0044002801903da10bc24784b304d21fb479f926923e220f40e58f470ffa112c25e805308f6342a13ac0ad001e0044074848f0966001400c83df053e0f6c16094050e1e375406681ed085e1ffc37f83b704e90b0600881778dca02e2020c4b302ee010435e959e83931bfc13487ed075e43fa0bbc691096602b40bb81630e1e47dc51d4177896602b455a8691000a1af4a888671202e1bfc1da81ed25364d4c8ea88830836112c0e483c702ed0106056875b07da36e4a748040857f17942f58c450fae07941c942b98c2e205c35b943e856b4fac1a98339045d0ace37f90de84eb3bcc764420584b205fa0dec3f7075e0b3c0bf40cd819a08141988e4c819b0edc06641ab9aae123c0f940cd819a0b9208ec40308021a6c35640cd819a0f6c1028b190d5a0c8c08782050d32431c47f40cd840a0f7c1ed86ff000a2c6435680ad25360c8c34c87070e1606f461480cd0bca0a7c0f68119110604740d5423d84ea231c11e4019803230020bdc01902f5031600c80c4824b0064092403f803200fa048c0190121057600c815c8557006453942a98032301a153c01916d10a8e00c8b1685430064473429f80323c9214ec019295d0a6e00c896e8533006449742958032251a143c01912310a1600c8b5a84eb0064638426580322c82131c0191701098600c8b5084bf006455d425180322c3a126c019187d091e00c8bc4847b0064621423780322bea117c019169107fe00c8aca83df006455941db8032303a0e9c0191669073e00c8a98839b00644cf41b5803228620d2c0191589067600c8a8e82ff0064516413980322612096c01914a103a600c8c0a81cf02940f6842f00d9035e286800e80970cfc3644041857e1a54304401980321bb4020865a8033006437681388083194c020812d0032012c19f8341037e3aac34794d10d59012e06b804b0dd2194c00c82df0b6d035e00c86e90096180c364865301ae180c34790071c9e1ab428b95051b46133206bc019000e1ba42d686032b46012c36485110d1e2e1c35687b72a0a325a025c1bf00331bb400c93ef000a012a012c0250bd1012e00c80412715006602081db00960f7c00c80d710e61eec79c83dd15ea1fb486f8b7a818f4ad4063404b83b6006437386ed01d2012c62794e9019a039c13495ab18a242ec35640cda9d202b495a92fb07c202d413b404b83b6271c020c04b0082047c2aa40418096155402080cd039a039a066c0d710e620dc066824d045a18620a4d225001d033602083670082012c57583df029203345b841498096) (q (ReplayFast.packedGroup 6 0x3600e800d1452003400e8af7004a00740228659001a2ff40f6807717ea06544cd400d808a007436f8d1b003a011436f8659012a005c04583fb009a1a44020870b005201c4007808d0dea003401cc1ed04d201dc99187ed0145003637a81ed04d21fb4174872b1d02021c824814b00ee03cc01c8f2b1e5e3acc79a800d1b55023602286df012a2a5a026c077008a196403887ed008a1b7c386801d23120114038865904d2007404a8d6b075a43fa023d0ff0dea033a022c095002e022c1fc801d008a013405b82bb0169011604580450e16013400e82a9012a02dc30f831f0dfe51c404b90fe808b022c04a8071003a0114023808f016e186c30f831f0dfe02f4182809705363812023c04508560094038801927d650dc133825d0a424e3c023867b06561c32022c025003a0aa404a807101221c3435f808d011e030c022961724660722061c071011e0064012809501d21fb4950883f0f862c5415a4091812a005c34880290cf61a4404587070d561a6400e80950122006431a80b7016b1bfc0628000812300740748095002e022c1fd800f00e2183c143827701221f8c18f8269037902463078071004a0242045c02501161c449c08713011a19ec02340918fda06aa023c071011e011c0f6408b8116025404886df0dea2a5a048c095075d022e048800f012a005c038801d004a02d40c38691050601140d190730d7e1af404682c7055219c4137848b09ce172c10881ed003217bc06380c306ba2d040458284818f2bcc0458264816b02440388095002e009405a86c1011a1b7c1ec80cb1396023c8ff82cb0062216c3f6835d045d02d60488095002e1c3c33d9281016a03649d78207019a031c06483050502332a063c01d018d033633d8071003a023c06480c7a7b2031c80f40c9801e01c401280e900321fb40d589fd1aad030e00c815d04ba0ce40ff8f6f034902d63b080250b950246038801d004a083406180b50192010432c808f00ee0242064c0c3016a08341dd91e327aa009404687052076089c66586ad23c214ca061c0250d220a0c35e913a816b02dc106801d00821c1405a40b7812a19641d740b5812a41cc1d7409580e200f400e83e10cb6506419f83f7016e0254038803d268e1b9c00e802527b202d437a89250196478c0d040b780e24c4c1fb83e080db10bc052806c816b07b4134865b044a02d4991872b010e412404280cf01b2008400f80ff12e2451c06181b9038902d613487ed19350256038843307c101c60388095016a058c94f8691253603e417384e7235501c603880b58dce0252038c071012b0f6c00b4071812a013403883db003a346c012822503da047c04a80b50ae602dc16680ad01a22bda05bc1ed004a007404a811f1a3602d42b98225019203340709387016e2e5a070ca1103da047c0ca8986819b262c5098195172103262b982250676033405680c901a3116c04940c9867603240c18ed314dd03260c88a28816b08945798b79067602d406680c918da064452a40cda70e0644adb40b594d235d40a1407187b6047c04a801d004a03a457c81ed00e2346c112886f016a323c63780c98ac202de22d80ac816b03a42b980b5015a116c5c98a591da626e205aca77032a2752056cef10dea3c02038cb9914e2323476989ce80934d8c02b4047803a0aa400c802527d6099c10c8092808306ec807813120c5005e02086df004a005c90c869904824ebc00e8659016e011c11d81c11b3e02d40f693d9203601240568070818f07b432c86f500ee021c04d888281731e2423840b7802e010436f8025016e38f4656921508cd02de0128041002e367c023801d0dbe4f640f68659075a407c6b58077051602d40438ccb0a5248146d480b705121ed416795b707be1fb205bc785250647448188348808f005c02086df004a011a04dc795062d0126aa8844c802f010436f8a970082005c83995a9016e1b7c4368d1904ed005e05b80410136005c02486df10da196400e869b0172143444a85a301e235dc35593e303b2077c9918114817300942be40b78082026c00b80490416171c2d040ad98aa055c184812b0cc1012636f80c90471005e00b80410cb209a400e8d6b256a02b41f08049195a082c6e18e5529be02dc2664049802e0f840e180410cb202d4134801d0dbe1ab4063869b256a07b4056886d0b0e03c408e846701e6422405980770992166454b83ad1ada1e54186853f1a8e32a40cc80a303ee01248a89314816b08fc02040178172010436f80ad013621b432c8025256a033434d86ab01a203c423380b50992133417c95df2506005a068cd73272902e606880410dbe007406680c70171034604d80410dbe196400e83df0a1a35cc6bb952d0b3e06dc95c40c78f124c8205cc0410cb2111c0f680b921b6031a066c0410d5a0cc473340b98082196422381ed015a02e43c680c7846a092a05cc04105f20cc43558e66815b026c02086df0cb200744d582710c0e421c289850d04f6008405693812bbe0bbc264844f00ee07b4824830900e102b604d80410dbe26ac2868271210e00842898659015a0bbc0af40ad8136010436f89ab004a09c484382bd1cce034492185130472168204dc0410dbe058c2e38aa0808f36e44e58162808b00741224041803a00940209537063e479c387808d008a0caa020c01d00820ebc37f80010552) (ReplayFast.packedGroup 6 0x41247158e2f01ba008c06384711c59034600d8cb8819b11c40ab40bb997202dc716404f82820adc02740af816e3e9a052c655000901cead8815680df0754112404d800a195c23740379e9a3d4c0618f50804f195c002401d9fee3ffc05a8d5a80331964002c0cd0009001e8178162800b001c1ed8263046e00640028247045a1bfc0784007800e0f74002824700321bfc11b822d0099001e0028019048e07bc11b81cd014a08b412e86ff027a507c0688c6102c1001600e8007001a00dc002802727da2ee41db86ff000a0a7c09e806f0bd617a48c28e2d1f7a14b4266878d0265001e0f7800701d21bfc01b8019039a02bc11b400783de08dc006800700321bfc01b800d055217bc07d813d286100de00693ed07be07c41ee8263067600340ed800501260a1c013801903de09741a681070f7e1ee441d87c50f9220646f88b5d045e035c90d804d085614cc0a380bb13c20cb401b80e900e6039c1e140bb82120062026c263216e07ba013c23701ea1bfc00c8169046e009c02686ff01ea02ec266842b01e103d601383dd04c5013601383dd04c607bc11b801904ba1bfc19d800d012604b41548643045a4b5c074815f048d009e37f804d001a0f6c013801927da091c07a826282d3091c07ac22d01e3003400c832f01e2190a026c1ef004e091c00c822d01ea0062013c04d03de0134013800d286203a400c93ed015f04f4057415f800e0072013c00d003a009c0af80078d1e55cc301800726a61ab403e90ab20d205a2026c177012604b4154800d27da00640bf804d037e03a20bbc3db04c505a604a85e882c7035c0c6400582c6003402b81db046e05a41318027003a13fc36b8005003205ec40688170f92540c3e185ef0be20aa40748eab055e460c0bb829c82f7155c0134177800a00640b48263046e047c10290de82d3015c1ed809309fe07bc11b8163003a001400c83dd04ba0a6ca1682b90a45058e02b801d000a07ec00c416185523784074415f825a0aa20aec52903aa03cc0c64157826604920a9c0b51dfd05369698cf7018633d20a5c0f30287338c05b8fc11d8e16247dd413997be16cc6494133826634cc05b8fae8267031c0598d3482633a247e5817d02f234e485f8ef482573c1c78185891d5d04967d98d39017a3ef208ec00d2771042691f82a881e703cc7e240ff81da037407184e481f7097496181f481f337347c882db1e6103d611b854b039903ce7e685891d9503c600c825927d9039e0cd808c81c3035c29840d183ea4b046cd40cf840e339a066c005003900a603e8028819711540f640c988ae07b2063c47303d9031627881ec818711e40f640bd88ee07b205bc47b03d902d623e81ec816712040f6407b80f607b2051c48303d9027623a81ec812f12140f640958b0e174a048c5872121003e2cf800e811f1684007408d8b46003a045c5a5001d01f6251800e80f312940074073893e003a038c2111cc901be03781ec80db01dc0e3405980ee0582026c0771ae9012603b82ac808f4a0c03940458eb206ba021c07702d101061a18c78807f0094a5b403d80ee31ea017c0771ca5007600693ee802f568c135400d801a0f7400683df002e047c0178263046e007415481ef007a00642f78cee805f00341ef81ed0dbe1964006801d004a09a401f811f268e01043f68043008a0f8c1ff802f0d224a7c0b18249136e0a940268b7b15ea2fcc86f87b90f821f2440a9183055e21140d0804721fe10ac37a903b063226fc2b28048809b00fc02080430cb21fb408f804d00b244b45084059807e0104021811f0cb2009402c814d20ee2aaa02cc04d0dbe009400e800d0cb200fc9a380410086011401781630d220924273848b0b4e0ffc94f82a5136e0f8c3f6811f04d207b4972805915362a8c86b929b0166066c83495f9099a07a405191111935016634592a3103620fc3e1845121be1ae40cb8b74809b009400e800d0cb200fc9a380410086011401787ed023e07b44f98a83254620fc94d8799064a50aa017c3e30fda047c1348611009a48fc41a883f10961eac3e1814d00b22b8c5418af905624aa45818f1b05c20c941b8809d0a7a4f64313802e80b31fb491f883f0f8620f440a811f04d207b486f834d14221ae498393d900ae2dd42b9807d08b608ac107404d96f62bd45568bff067606a486f4045807e0104021811f0dbe196498982830cf601145bd8af5155a289c0e38bfe808b00fc02086590dbe0a0c989867b00861fb491f88351096011457180591505011601f8041023e19643f68043247e20fc3e193130cf607b486f8a9b04322dd2021c03f0082047c36f8659001a00743f68af712162ff45be80430c860a0c215822d07fe2f0484482a4808728a457b8bfd16fa35d4602404187ba003201fc00d07ba005a006c01d004a01c404a804103da0114006803f0cb235ac1348bfd0fda2fcc5a184f304f23c5a01fc1ed00ee025400b8071003a0094154865b075e023c05e9457052600fc68d857b0ace53c2006c045012a005c0068043048e19645df40458082025400b800d00860074307865b008a2bac5e08079167101160f68041012a01c400e8025008a2bcc4ba8a8300da2bda022c42f04b203d430c883f0f862d140998a9300da2602020c041012a005c006804300e200940bf8659144e278c4aa8a2501ce2872020c01d1451)))) (q (q (ReplayFast.packedGroup 6 0x7a42668067264601dc07385411d0a05b47774067a6460f7429993ab010d010e01e806b044a01dc013807f0c4a1e3404291d5010e4c8c86d9049007e430c06d80d901ba007c03a955d19ce003400c82931bd6209ca3c80011306010c03380c51f2a448418582970fda0b4c1a5407f804e000c035807700fe4264296846d02ad01fe01e87388027100c009406b80ee01aa03ec00104f2000c1ae804306c20d6c0ae87db1d0d01ae013803d009a01ac0a780d080d7053c11282172b6e37da01ec027007901a60968092807b000c07c803d029e013403b80e7197203a400180f9007a01340a7807701ce014e05d8074809b064c09f805680873e940638fa6807b009403b803d1d021e340439323010a17a40f484cd28f20f7433f8dcb02e602c201ec3dd007a01dc0218027004a100ca38801b1a6a13846984043800601d403b8133004a100c07c812f0f12361c236918501de03b405286410bd23934000804302ee006c699403d80ea00f40018077004a0f746f68d3100fe02cc0478fa4807b0094079400380ee000a009c001007a04ecab74003802652d4001402f8002040c07e8627266d000e0018075005e030c0fe8117024a05247d7804d280201f2017d3230027009c04f40038006048c08b40038292006408b8125014e3e4c35681190c6a01d47df84d300d601a40638fb50112014c8b2801328f209b477b8fab005e000a053c07500d604448f0901b1f6a008c0638d10813f01ac03a409da46617342624081867e101a035c08100d651c407d8fbe810302040fe80971a6502067da80b31a7501f60618faf09da13ac7db8f1f0bae2fea035c0c3016e34ea028c39107160cfca42403780a200dc04b80c31a8101466a18fdd016a3f8201bcd45016e3f7a009c27d002500b60168fdf1fc2031c7ed402d805a3f7404e8fd8805b07f40618fd68027014403582c7004200b401886490026037401a802708e200dc00c8677049622bc08a406b8026009c00694b6805300c401680210c920b1c339401381ba00d4013847104960434028803701b200b42f5800d00320f7435585d122e6132408d801300510146028806b001a41bc0928117004200c40a88037014e008401a802d235e049406c803125ed01ae0108035005a01448d7812501ba009c238803701b200c4006906f049605941ca80810a5628c2028c03701b200c40b583ad020100160a68097016e001201bc0dd006a11a4087824b006e0064ad84037803200da00ec01d00a2354c0618d5c80a3025c05b8ffa806f009c087824b001a042c08980dd01b2036c01a80210896132435686a900fa02540ad80510a621afc08b8397013e09a40358037015b024c02ec5a90b662fea028c0d901ba02540ad879a8077009c028808502fa00ec125816727ce11b201dc05100ba10ac03a887702f605f40428f750016059c00c803b0bda1b1420f82130f3602b409393872b6e0114166412799ee054c78240ada56a00340a383df03ce077432484c9015a1ab49de89910ba2192a056d2dd21561744a9f403b80ea21dc0bd817d00a2002c0b38019001a3dd402383ad00ba10ac3649567066e0d04935836f235a0f7c09386ab25ba42ac01d822903ba058c056812a824f01d4028808502f60e5c0bc8a2f024e0d3c3df883b13d2241c513400b8bb6002c887417da1d601d20bdc07521d60144013807510ee02140bd8167049652cc008821482f3356465889ad01a605e20bdc08502f6092c9f391c10bc905ee00c85da808f187c0234179816a34320bbd43d03f6336a09cca2f0e322892056c0ad0272067c0bc81b2815b3ffc0bc8ea0800b02b4002414d829a00120b4c303000905864fa800482bf30240024121824200120aed4590009056e3a7800482ab20c40024149a03e0012098cb55000904be3788004824b1b8c00241238dc2001208bc6f7000903e62bc80048103422c19e4051800a01d41cb815500a2020472080b52646330a040c051004e51c2028c00500ea0e5c0aa86f51c76028c04e8cc31c8202043c68e1b01f2389c32c86572466059c2638541052e3834028800500ea0e5c0aa8e3b0146412466140f9800a38ec03a839702aa028c8ea8cc281e70f7420140cf800a0d0c01886e3051e0e44a54948c811b27dc52b825d13c901d603b814900ea056c098808d205e0494047cda90f2a0014378800a811b001403b81231dea01d40a4815b026202342bc85e304b603cc047408d80ee048c77a80750292056c098857d044a4c74294815d03aa033c0464075800a01dc0918ef50406052469c80750036018c99694fb02ca39c47178031005600cc08b812f06861b8c0c486c91f96057c2bc8225263a4be411481c307ba11a46148f911f7a37341ef889d04de420c79880f91f0e45344f282310e82032c1a8415f800a1b8c03b83430d92048c77a81490afa178c00780f3205e049430d8da2824701dc0a48d39031e060493b8fcb1c5e01940918157220240bc9968e6d01e603b40c593e708d1052603b8e81010a41240438e2f003e03640b29036800f476c003413d90ee0782084ce971a8903ee04b8d3481eb041c5ef403fa64602140a44011800a18542f285eb0cae4b3c008920d007d03c68138207012900461038005204e15d4008809500fa530a01bc005006e1bd479a40e9a8e238ac0598e2e81a30344073d323010e) (q (ReplayFast.packedGroup 6 0x5e33d801300b61a14341867d00a6024c01680191d060b4c01a80150c461be4096810700b20084031801b00f6012c7bd8051002e1b0c362805e8097005401c8b251fbe012c1f4834a80a300b4169801504663e2404c805080bf0ee437c80ef01da27ec14783951cda390c4f981410a62015a02dc67b002600b474182d3002a014c33e8623012604b408380590042006c02d80ef051e3dec1198f890586284202dc67b0c461a1434180530026024c0968015005a01640108063003601ec08382d30cfa1ab45928f7b07b608cc4718f8900a3006400186ad00a231447a581eb0412332200bd2030ce21274273807913f600dc00e801680b311bc43f80fe805b47543564021825a041c6a84013802619f431180210dfa00b400c8a2b04d22be400d8d1f003609a457c8015159e019412981ad18ea041c68740218cfa28ac00c86fd0026008433e8af9002a006c02c8d45007a33540608d0504b22ffa010d049010e1e3486d91d50042036c89382f880b3006c00a862300b200b402d8056805b00549918d61005901663118167035a35043138d148027005433e86231456016402f806b07b62e4c00d8107002501ae00a867d007228ac02f81ad0c46059c00c8af904d2006c033854d04a62b3a033ccfd0c4e3422032c01b002a31745678e970282094c70780851a1d017e00c8af917fe015c0fd8e97169a41b202cc0190cfa28ac57c867b17fe006c12c8c8100b1017657a87e915d5016e00d810880a70d5c017405180be4dfa002c0770009000609e8000809f01dc027404d82d20002025c1610001010e03b821a808301dc86f403d86ee000201cc371000100d643b800080670dcc00040118032004200ec15b00ba0072018c22501e2056a008c03103c600443cd40318a56078c44f402f875a0002011c0e100de062a00bc447001a28bc2a08ff11d2e041c5244015a1d60002009c12d041d003e03b814f009a015c00782d300263a5c00c87ed13ce1762009c14f009a015c007825300ee0d543e0881500ae4194049400f800227cc007801b1d2e43ac111400f8002089457982cd0ad243ac6ff4003800243ac1254001801a003c08f8027007a008c0ab80010046003c0018027007a006408f879500a50006011800f0026009c01e801902be04dc000821707be00546d18017215605940208cca802f004c00c800f02be008c00a8447256a368c0008217026e009c01e81250072316c02186ad0d8a00cc01780170d2a08748e99101199500be0078027003204944c88ee9177a0e2a011c02708de11b443f802311aa00ca00ac00f004e00f408f81568003003c08f8027007a049400a8001005e00c41c0835902ad00c6000802f001e047c013803d00320b3c3c2805a805f004c0078027007a00640af8a670095000600a8013001e009c01e801902be047c00090ab197a05946d181568003003c0098015023e009c01e801902be04941ef833109ee00041c0828f06b201ca000c00f00ea1aac08f8027007a0004099846f10fe00ca000c00f023e00040098027007a00640af947114ce04ea00ac137001e047c0098027007a00640af8023006a0f7c27b80150d560cc40ab95b114ce0a3c0d840158026003c0af811f004e00f409b803507be223c27b802303f200c40288043005e0e2c019801519950146007801302be009c08f803d0072055a01ac0230026003c013803d0032057c08f8269006a055c020804b80720b3a020c00f238a0c4c8344023801e009c092846f00460d6201cc0192b62451c3564035804e00f46654033801e0494019804b01da27ec732838a806300c40078125149e3e0c0204013804e004a019cb47001d008e19f800f01de27ec0904013801e00f4001857d024a047c0098023006200d41a0846d18b6055c29381a08027003c01e80130c1e049408f80eb01de4be4237815700662ef434a8d7f007100ce001860f001e047c04d8156804701d4007803d024a047c14780230722048419f89fb00a211bc0994023801e0a3c01180030afa00f4009860f023e019401980cf08da0f6c01c815680cb4cb4007811f02ca4404076818b08de055c6df814a8047000c2be8075001e00f4092811f003e008c62d846d0d8a055c2208051265a0594038818b028603b420840518006004c3078795001e00f409280511995010e007812518b60cfc06c906f246100f60078125010e412406d80d90042007c147816518b602041c5401380320472007c0770026009c01e80130006333403a92452aaa4d9c0138019026601940979549000239c4002800f008622bc6f585e92b6e260c00d911c801f01d409981e9001e22bc0a540438296022a01ec46d08de00cc076816a8027009c01e800d0272010c00c80a90025016e0ab93210d59004e01e8067008601dc009801900b6000c167806b07be42ac114809a80d7010c033801300ee006402d82cf000604bc0ab806b07be4b72035c3dd0171016e149829101de00d48b980cc8027010c259806700ee003400c83df07ba09a4201807510c2016c96e809d002637b40578d3080270034355801280b700042018043059e37b47c58f2905fe1e1c6e281e500b5019e0428067008601ac00c800d00ea1e349918077209200840118291010e0374a3c83df08e201f40418f2d018e3caa033c0431d02019a035c0190151019e00c878d2646) (ReplayFast.packedGroup 5 0x5429885110012059400b401d800e002400a802b01aa037c1ee816505e2005e1108a308023009400a80d901ba179404a80d70a5e00442f54009802a06b2002c005024d001e0068023003a005c5fd802f15e62de4004803f01ae049400a80e10a5e04dc023800700760014082801f20fa4ddc01b83e70126289400d81071cae33746a8824f04ae032c0648158803f035c00a92670066038200ec009002a00a40704009803e024c01780091d02009c00a802902ce14c400e86c30a22081c0b2809513f613bc27380e5252e19e40108c051452006c0838d22804304b40098ffd1ff2025c6aa401f8126007c01780091d02009c0118bfb145e03e42f286150052059c0aa80950a6227ec27784e70d86039413992970cf200e464c801b004100e607c803901ea006c69140398a061b6409685f50c5e212440f81070a8d007e2d3815b0159002600b80ad002e007c0048a951e0e00e477e801503fa02cc0d68cf88073005c00f8009152a3c1c9918cfb002a025c784401f805e049400f8015035a14bc12586c702ce16b432080ed13f604d200fc017005e024c54a81252646005400e81670c6647c420c864101c603b44fd80391cca0394a6f8ad48013008c5798b79152a024cadb8009264610ac0498a95002a00746a480a501424e1a004c02f024a00540d68009003a14bc6a480bf003e1b1c32080ed13f64bda011c015004500e699680910a720d0cac64033831607749fc4023835a00cc01181ad01ae03842978137000e00ec2f080048067009c2ea8a9502ce00b2011c5d5004e4c74740948708de0054011802d803a024a014c02702ce02140088002802f03e42f54013805e19ec3118013002e00a4019801904d200540838039005a06240c780a3016a382c79e8ed90022176a016c017002600a400c8107007219ec311803304d200b40338b250d5900e6069808c806726dc19f80388053005c00a867b003200b4134805f0052006c68780331502094c12a8ae6806719ec016801904d2005400d8d0f0c460cfc01c802101a500a633d8013005a005c00a862300b20cfc01c80330042013402d862707c600a468e4039806a109435692dd08e100ce02c8017003219ec0168035002a018c02880390066019431380bd1cf63ddc0ba816f01ee012c70e406584d20192031c013002e0064134801500c601963f68f4a80c70f8c00a86230cf604b405b819f005300a494b93330cea2fb41ee86c32296003c4f24059802e004c37c86fd00b1017e00b801904d2004c00a8623077226dc3f680691e95016e0268d450c4e00e468e40598c4626dc33d802d00a253343564051802a00da025c0110015))) (q (ReplayFast.packedGroup 4 0x15c0028009000e00644cc8145029e3a5c00d804f270e0054111400580120012001c00900322ab4000800f0012000c00680191805000e0048003000b006451340038032000400480070fda00140298b43028204941348aad0026188c74b83dd16f601b45ff80151c1e26dc042800b000500260008057000e07ec74b8170800f001c00c8af4800f009c57b8007001a2bf2003c0010bde27cc02b81fb000e0eac30c883f0f3220d4420860f04d21b54009862b0c5a114c139801b1d2e012419280151e864c8c10f40078032009c57b80150002015c74b862307be024c4ba814f025a017409f8c231c85001602b8001802a001c0068001005203841ee803080030014000800d002e004495d801f002a00240164017802a0024002800101b200d429886c31cca28c2002c015004e059a000c00707ba001c017833f006a005c63e8001004e467c1108575040656ca000c017026e00bc0048015000e00740018005085614ac00082cd2b6e4e1c09885ed0089007600a92ce802f002400a8017003a08049968a30803b001c017801707ea03ac19f8035003a009c10180ab0729007600a8535000e00bc00b83db2236391400e80ed00aa04a429885110012008401e81d700c200644b88243030a56da010c007005e0fd4075833f006a0e5401380aa802f) (q (ReplayFast.packedGroup 1 0x96402b83dd16fa01043df883b03f64b441ef8aae8017009c0018a288013000402b81fb0006001c514804313350016001802717f9000e00183df0002) (ReplayFast.packedGroup 0 0x32009c00280090002000c00380050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37732 : (runProg 6 (evenMask 217) (s37732,get4 s37732 0) p37732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h76 h84 h90 h94 h96 h100 h104 h107 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s37732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R Z7845 u104 104),(R u1 Z3 1)⟩,⟨(R u71 Z733 71),(R (R Z5087 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1600 u96 96),(R (R Z5641 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2542 121),Z7082,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3868,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z940,(R Z5194 u90 90),Z940,Z940⟩,⟨Z1831,Z5817,Z1831,Z1831⟩,⟨Z2838,Z7241,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4445 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R (R Z5355 u90 90) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6795,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z7470,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4953 u32 32) u96 96),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1381,(R (R Z5519 u32 32) u96 96),Z1381,Z1381⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6903,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3489,Z7639,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R (R (R Z5118 u32 32) u84 84) u96 96) u107 107),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1698 65),(R (R Z5678 u100 100) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7118,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z262,(R (R (R Z4138 u32 32) u84 84) u96 96),Z262,Z262⟩,⟨Z978,(R (R (R Z5235 u32 32) u96 96) u100 100),Z978,Z978⟩,⟨Z1903,Z6716,Z1903,Z1903⟩,⟨Z2865,(R Z7284 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z402 1),(R Z4472 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1174 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2160 u58 58),Z6819,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3319,Z7512,Z3319,Z3319⟩⟩,⟨⟨Z615,(R (R Z4990 u32 32) u96 96),Z615,Z615⟩,⟨Z1403,Z5586,Z1403,Z1403⟩,⟨(R (R Z2345 u110 110) u125 125),Z6934,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3524,Z7714,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z5138 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z5727,Z1756,Z1756⟩,⟨(R u116 Z2649 116),(R Z7153 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z296,(R (R (R Z4262 u32 32) u90 90) u96 96),Z296,Z296⟩,⟨Z1056,Z5276,Z1056,Z1056⟩,⟨(R (R Z1950 u46 46) u54 54),Z6742,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z7338 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4650,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1276 121),(R (R Z5436 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2206,Z6849,Z2206,Z2206⟩,⟨Z3375,(R Z7541 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z651,Z5035,Z651,Z651⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5603 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2435,Z6982,Z2435,Z2435⟩,⟨Z3569,Z7751,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z887,(R Z5167 u84 84),Z887,Z887⟩,⟨Z1787,Z5778,Z1787,Z1787⟩,⟨Z2738,(R Z7197 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z325 71),Z4391,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5325 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6767,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z7412,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R Z4915 u84 84),Z519,Z519⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨(R u12 Z2251 12),Z6884,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3437,Z7589,Z3437,Z3437⟩⟩,⟨⟨Z689,(R Z5059 u84 84),Z689,Z689⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R (R Z5621 u32 32) u96 96) u107 107),(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨(R u64 Z2474 64),Z7046,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3642,(R Z7787 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R Z5096 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2550 121),Z7087,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3884,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z954,(R Z5200 u90 90),Z954,Z954⟩,⟨(R Z1842 u52 52),Z5837,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2849 u56 56),(R Z7252 u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4451 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5363 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),Z6799,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3256,Z7483,Z3256,Z3256⟩⟩,⟨⟨(R u12 Z561 12),Z4968,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1387,(R Z5527 u100 100),Z1387,Z1387⟩,⟨Z2310,Z6907,Z2310,Z2310⟩,⟨Z3500,Z7669,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R (R Z5122 u32 32) u84 84) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u65 Z1704 65),(R Z5688 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2633,Z7128,Z2633,Z2633⟩⟩,⟨⟨Z269,(R Z4162 u84 84),Z269,Z269⟩,⟨Z987,(R (R Z5239 u32 32) u96 96),Z987,Z987⟩,⟨Z1919,Z6721,Z1919,Z1919⟩,⟨Z2877,Z7295,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z422 65),(R Z4500 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u32 32),(R Z5406 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2166,Z6832,Z2166,Z2166⟩,⟨Z3327,Z7522,Z3327,Z3327⟩⟩,⟨⟨Z625,Z5002,Z625,Z625⟩,⟨(R u12 Z1410 12),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2402,Z6942,Z2402,Z2402⟩,⟨Z3531,(R Z7736 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3791,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R (R Z5148 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),Z5749,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2656,(R Z7158 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4278 u90 90) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,Z5292,Z1070,Z1070⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6747,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7356,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z484,Z4669,Z484,Z484⟩,⟨(R Z1282 u90 90),(R (R Z5441 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2212,(R Z6858 u104 104),Z2212,Z2212⟩,⟨Z3382,(R Z7547 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z657,Z5040,Z657,Z657⟩,⟨(R u94 Z1476 94),(R (R (R Z5608 u32 32) u96 96) u107 107),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2448 u107 107),Z6994,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3589,Z7758,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3839,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5173 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5788,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2757,Z7204,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6779,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z7434,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4921 u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1365,Z5501,Z1365,Z1365⟩,⟨(R u12 Z2255 12),Z6888,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3446,Z7593,Z3446,Z3446⟩⟩,⟨⟨(R Z700 u110 110),(R Z5066 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1569,(R (R Z5626 u32 32) u96 96),Z1569,Z1569⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7055,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3651,Z7800,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z5661 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7092,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4071 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u84 84),(R Z5207 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z5845,Z1893,Z1893⟩,⟨(R u120 Z2853 120),Z7258,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4456 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5376 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z6807,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7492,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z4981 u32 32) u96 96),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1391,(R Z5553 u107 107),Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),Z6920,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,(R Z7692 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R (R Z5127 u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,(R Z5700 u100 100),Z1726,Z1726⟩,⟨(R u116 Z2640 116),Z7133,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z287,(R Z4176 u84 84),Z287,Z287⟩,⟨Z1032,(R (R Z5243 u32 32) u96 96),Z1032,Z1032⟩,⟨Z1923,Z6733,Z1923,Z1923⟩,⟨(R u57 Z2940 57),Z7303,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4555 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1212 120),(R (R Z5418 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6839,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3341,(R Z7526 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z635,Z5016,Z635,Z635⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5594 u32 32) u96 96) u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2412,Z6955,Z2412,Z2412⟩,⟨Z3547,Z7742,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,(R Z5155 u84 84),Z869,Z869⟩,⟨(R Z1764 u100 100),(R Z5757 u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2665,Z7175,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4319 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1075,Z5301,Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z6753,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z7379,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4904 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1312 u58 58),Z5462,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2243,Z6865,Z2243,Z2243⟩,⟨Z3388,(R Z7558 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5045,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1484,(R (R Z5612 u32 32) u96 96),Z1484,Z1484⟩,⟨(R Z2452 u107 107),Z7005,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3608,Z7763,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5179 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R Z5800 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7211,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4434 u32 32) u96 96) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 Z1113 94),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2035,Z6784,Z2035,Z2035⟩,⟨(R u116 Z3105 116),Z7446,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z549 12),Z4931,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1372,(R (R Z5510 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2259,Z6892,Z2259,Z2259⟩,⟨Z3452,Z7601,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5073 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1579,(R (R Z5631 u32 32) u96 96),Z1579,Z1579⟩,⟨(R u57 Z2512 57),Z7064,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,Z7812,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u12 Z771 12),(R Z5113 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1689 65),(R Z5670 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7100,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z972,Z5220,Z972,Z972⟩,⟨Z1898,Z5865,Z1898,Z1898⟩,⟨(R u120 Z2859 120),(R Z7273 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4464 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5381 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6811,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7497,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z572 12),(R (R Z4985 u32 32) u96 96),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1396,Z5573,Z1396,Z1396⟩,⟨Z2336,(R Z6927 u104 104),Z2336,Z2336⟩,⟨Z3515,Z7701,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨(R u65 Z840 65),(R (R Z5132 u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z5709,Z1743,Z1743⟩,⟨(R u116 Z2645 116),Z7145,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z292,(R (R Z4204 u32 32) u96 96),Z292,Z292⟩,⟨Z1046,(R Z5257 u100 100),Z1046,Z1046⟩,⟨Z1931,Z6738,Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z7332,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4614 u107 107),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u57 Z1239 57),(R (R Z5432 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z6843 u104 104),Z2196,Z2196⟩,⟨Z3357,Z7532,Z3357,Z3357⟩⟩,⟨⟨Z646,(R Z5025 u107 107),Z646,Z646⟩,⟨Z1447,(R (R (R Z5599 u32 32) u96 96) u107 107),Z1447,Z1447⟩,⟨Z2427,Z6967,Z2427,Z2427⟩,⟨Z3563,Z7747,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z879,(R (R Z5161 u84 84) u107 107),Z879,Z879⟩,⟨Z1771,Z5769,Z1771,Z1771⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7189,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4371 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,Z5312,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z7404,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4911 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1346,(R Z5476 u107 107),Z1346,Z1346⟩,⟨Z2247,(R Z6874 u104 104),Z2247,Z2247⟩,⟨Z3427,Z7579,Z3427,Z3427⟩⟩,⟨⟨(R u94 Z681 94),Z5052,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1499 u125 125),(R (R (R Z5617 u32 32) u96 96) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2461,Z7038,Z2461,Z2461⟩,⟨Z3620,(R Z7771 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3862,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z926,(R Z5185 u84 84),Z926,Z926⟩,⟨Z1823,(R Z5809 u107 107),Z1823,Z1823⟩,⟨(R Z2771 u125 125),(R Z7222 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4440 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5348 u32 32) u90 90) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2054 u56 56),Z6789,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3211,Z7461,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z553 12),(R Z4946 u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1376,(R (R Z5514 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2280,(R Z6896 u104 104),Z2280,Z2280⟩,⟨Z3458,(R Z7613 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5080 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1594,(R (R Z5636 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u57 Z2522 57),Z7073,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3672,(R Z7826 u104 104),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1601 u96 96),(R (R Z5642 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2544 121),Z7084,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3875,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z941,(R (R (R Z5195 u32 32) u90 90) u96 96),Z941,Z941⟩,⟨Z1833,Z5821,Z1833,Z1833⟩,⟨Z2842,Z7248,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4447 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R (R Z5358 u90 90) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z6796,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3237 u61 61),(R Z7474 u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z558 12),Z4959,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1384,(R (R Z5520 u32 32) u96 96),Z1384,Z1384⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6904,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3491,Z7643,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z806 u76 76),(R (R (R Z5119 u32 32) u84 84) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5683 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7119,Z2613,Z2613⟩⟩,⟨⟨Z265,(R (R (R Z4139 u32 32) u84 84) u96 96),Z265,Z265⟩,⟨Z981,(R (R Z5236 u32 32) u96 96),Z981,Z981⟩,⟨Z1905,Z6717,Z1905,Z1905⟩,⟨Z2866,(R Z7286 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4478 u100 100) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5392 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6825,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z7515,Z3321,Z3321⟩⟩,⟨⟨Z620,(R Z4995 u100 100),Z620,Z620⟩,⟨(R u12 Z1404 12),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6936,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3525,(R Z7723 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z5140 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z5736,Z1757,Z1757⟩,⟨Z2651,Z7154,Z2651,Z2651⟩⟩,⟨⟨Z297,(R (R (R Z4263 u32 32) u90 90) u96 96),Z297,Z297⟩,⟨Z1058,(R Z5279 u107 107),Z1058,Z1058⟩,⟨Z1957,(R Z6743 u104 104),Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7340,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z457,Z4654,Z457,Z457⟩,⟨(R u121 Z1277 121),(R (R Z5437 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z6851 u104 104),Z2207,Z2207⟩,⟨Z3376,Z7542,Z3376,Z3376⟩⟩,⟨⟨Z652,Z5036,Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5604 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2437,Z6988,Z2437,Z2437⟩,⟨Z3570,Z7753,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z5168 u84 84),Z897,Z897⟩,⟨Z1788,Z5781,Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),Z7198,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4408,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5327 u32 32) u90 90) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6769,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z7413,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4916 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1361,Z5492,Z1361,Z1361⟩,⟨(R u12 Z2252 12),Z6885,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3441,Z7590,Z3441,Z3441⟩⟩,⟨⟨(R u94 Z690 94),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1553,(R (R (R Z5623 u32 32) u96 96) u107 107),Z1553,Z1553⟩,⟨Z2487,(R Z7048 u104 104),Z2487,Z2487⟩,⟨Z3644,Z7791,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z745 71),(R Z5098 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1605,(R (R Z5648 u32 32) u96 96),Z1605,Z1605⟩,⟨(R u121 Z2551 121),Z7088,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z194,(R Z3903 u84 84),Z194,Z194⟩,⟨Z958,(R Z5201 u90 90),Z958,Z958⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨(R Z2850 u56 56),Z7253,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4452 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5365 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),Z6800,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3257,Z7489,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z562 12),(R Z4970 u107 107),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1388,(R Z5530 u100 100),Z1388,Z1388⟩,⟨(R (R Z2316 u46 46) u61 61),Z6910,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,Z7688,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5123 u32 32) u84 84) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1712,(R Z5691 u100 100),Z1712,Z1712⟩,⟨(R Z2634 u52 52),Z7129,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,(R Z4167 u84 84),Z270,Z270⟩,⟨(R Z994 u52 52),(R (R Z5240 u32 32) u96 96),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1920,Z6727,Z1920,Z1920⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7297,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4505 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u56 56),(R Z5407 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2171,Z6833,Z2171,Z2171⟩,⟨Z3328,Z7523,Z3328,Z3328⟩⟩,⟨⟨Z629,(R Z5012 u107 107),Z629,Z629⟩,⟨(R u12 Z1414 12),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2407,Z6949,Z2407,Z2407⟩,⟨Z3534,Z7737,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,(R Z5149 u84 84),Z859,Z859⟩,⟨(R Z1761 u100 100),Z5752,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2657,(R Z7163 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z312 7),(R Z4283 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1072,Z5296,Z1072,Z1072⟩,⟨(R (R Z1975 u110 110) u118 118),Z6749,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3018,(R Z7357 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4686,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1296,(R (R Z5442 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2213,Z6859,Z2213,Z2213⟩,⟨Z3384,Z7548,Z3384,Z3384⟩⟩,⟨⟨Z663,Z5041,Z663,Z663⟩,⟨(R u94 Z1478 94),(R (R Z5609 u32 32) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2449 u107 107),Z6995,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3591,(R Z7759 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z913 u84 84),(R Z5176 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1814 u100 100),(R Z5794 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2758,Z7205,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4428 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1107 94),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2021 71),Z6780,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3069 u107 107),Z7435,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4924 u32 32) u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1368,Z5504,Z1368,Z1368⟩,⟨Z2256,Z6889,Z2256,Z2256⟩,⟨Z3447,Z7594,Z3447,Z3447⟩⟩,⟨⟨Z705,(R Z5069 u84 84),Z705,Z705⟩,⟨(R Z1574 u32 32),(R (R Z5627 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7058,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3653,(R Z7803 u104 104),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R (R Z5106 u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R Z5662 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7096,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4072 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5209 u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,Z5846,Z1894,Z1894⟩,⟨(R u120 Z2854 120),Z7261,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4461 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5377 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z6808,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7494,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z566 12),(R (R (R Z4982 u32 32) u96 96) u107 107),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1392,(R Z5555 u107 107),Z1392,Z1392⟩,⟨(R Z2321 u61 61),Z6922,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3508,Z7693,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R Z5128 u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z5703 u100 100),Z1729,Z1729⟩,⟨(R u116 Z2642 116),Z7137,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z288,(R Z4184 u84 84),Z288,Z288⟩,⟨Z1038,(R (R Z5245 u32 32) u96 96),Z1038,Z1038⟩,⟨Z1924,Z6734,Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z7310,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4594 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),Z5424,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6840,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3351,Z7527,Z3351,Z3351⟩⟩,⟨⟨Z638,Z5020,Z638,Z638⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5596 u32 32) u96 96) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2413,Z6956,Z2413,Z2413⟩,⟨Z3548,(R Z7743 u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z875,(R (R Z5157 u84 84) u107 107),Z875,Z875⟩,⟨Z1765,(R Z5759 u107 107),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7176,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4343,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,Z5302,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6754,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z7398,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4905 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5464 u107 107),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2244,Z6866,Z2244,Z2244⟩,⟨Z3390,Z7561,Z3390,Z3390⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5046,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1485,(R (R Z5613 u32 32) u96 96),Z1485,Z1485⟩,⟨(R Z2453 u107 107),Z7018,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3610,Z7765,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z917,(R Z5181 u84 84),Z917,Z917⟩,⟨Z1819,(R Z5801 u107 107),Z1819,Z1819⟩,⟨(R (R Z2767 u118 118) u125 125),Z7216,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z334,(R (R (R Z4435 u32 32) u96 96) u107 107),Z334,Z334⟩,⟨Z1114,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1114,Z1114⟩,⟨Z2041,Z6785,Z2041,Z2041⟩,⟨(R u116 Z3106 116),Z7447,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z550 12),Z4933,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1373,(R (R Z5511 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u12 Z2260 12),Z6893,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3454,Z7605,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,(R (R Z5632 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u57 Z2515 57),Z7068,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3663,Z7814,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z782 u32 32),(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1692 65),(R Z5671 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2589 116),(R Z7102 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z973,(R (R Z5222 u32 32) u96 96),Z973,Z973⟩,⟨Z1899,Z5868,Z1899,Z1899⟩,⟨(R u120 Z2860 120),Z7274,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4466 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,(R Z6813 u104 104),Z2151,Z2151⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7502,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z599,(R (R Z4986 u32 32) u96 96),Z599,Z599⟩,⟨(R u12 Z1397 12),Z5575,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2339,Z6928,Z2339,Z2339⟩,⟨Z3519,Z7705,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R (R Z5133 u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z5716,Z1744,Z1744⟩,⟨(R u116 Z2646 116),(R Z7147 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z293,(R Z4219 u107 107),Z293,Z293⟩,⟨Z1049,Z5266,Z1049,Z1049⟩,⟨Z1937,Z6739,Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7333,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z446,(R Z4616 u107 107),Z446,Z446⟩,⟨(R u57 Z1242 57),(R (R Z5433 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6844,Z2198,Z2198⟩,⟨Z3359,Z7535,Z3359,Z3359⟩⟩,⟨⟨Z647,(R Z5027 u107 107),Z647,Z647⟩,⟨Z1458,(R (R Z5600 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2429,Z6972,Z2429,Z2429⟩,⟨Z3564,Z7748,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z881,(R (R Z5163 u84 84) u107 107),Z881,Z881⟩,⟨Z1773,Z5772,Z1773,Z1773⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7192,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4372 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z6759 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z7405,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4912 u84 84) u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1347,(R Z5479 u107 107),Z1347,Z1347⟩,⟨Z2248,(R Z6875 u104 104),Z2248,Z2248⟩,⟨Z3430,Z7581,Z3430,Z3430⟩⟩,⟨⟨Z683,Z5053,Z683,Z683⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u64 Z2462 64),Z7040,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3632,Z7772,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3863,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z932,(R Z5188 u84 84),Z932,Z932⟩,⟨Z1825,(R Z5810 u107 107),Z1825,Z1825⟩,⟨Z2825,Z7223,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4441 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1129,Z1129⟩,⟨(R Z2055 u56 56),Z6790,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u64 Z3219 64),(R Z7463 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z554 12),(R Z4947 u90 90),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1377,(R (R Z5515 u32 32) u96 96),Z1377,Z1377⟩,⟨(R (R Z2289 u100 100) u107 107),Z6897,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3469,Z7614,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5081 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1595,(R (R Z5637 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u121 Z2535 121),Z7075,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3674,Z7827,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R Z5092 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1602 u96 96),(R (R Z5643 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2547 121),Z7085,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3880,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z942,(R Z5198 u90 90),Z942,Z942⟩,⟨Z1836,Z5828,Z1836,Z1836⟩,⟨Z2843,Z7249,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4448 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R (R Z5361 u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),Z6797,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3254,(R Z7479 u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u12 Z559 12),Z4964,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1385,(R Z5521 u100 100),Z1385,Z1385⟩,⟨(R (R Z2294 u76 76) u100 100),Z6905,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3495,Z7645,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R (R Z5120 u32 32) u84 84) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u65 Z1701 65),(R Z5685 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z7121,Z2629,Z2629⟩⟩,⟨⟨Z267,(R (R Z4143 u84 84) u100 100),Z267,Z267⟩,⟨Z982,(R (R Z5237 u32 32) u96 96),Z982,Z982⟩,⟨Z1911,Z6719,Z1911,Z1911⟩,⟨Z2868,Z7293,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4480 u100 100) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5397 u90 90),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),Z6829,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,Z7516,Z3322,Z3322⟩⟩,⟨⟨Z621,(R Z5000 u100 100),Z621,Z621⟩,⟨(R u12 Z1408 12),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R Z2347 u125 125),Z6939,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3527,Z7733,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R Z5142 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5739,Z1758,Z1758⟩,⟨Z2652,Z7155,Z2652,Z2652⟩⟩,⟨⟨Z298,(R (R (R Z4264 u32 32) u90 90) u96 96),Z298,Z298⟩,⟨Z1064,(R Z5283 u107 107),Z1064,Z1064⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z6744,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z7342,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,Z4666,Z459,Z459⟩,⟨(R u121 Z1279 121),(R (R Z5438 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2209,Z6852,Z2209,Z2209⟩,⟨Z3378,Z7543,Z3378,Z3378⟩⟩,⟨⟨Z653,Z5037,Z653,Z653⟩,⟨(R u94 Z1474 94),(R (R Z5606 u32 32) u96 96),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2441,Z6992,Z2441,Z2441⟩,⟨Z3572,(R Z7754 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R Z5170 u84 84),Z909,Z909⟩,⟨Z1790,Z5784,Z1790,Z1790⟩,⟨(R (R Z2741 u54 54) u61 61),Z7202,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4416,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R (R Z5328 u90 90) u100 100),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z6774 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),Z7419,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4919 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1363,Z5495,Z1363,Z1363⟩,⟨Z2253,Z6886,Z2253,Z2253⟩,⟨Z3443,Z7591,Z3443,Z3443⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z5064 u84 84) u107 107),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1566,(R (R (R Z5624 u32 32) u96 96) u107 107),Z1566,Z1566⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7049,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3645,(R Z7798 u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),(R Z5100 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R (R Z5649 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2556,(R Z7090 u104 104),Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3939 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z964 u84 84),(R Z5204 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1874,Z5839,Z1874,Z1874⟩,⟨Z2851,Z7254,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4454 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5369 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z6801 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7490,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z563 12),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1389,Z5532,Z1389,Z1389⟩,⟨(R (R Z2318 u46 46) u61 61),Z6918,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,Z7690,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R (R (R Z5125 u32 32) u84 84) u96 96),Z811,Z811⟩,⟨Z1723,(R Z5692 u100 100),Z1723,Z1723⟩,⟨(R Z2635 u52 52),Z7130,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z271,(R Z4170 u84 84),Z271,Z271⟩,⟨(R Z996 u52 52),(R (R Z5241 u32 32) u96 96),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1921,Z6731,Z1921,Z1921⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7300,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4508 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5408 u90 90),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2177,(R Z6834 u104 104),Z2177,Z2177⟩,⟨Z3333,Z7524,Z3333,Z3333⟩⟩,⟨⟨Z631,Z5013,Z631,Z631⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2408,Z6950,Z2408,Z2408⟩,⟨Z3545,Z7740,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,(R Z5150 u84 84),Z864,Z864⟩,⟨(R Z1762 u100 100),(R Z5754 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2658,(R Z7164 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),(R Z4286 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1073,Z5297,Z1073,Z1073⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6750,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z7358,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4704,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5444 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2214,Z6860,Z2214,Z2214⟩,⟨Z3385,Z7549,Z3385,Z3385⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5042,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1479 94),(R (R Z5610 u32 32) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2450 u107 107),(R Z6996 u104 104),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3595,(R Z7760 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5177 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5796 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2761,Z7206,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4431 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z6782,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,Z7444,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z547 12),(R Z4925 u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1369,Z5508,Z1369,Z1369⟩,⟨(R u12 Z2257 12),Z6890,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3449,Z7596,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),(R Z5071 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1577 u32 32),(R (R Z5628 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2507,Z7061,Z2507,Z2507⟩,⟨Z3656,(R Z7808 u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R Z5107 u84 84),Z758,Z758⟩,⟨(R u1 Z1674 1),(R Z5666 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7097,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4084,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z5216,Z969,Z969⟩,⟨Z1895,Z5848,Z1895,Z1895⟩,⟨(R u120 Z2855 120),Z7265,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4462 u32 32) u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1163 71),(R Z5378 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),Z6809,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3263 u125 125),Z7495,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4983 u32 32) u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1393,(R Z5557 u107 107),Z1393,Z1393⟩,⟨Z2332,Z6925,Z2332,Z2332⟩,⟨Z3509,Z7694,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),(R (R Z5130 u84 84) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1734,(R Z5704 u100 100),Z1734,Z1734⟩,⟨(R u116 Z2643 116),(R Z7140 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z289,Z4199,Z289,Z289⟩,⟨Z1041,(R (R Z5246 u32 32) u96 96),Z1041,Z1041⟩,⟨Z1925,Z6735,Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z7320,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,(R Z4595 u107 107),Z436,Z436⟩,⟨(R (R Z1229 u84 84) u96 96),Z5429,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6841,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3352,Z7528,Z3352,Z3352⟩⟩,⟨⟨Z641,(R Z5021 u107 107),Z641,Z641⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5597 u32 32) u96 96) u100 100),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2418,Z6961,Z2418,Z2418⟩,⟨Z3550,Z7744,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z877,(R (R Z5158 u84 84) u107 107),Z877,Z877⟩,⟨Z1767,Z5766,Z1767,Z1767⟩,⟨(R u116 Z2694 116),Z7178,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4350,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,Z5306,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6755,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),Z7400,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4908 u32 32) u84 84) u96 96),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5468,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2245,Z6868,Z2245,Z2245⟩,⟨Z3422,Z7568,Z3422,Z3422⟩⟩,⟨⟨Z679,Z5047,Z679,Z679⟩,⟨Z1487,(R (R Z5615 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2454,(R Z7027 u104 104),Z2454,Z2454⟩,⟨Z3611,Z7767,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3860,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z921,(R Z5182 u84 84),Z921,Z921⟩,⟨Z1820,(R Z5803 u107 107),Z1820,Z1820⟩,⟨(R (R Z2769 u118 118) u125 125),Z7217,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4436 u32 32) u96 96) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1116 94),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2052,Z6786,Z2052,Z2052⟩,⟨(R u116 Z3117 116),(R Z7448 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1374,(R (R (R Z5512 u32 32) u96 96) u107 107),Z1374,Z1374⟩,⟨(R u12 Z2261 12),Z6894,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3455,(R Z7607 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5078 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,(R (R Z5633 u32 32) u96 96),Z1591,Z1591⟩,⟨(R u57 Z2518 57),Z7069,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,(R Z7823 u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z788,(R (R (R Z5116 u32 32) u84 84) u96 96),Z788,Z788⟩,⟨(R u65 Z1694 65),(R (R Z5673 u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2590 116),Z7103,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z247,(R Z4136 u84 84),Z247,Z247⟩,⟨Z975,Z5229,Z975,Z975⟩,⟨Z1900,Z6713,Z1900,Z1900⟩,⟨Z2862,Z7275,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4467 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6814,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3317,Z7505,Z3317,Z3317⟩⟩,⟨⟨Z609,(R (R Z4987 u32 32) u96 96),Z609,Z609⟩,⟨Z1398,Z5576,Z1398,Z1398⟩,⟨(R (R Z2342 u110 110) u125 125),Z6932,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3521,(R Z7707 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R (R Z5136 u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R Z5717 u107 107),Z1746,Z1746⟩,⟨(R u116 Z2647 116),Z7149,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z294,Z4223,Z294,Z294⟩,⟨Z1050,Z5270,Z1050,Z1050⟩,⟨(R (R Z1945 u46 46) u54 54),Z6740,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7336,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4618 u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1248 57),(R (R (R Z5434 u32 32) u96 96) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z6845,Z2200,Z2200⟩,⟨Z3372,Z7539,Z3372,Z3372⟩⟩,⟨⟨Z649,(R Z5028 u107 107),Z649,Z649⟩,⟨Z1461,(R (R Z5601 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2430,Z6976,Z2430,Z2430⟩,⟨Z3566,(R Z7749 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,(R Z5165 u84 84),Z882,Z882⟩,⟨Z1779,Z5775,Z1779,Z1779⟩,⟨Z2719,Z7193,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),(R Z4375 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5320 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z7407,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4913 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1349,(R Z5480 u107 107),Z1349,Z1349⟩,⟨(R u12 Z2249 12),Z6878,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3433,Z7584,Z3433,Z3433⟩⟩,⟨⟨(R u94 Z684 94),Z5056,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2463,Z7043,Z2463,Z2463⟩,⟨Z3635,(R Z7777 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3864,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z935,(R Z5192 u84 84),Z935,Z935⟩,⟨Z1827,(R Z5812 u107 107),Z1827,Z1827⟩,⟨Z2836,Z7227,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4443 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,⟨(R u64 Z3220 64),Z7465,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4950 u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1378,(R (R Z5516 u32 32) u96 96),Z1378,Z1378⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6898,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3472,(R Z7623 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5083 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1597,(R (R Z5638 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u121 Z2538 121),(R Z7077 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3677,Z7829,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),(R Z5095 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1603 u96 96),(R (R Z5645 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2548 121),Z7086,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3881,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z943,(R (R Z5199 u90 90) u107 107),Z943,Z943⟩,⟨(R Z1839 u52 52),Z5830,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2848 u56 56),Z7250,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4450 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R (R Z5362 u90 90) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),Z6798,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3255,(R Z7480 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z4966 u32 32) u96 96),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1386,(R Z5524 u100 100),Z1386,Z1386⟩,⟨Z2295,Z6906,Z2295,Z2295⟩,⟨Z3498,(R Z7647 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z808 u96 96),(R (R (R Z5121 u32 32) u84 84) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1703 65),(R Z5686 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7123 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z268,(R (R Z4154 u84 84) u107 107),Z268,Z268⟩,⟨Z984,(R (R (R Z5238 u32 32) u96 96) u107 107),Z984,Z984⟩,⟨Z1914,Z6720,Z1914,Z1914⟩,⟨Z2869,Z7294,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z421 65),(R Z4486 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1183,(R Z5404 u90 90),Z1183,Z1183⟩,⟨Z2164,Z6831,Z2164,Z2164⟩,⟨Z3326,Z7518,Z3326,Z3326⟩⟩,⟨⟨Z623,(R Z5001 u100 100),Z623,Z623⟩,⟨Z1409,(R (R (R (R Z5589 u32 32) u96 96) u100 100) u107 107),Z1409,Z1409⟩,⟨Z2401,(R Z6941 u104 104),Z2401,Z2401⟩,⟨Z3528,Z7734,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z5146 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u100 100),Z5742,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2655,Z7157,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),(R Z4276 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,(R Z5284 u107 107),Z1067,Z1067⟩,⟨(R (R Z1973 u104 104) u118 118),Z6745,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2963 121),Z7355,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,Z4668,Z473,Z473⟩,⟨(R u121 Z1280 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6856,Z2210,Z2210⟩,⟨Z3380,Z7546,Z3380,Z3380⟩⟩,⟨⟨Z654,Z5038,Z654,Z654⟩,⟨(R u94 Z1475 94),(R (R Z5607 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2443,Z6993,Z2443,Z2443⟩,⟨Z3574,Z7755,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5172 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1791,Z5785,Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),Z7203,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1104 94),(R Z5334 u90 90),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2018 71),Z6775,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3057 121),Z7424,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4920 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1364,Z5497,Z1364,Z1364⟩,⟨Z2254,Z6887,Z2254,Z2254⟩,⟨Z3445,(R Z7592 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u94 Z695 94),(R Z5065 u84 84),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1568,(R (R Z5625 u32 32) u96 96),Z1568,Z1568⟩,⟨(R (R Z2503 u110 110) u128 128),Z7054,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3649,Z7799,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),(R Z5101 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R (R Z5652 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z7091,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4060 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),(R Z5206 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,Z5843,Z1879,Z1879⟩,⟨(R u120 Z2852 120),Z7256,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4455 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R Z5371 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6802,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7491,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4980 u32 32) u96 96),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1390,(R Z5551 u107 107),Z1390,Z1390⟩,⟨(R (R Z2319 u46 46) u61 61),Z6919,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,Z7691,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R Z5697 u100 100),Z1724,Z1724⟩,⟨(R Z2637 u52 52),(R Z7132 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z286,(R Z4172 u84 84),Z286,Z286⟩,⟨Z1023,(R (R Z5242 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1922,Z6732,Z1922,Z1922⟩,⟨(R u57 Z2939 57),(R Z7302 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4548,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5417 u90 90),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6835,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3337,Z7525,Z3337,Z3337⟩⟩,⟨⟨Z632,Z5015,Z632,Z632⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5593 u32 32) u96 96) u100 100),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2411,Z6952,Z2411,Z2411⟩,⟨Z3546,Z7741,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z866,(R Z5151 u84 84),Z866,Z866⟩,⟨Z1763,(R Z5755 u107 107),Z1763,Z1763⟩,⟨Z2659,(R Z7166 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),(R Z4308 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1074,Z5299,Z1074,Z1074⟩,⟨Z1977,Z6751,Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z7359,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4716,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5452 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2242,(R Z6864 u104 104),Z2242,Z2242⟩,⟨Z3386,(R Z7557 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5043,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1481 94),(R (R Z5611 u32 32) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2451,Z6997,Z2451,Z2451⟩,⟨Z3596,(R Z7762 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z915 u90 90),(R Z5178 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5798 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2764,Z7208,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4432 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1110 94),(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2023 71),Z6783,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7445,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z548 12),Z4927,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1370,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1370,Z1370⟩,⟨(R u12 Z2258 12),Z6891,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3451,Z7598,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),(R Z5072 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1578 u32 32),(R (R Z5630 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2509 57),(R Z7063 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,(R Z7809 u104 104),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z762,(R Z5111 u84 84),Z762,Z762⟩,⟨(R u1 Z1675 1),(R Z5668 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7098,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4091,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,Z5218,Z971,Z971⟩,⟨Z1897,Z5855,Z1897,Z1897⟩,⟨(R u120 Z2856 120),(R Z7267 u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z387,(R (R Z4463 u32 32) u96 96),Z387,Z387⟩,⟨(R u71 Z1165 71),(R Z5380 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2131 u107 107),Z6810,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7496 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z571 12),(R (R Z4984 u32 32) u96 96),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1394,Z5572,Z1394,Z1394⟩,⟨Z2334,Z6926,Z2334,Z2334⟩,⟨Z3512,Z7696,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z827 1),(R (R Z5131 u84 84) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1735,(R Z5707 u100 100),Z1735,Z1735⟩,⟨(R u116 Z2644 116),Z7141,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z291,(R (R Z4203 u32 32) u96 96),Z291,Z291⟩,⟨Z1044,(R Z5256 u100 100),Z1044,Z1044⟩,⟨Z1928,Z6737,Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z7322,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,(R Z4598 u107 107),Z440,Z440⟩,⟨Z1235,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1235,Z1235⟩,⟨Z2194,Z6842,Z2194,Z2194⟩,⟨Z3353,Z7530,Z3353,Z3353⟩⟩,⟨⟨Z644,(R Z5023 u107 107),Z644,Z644⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5598 u32 32) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2425,Z6964,Z2425,Z2425⟩,⟨Z3551,Z7745,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z878,(R (R Z5159 u84 84) u107 107),Z878,Z878⟩,⟨Z1770,Z5768,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7188,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4364,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,Z5308,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6756,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),Z7401,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4910 u84 84),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1341,Z5471,Z1341,Z1341⟩,⟨(R u12 Z2246 12),Z6870,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3425,Z7578,Z3425,Z3425⟩⟩,⟨⟨Z680,Z5050,Z680,Z680⟩,⟨Z1490,(R (R Z5616 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2459,Z7033,Z2459,Z2459⟩,⟨Z3613,Z7769,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3861,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z924,(R Z5183 u84 84),Z924,Z924⟩,⟨Z1822,(R Z5805 u107 107),Z1822,Z1822⟩,⟨(R (R Z2770 u118 118) u125 125),Z7220,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4439 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1119 94),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2053 u56 56),(R Z6788 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7449,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4940 u90 90) u100 100),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1375,(R (R Z5513 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u12 Z2262 12),Z6895,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3456,Z7608,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1592,(R (R Z5634 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u57 Z2521 57),Z7072,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3670,(R Z7824 u104 104),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,(R (R (R Z5117 u32 32) u84 84) u96 96),Z799,Z799⟩,⟨(R u65 Z1695 65),(R (R Z5676 u100 100) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),Z7108,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z261,(R (R (R Z4137 u32 32) u84 84) u96 96),Z261,Z261⟩,⟨Z976,Z5233,Z976,Z976⟩,⟨Z1902,Z6715,Z1902,Z1902⟩,⟨Z2863,(R Z7283 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4468 u32 32) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1172 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6818,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3318,Z7508,Z3318,Z3318⟩⟩,⟨⟨Z612,(R (R Z4989 u32 32) u96 96),Z612,Z612⟩,⟨(R u12 Z1402 12),Z5582,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6933,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3522,(R Z7713 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R (R Z5137 u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,(R Z5723 u107 107),Z1755,Z1755⟩,⟨(R u116 Z2648 116),Z7152,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z295,Z4248,Z295,Z295⟩,⟨Z1053,Z5275,Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),Z6741,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z7337,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4644,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1274 121),(R (R Z5435 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,Z6847,Z2204,Z2204⟩,⟨Z3373,Z7540,Z3373,Z3373⟩⟩,⟨⟨Z650,Z5034,Z650,Z650⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5602 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2431,Z6978,Z2431,Z2431⟩,⟨Z3568,Z7750,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z885,(R Z5166 u84 84),Z885,Z885⟩,⟨Z1782,Z5777,Z1782,Z1782⟩,⟨Z2735,Z7195,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4387 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5321 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6764,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),Z7408,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4914 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1355,Z5486,Z1355,Z1355⟩,⟨Z2250,Z6880,Z2250,Z2250⟩,⟨Z3434,Z7588,Z3434,Z3434⟩⟩,⟨⟨(R u94 Z686 94),(R Z5058 u84 84),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2472,Z7044,Z2472,Z2472⟩,⟨Z3641,Z7778,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,Z3866,Z164,Z164⟩,⟨Z938,(R Z5193 u90 90),Z938,Z938⟩,⟨Z1829,(R Z5816 u107 107),Z1829,Z1829⟩,⟨Z2837,Z7238,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4444 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R Z5352 u90 90) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6794,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3221 64),(R Z7469 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z556 12),(R Z4951 u90 90),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1379,(R (R Z5517 u32 32) u96 96),Z1379,Z1379⟩,⟨(R (R Z2291 u76 76) u107 107),Z6900,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3475,Z7633,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5086 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1598,(R (R Z5639 u32 32) u96 96),Z1598,Z1598⟩,⟨(R u121 Z2541 121),Z7078,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3679,(R Z7843 u104 104),Z3679,Z3679⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37732 ok37732)
