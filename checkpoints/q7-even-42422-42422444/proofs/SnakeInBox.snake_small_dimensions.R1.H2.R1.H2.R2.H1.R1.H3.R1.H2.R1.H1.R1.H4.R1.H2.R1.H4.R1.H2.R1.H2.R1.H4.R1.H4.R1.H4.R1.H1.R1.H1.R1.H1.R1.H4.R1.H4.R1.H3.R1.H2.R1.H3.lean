import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s19021 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 963864886311043116) (lf 286727) (lf 286727)) (node (lf 1564849) (lf 101165807468576) (lf 1564849) (lf 1564849)) (lf 131407344681134) (lf 7379400274593406222360)) (node (node (lf 18143619751945) (lf 119854284357684) (lf 18143619751945) (lf 18143619751945)) (node (lf 1695823) (lf 127557845958726) (lf 1695823) (lf 1695823)) (lf 3195157) (lf 85765396955164)) (node (node (lf 2886000675) (lf 8412697192288196706376) (lf 2886000675) (lf 2886000675)) (lf 122610110881991) (lf 3490135) (lf 8412670146501176623132)) (node (node (lf 16040583343) (lf 15569551368) (lf 16040583343) (lf 16040583343)) (lf 15772459235) (lf 1053928081825431563) (lf 1053958868151468072))) (node (node (node (lf 9887652997286160605194) (lf 918834384642424884) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1745101) (lf 118759067353124) (lf 1745101) (lf 1745101)) (lf 1859795) (lf 774702702281457688)) (node (node (lf 119859250970779) (lf 837769593765707830) (lf 119859250970779) (lf 119859250970779)) (lf 16040714443) (lf 3227943) (lf 8412490002516081475612)) (node (node (lf 22542605918217) (lf 954875278705459276) (lf 22542605918217) (lf 22542605918217)) (lf 119311374647448) (lf 3457381) (lf 1035913684256079900)) (node (node (lf 3557072917) (lf 101165807435788) (lf 3557072917) (lf 3557072917)) (lf 131407277777063) (lf 94566053412875) (lf 954857684640104492))) (node (node (node (lf 3288473613) (lf 102262634922036) (lf 3288473613) (lf 3288473613)) (node (lf 180325276262470) (lf 909828290939273254) (lf 180325276262470) (lf 180325276262470)) (lf 16577650871) (lf 83570400329752)) (node (node (lf 4228128799) (lf 963870383869182006) (lf 4228128799) (lf 4228128799)) (lf 114912791199944) (lf 3522871) (lf 85769960456220)) (node (node (lf 1417261) (lf 1053958868554301524) (lf 1417261) (lf 1417261)) (lf 122060489244826) (lf 3457393) (lf 94566053412904)) (node (node (lf 9076653868811560468630) (lf 891795194289242132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61030076801099) (lf 900819985864507399) (lf 7822257251347178405932))) (node (node (node (lf 46731190542357) (lf 112157702848564) (lf 46731190542357) (lf 46731190542357)) (node (lf 120410416455883) (lf 127555698294832) (lf 120410416455883) (lf 120410416455883)) (lf 3211529) (lf 900803496411463704)) (node (node (lf 14966841503) (lf 1026922977138868282) (lf 14966841503) (lf 14966841503)) (lf 119861130461395) (lf 3162443) (lf 8633913981795782049820)) (node (node (lf 3288719399) (lf 1053962167089184858) (lf 3288719399) (lf 3288719399)) (lf 122610177982670) (lf 3416479) (lf 1026922976333217832)) (node (node (lf 483381) (lf 118760812396564) (lf 483381) (lf 483381)) (lf 62129856929895) (lf 1035944469373550603) (lf 900814491527741484)))) (node (node (node (node (lf 188423) (lf 981879284820557868) (lf 188423) (lf 188423)) (node (lf 1515681) (lf 118759605141536) (lf 1515681) (lf 1515681)) (lf 202317723713584) (lf 702645112269930520)) (node (node (lf 118759605084310) (lf 125351842578484) (lf 118759605084310) (lf 118759605084310)) (node (lf 7449747535) (lf 1071975472529522768) (lf 7449747535) (lf 7449747535)) (lf 3211543) (lf 981870486713860124)) (node (node (lf 55528894308389) (lf 8486529204579442917448) (lf 55528894308389) (lf 55528894308389)) (lf 119311441649815) (lf 3473755) (lf 954848890963263516)) (node (node (lf 62125695672361) (lf 101166881308680) (lf 62125695672361) (lf 62125695672361)) (lf 23891583074) (lf 102258474024967) (lf 119854284357672))) (node (node (node (lf 385041) (lf 1053942375476805684) (lf 385041) (lf 385041)) (node (lf 1630279) (lf 15570763812) (lf 1630279) (lf 1630279)) (lf 2023543) (lf 8412490000317058220056)) (node (node (lf 2214830107) (lf 8633977046484216512566) (lf 2214830107) (lf 2214830107)) (lf 1712209) (lf 3162411) (lf 774704905868115996)) (node (node (lf 1333088032240467976) (lf 8412697194487219961932) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1794139) (lf 3457383) (lf 94561490010152)) (node (node (lf 11437512784544503578646) (lf 127554489204748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407143297191) (lf 116553870114827) (lf 1035922479140732972))) (node (node (node (lf 5435957257) (lf 981894675969933364) (lf 5435957257) (lf 5435957257)) (node (lf 14564270279) (lf 127555698212902) (lf 14564270279) (lf 14564270279)) (lf 3080313) (lf 7822257240352062128152)) (node (node (lf 6375596059) (lf 1035927977907241014) (lf 6375596059) (lf 6375596059)) (lf 114912656949392) (lf 3277119) (lf 8412535038512355262492)) (node (node (lf 3020251173) (lf 8634058128869695373398) (lf 3020251173) (lf 3020251173)) (lf 6376087639) (lf 3391859) (lf 112155286732840)) (node (node (lf 4228341803) (lf 118757993480212) (lf 4228341803) (lf 4228341803)) (lf 1630363545429098538) (lf 1026920777309929483) (lf 8486340038001930223660))) (node (node (node (lf 10182981046451145187346) (lf 1035944469373550644) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 119860593524939) (lf 127557845778480) (lf 119860593524939) (lf 119860593524939)) (lf 3326217) (lf 8412670144302153367576)) (node (node (lf 2214830105) (lf 8412634141893413404744) (lf 2214830105) (lf 2214830105)) (lf 186922681647124) (lf 3440973) (lf 8412616103305648078876)) (node (node (lf 7449468971) (lf 1053967664647323748) (lf 7449468971) (lf 7449468971)) (lf 122609909481630) (lf 3441023) (lf 954873077803057192)) (node (node (lf 434205) (lf 15571025940) (lf 434205) (lf 434205)) (lf 7584211047) (lf 1053967664244621323) (lf 8412634126500250615852)))) (node (node (node (node (lf 9740061028098951421958) (lf 1026915281094344748) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 5570617411) (lf 1044957170078826528) (lf 5570617411) (lf 5570617411)) (lf 974931) (lf 918817891967893528)) (node (node (lf 85232590831888008332066826) (lf 126451891093556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7449731143) (lf 3162395) (lf 85769960357916)) (node (node (lf 56628540153895) (lf 8634112164368642523208) (lf 56628540153895) (lf 56628540153895)) (lf 9076798002144061571270) (lf 3408225) (lf 8634058096983858167836)) (node (node (lf 11879702701) (lf 114361557975048) (lf 11879702701) (lf 11879702701)) (lf 15638241507) (lf 128649974317067) (lf 126451891093544))) (node (node (node (lf 1695889) (lf 918836583665713204) (lf 1695889) (lf 1695889)) (node (lf 98531217821735768159698950) (lf 1071978764487606308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147447) (lf 900803493190074392)) (node (node (lf 2214830093) (lf 7896125297933001785398) (lf 2214830093) (lf 2214830093)) (lf 7583965261) (lf 3309867) (lf 918820090991247388)) (node (node (lf 102816082665643) (lf 1026932873280389196) (lf 102816082665643) (lf 102816082665643)) (lf 1558297154224275482) (lf 3457387) (lf 918828887084204072)) (node (node (lf 101717107859607) (lf 127555160375308) (lf 101717107859607) (lf 101717107859607)) (lf 9076870067985174806694) (lf 128649974415367) (lf 6863008545114027376684))) (node (node (node (lf 11879587985) (lf 109958679560244) (lf 11879587985) (lf 11879587985)) (node (lf 15638143177) (lf 1044949473899970598) (lf 15638143177) (lf 15638143177)) (lf 210014640521278) (lf 8486340027006813945880)) (node (node (lf 10805829787) (lf 7896107285733515526202) (lf 10805829787) (lf 10805829787)) (lf 5704933395) (lf 3211591) (lf 819740902141902876)) (node (node (lf 26941055082509) (lf 1035945570093285462) (lf 26941055082509) (lf 26941055082509)) (lf 778271) (lf 3408249) (lf 125351036878888)) (node (node (lf 105015911276715) (lf 101166210138132) (lf 105015911276715) (lf 105015911276715)) (lf 131407411962027) (lf 1026922976333217803) (lf 7527172396562072010796))) (node (node (node (lf 118209782161559) (lf 981902372551442484) (lf 118209782161559) (lf 118209782161559)) (node (lf 44535388921869) (lf 127556637884486) (lf 44535388921869) (lf 44535388921869)) (lf 3260685) (lf 981868289704280088)) (node (node (lf 10805829789) (lf 8634031099575349706824) (lf 10805829789) (lf 10805829789)) (lf 1761367) (lf 3375445) (lf 900805695434719260)) (node (node (lf 11879702695) (lf 12348194824) (lf 11879702695) (lf 11879702695)) (lf 193520355377184) (lf 837753097467133959) (lf 109958679560232)) (node (node (lf 4228309039) (lf 828753600967917590) (lf 4228309039) (lf 4228309039)) (lf 61030076833839) (lf 126451354222603) (lf 8043735273822407524396)))) (node (node (node (node (lf 221195) (lf 1053936878858616876) (lf 221195) (lf 221195)) (node (lf 15369674953) (lf 127554489204772) (lf 15369674953) (lf 15369674953)) (lf 1666396739890462770) (lf 1026904284635398168)) (node (node (lf 120409073901723) (lf 7379535399074901999670) (lf 120409073901723) (lf 120409073901723)) (lf 14966989007) (lf 3178785) (lf 7379472334386467536924)) (node (node (lf 15436464295) (lf 1053952272021405768) (lf 15436464295) (lf 15436464295)) (lf 119311441764505) (lf 3514795) (lf 8634103132980131954716)) (node (node (lf 3691421747) (lf 127557308121096) (lf 3691421747) (lf 3691421747)) (lf 13208400242012121219142) (lf 1026915279751708679) (lf 819749693805723692))) (node (node (node (lf 113261375897744) (lf 1026922976333217844) (lf 113261375897744) (lf 113261375897744)) (node (lf 126458200129735) (lf 972874287675736102) (lf 126458200129735) (lf 126458200129735)) (lf 7986798647) (lf 981868287690702872)) (node (node (lf 1286298) (lf 918834387595395126) (lf 1286298) (lf 1286298)) (lf 7583965201) (lf 3375413) (lf 1026906483658752028)) (node (node (lf 102266259734699) (lf 981901274516242516) (lf 102266259734699) (lf 102266259734699)) (lf 122610245066907) (lf 3342703) (lf 1026915279751708712)) (node (node (lf 9076653869361651925158) (lf 118761215098892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 128108541542600) (lf 8053489671) (lf 819749697698054188))) (node (node (node (lf 1543675923) (lf 981896874993221684) (lf 1543675923) (lf 1543675923)) (node (lf 58829979623499) (lf 1044931881982099498) (lf 58829979623499) (lf 58829979623499)) (lf 3514795) (lf 7527172385566955733016)) (node (node (lf 10671579287) (lf 8412634134196832010298) (lf 10671579287) (lf 10671579287)) (lf 6107586579) (lf 3408201) (lf 7896044218846057807900)) (node (node (lf 1417386) (lf 8634103167064992415834) (lf 1417386) (lf 1417386)) (lf 6376054863) (lf 3506553) (lf 1026920777309929512)) (node (node (lf 104466155454634) (lf 14497021972) (lf 104466155454634) (lf 104466155454634)) (lf 130857656139946) (lf 1035937872303685643) (lf 8412616112101741101100))) (node (node (node (lf 1253401) (lf 117655797940276) (lf 1253401) (lf 1253401)) (node (lf 182524098199564) (lf 127558248497246) (lf 182524098199564) (lf 182524098199564)) (lf 3244303) (lf 1035911485232824344)) (node (node (lf 10805780625) (lf 8486466154184659615816) (lf 10805780625) (lf 10805780625)) (lf 12618104422856248672278) (lf 3490133) (lf 8633995046589074866204)) (node (node (lf 12819226795) (lf 101165807435784) (lf 12819226795) (lf 12819226795)) (lf 7181475939) (lf 837755296490422283) (lf 1026932871938015272)) (node (node (lf 12819325103) (lf 1044949472826228758) (lf 12819325103) (lf 12819325103)) (lf 131407411994831) (lf 128650914381835) (lf 954857686519414828))))) (node (node (node (node (node (lf 286739) (lf 8412697176895033917484) (lf 286739) (lf 286739)) (node (lf 1564833) (lf 828753601639006240) (lf 1564833) (lf 1564833)) (lf 131407076245678) (lf 7526974227183351070744)) (node (node (lf 119307817394327) (lf 119854821228596) (lf 119307817394327) (lf 119307817394327)) (node (lf 5436465227) (lf 8191291228506517274698) (lf 5436465227) (lf 5436465227)) (lf 3227925) (lf 837755296490520604)) (node (node (lf 3422904355) (lf 8634058121173113978952) (lf 3422904355) (lf 3422904355)) (lf 135804653084887) (lf 3359067) (lf 8486457122796149047324)) (node (node (lf 1450033) (lf 101166210138120) (lf 1450033) (lf 1450033)) (lf 15772475619) (lf 85769960259595) (lf 116555749425192))) (node (node (node (lf 9887797112474236461066) (lf 954863182198259764) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1876173) (lf 127555160375332) (lf 1876173) (lf 1876173)) (lf 1859763) (lf 6862963498122637312024)) (node (node (lf 1286173) (lf 7896107283534492270646) (lf 1286173) (lf 1286173)) (lf 14966972615) (lf 3309863) (lf 8486276978811053899804)) (node (node (lf 26940786663433) (lf 8412679180088710447180) (lf 26940786663433) (lf 26940786663433)) (lf 977398781112287384) (lf 3506533) (lf 1053928082228723740)) (node (node (lf 1387137825643986964) (lf 14495809548) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 135805324288199) (lf 100059182432267) (lf 963864884029063212))) (node (node (node (lf 5435957261) (lf 918844280247222324) (lf 5435957261) (lf 5435957261)) (node (lf 1477224663142154248) (lf 936849888703545382) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 25233924214) (lf 83570937200664)) (node (node (lf 6375612447) (lf 8634058111277509328950) (lf 6375612447) (lf 6375612447)) (lf 941365585509941392) (lf 3391803) (lf 6863008536317934354460)) (node (node (lf 26941055131685) (lf 1053958869091172436) (lf 26941055131685) (lf 26941055131685)) (lf 122060489179290) (lf 3482023) (lf 100059182432296)) (node (node (lf 12416639129) (lf 127553415331860) (lf 12416639129) (lf 12416639129)) (lf 61030076604459) (lf 900819985864507403) (lf 7896044227642150830124))) (node (node (node (lf 46732801155093) (lf 112158239719476) (lf 46732801155093) (lf 46732801155093)) (node (lf 129206509478091) (lf 1044939578966261808) (lf 129206509478091) (lf 129206509478091)) (lf 3227913) (lf 8412634115505134338072)) (node (node (lf 1318945) (lf 1035930176930496570) (lf 1318945) (lf 1318945)) (lf 1744981) (lf 3195211) (lf 837755300114546716)) (node (node (lf 4228259887) (lf 1053962167626055770) (lf 4228259887) (lf 4228259887)) (lf 1004422578034032798) (lf 3359103) (lf 102262098051112)) (node (node (lf 483373) (lf 118761215098900) (lf 483373) (lf 483373)) (lf 7584211051) (lf 1035947767908483083) (lf 7822338316140471222316)))) (node (node (node (node (lf 319495) (lf 8486529189186280128556) (lf 319495) (lf 319495)) (node (lf 1450145) (lf 972891879459389472) (lf 1450145) (lf 1450145)) (lf 1657386792661942320) (lf 702645112806801432)) (node (node (lf 118759605141657) (lf 125352379449396) (lf 118759605141657) (lf 118759605141657)) (node (lf 5302214727) (lf 8781650092559614853200) (lf 5302214727) (lf 5302214727)) (lf 3227927) (lf 1026906483658653724)) (node (node (lf 55528894341157) (lf 8634103157169387765832) (lf 55528894341157) (lf 55528894341157)) (lf 122609976631495) (lf 3490139) (lf 963856090218020892)) (node (node (lf 62125695639569) (lf 118759067353096) (lf 62125695639569) (lf 62125695639569)) (lf 195719848542244) (lf 112155286634503) (lf 119854821228584))) (node (node (node (lf 81605370723245044590002182) (lf 100063074762804) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 98530627489893313900199942) (lf 127557308121124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 991351) (lf 774702706844860440)) (node (node (lf 15944730714125) (lf 900819988549009462) (lf 15944730714125) (lf 15944730714125)) (lf 7583965263) (lf 3195179) (lf 819740897712701468)) (node (node (lf 1400875) (lf 981896876469731404) (lf 1400875) (lf 1400875)) (lf 52232909905995) (lf 3359083) (lf 819749693805658152)) (node (node (lf 11437512780695877238806) (lf 118758664650764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 9076870068535266394310) (lf 119852807651339) (lf 1053936877918650412))) (node (node (node (lf 3288604689) (lf 1026930672914726964) (lf 3288604689) (lf 3288604689)) (node (lf 15638012103) (lf 1071957877524906022) (lf 15638012103) (lf 15638012103)) (lf 7449862207) (lf 7896044216647034552344)) (node (node (lf 4228112407) (lf 1053942375879884854) (lf 4228112407) (lf 4228112407)) (lf 1728595) (lf 3309887) (lf 8486322014807327686684)) (node (node (lf 24741897609229) (lf 981902374027870294) (lf 24741897609229) (lf 24741897609229)) (lf 778331) (lf 3424627) (lf 116553870114856)) (node (node (lf 4228341787) (lf 127554086502420) (lf 4228341787) (lf 4228341787)) (lf 1630363545428901930) (lf 1053942375476805639) (lf 8633913990591875072044))) (node (node (node (lf 47832447000599) (lf 1053958868151468084) (lf 47832447000599) (lf 47832447000599)) (node (lf 128656686547147) (lf 1044957171152568368) (lf 128656686547147) (lf 128656686547147)) (lf 3178765) (lf 8486457120597125791768)) (node (node (lf 2214830097) (lf 918844283200045128) (lf 2214830097) (lf 2214830097)) (lf 22817710100) (lf 3457357) (lf 8486403079600620503068)) (node (node (lf 4228243495) (lf 1053968764695822438) (lf 4228243495) (lf 4228243495)) (lf 6376005665) (lf 3473791) (lf 963880277192015912)) (node (node (lf 368669) (lf 828750302432985110) (lf 368669) (lf 368669)) (lf 7584211023) (lf 125351842578439) (lf 8633995055385167888428)))) (node (node (node (node (lf 9740205143287027277830) (lf 1035922479812231212) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 14295867593) (lf 101166210138148) (lf 14295867593) (lf 14295867593)) (lf 811091) (lf 954846689523728408)) (node (node (lf 102815008792731) (lf 128650377510964) (lf 102815008792731) (lf 102815008792731)) (lf 7449862223) (lf 3195163) (lf 774704901304713244)) (node (node (lf 88858040197222780681601030) (lf 1035937872975020104) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9076798002144061571222) (lf 3440993) (lf 981870488190664732)) (node (node (lf 11879686289) (lf 14497021960) (lf 11879686289) (lf 11879686289)) (lf 15571132642) (lf 94561490010123) (lf 128650377510952))) (node (node (node (lf 1433759) (lf 954865381221548084) (lf 1433759) (lf 1433759)) (node (lf 127008023060679) (lf 130857453862948) (lf 127008023060679) (lf 127008023060679)) (lf 974951) (lf 918817891967991832)) (node (node (lf 1946329101) (lf 8043699250522946633782) (lf 1946329101) (lf 1946329101)) (lf 5436448785) (lf 3178801) (lf 954848888547082268)) (node (node (lf 129204361732267) (lf 1035940072535146572) (lf 129204361732267) (lf 129204361732267)) (lf 1558297154224209946) (lf 3506539) (lf 954857684640038952)) (node (node (lf 135802102669463) (lf 14497021964) (lf 135802102669463) (lf 135802102669463)) (lf 128108608659657) (lf 128649974415371) (lf 7527091331768779194412))) (node (node (node (lf 14027071633) (lf 109959216431156) (lf 14027071633) (lf 14027071633)) (node (lf 128107668971721) (lf 127557845696550) (lf 128107668971721) (lf 128107668971721)) (lf 210014103650366) (lf 8633913979596758794264)) (node (node (lf 10805829783) (lf 8412616119798322495546) (lf 10805829783) (lf 10805829783)) (lf 6107619411) (lf 3227975) (lf 7379535384781250838556)) (node (node (lf 3288702989) (lf 1053959968065929302) (lf 3288702989) (lf 3288702989)) (lf 6376087639) (lf 3424633) (lf 126450682724392)) (node (node (lf 105015911276699) (lf 118758664650772) (lf 105015911276699) (lf 105015911276699)) (lf 131407411765419) (lf 102262098051083) (lf 7822320301741961707564))) (node (node (node (lf 100066162573463) (lf 1026938369496236084) (lf 100066162573463) (lf 100066162573463)) (node (lf 182524299550794) (lf 118761215950928) (lf 182524299550794) (lf 182524299550794)) (lf 3293453) (lf 8634103130781108699160)) (node (node (lf 10805829785) (lf 954873079682203720) (lf 10805829785) (lf 10805829785)) (lf 52232641470535) (lf 3391829) (lf 7822338307344378200092)) (node (node (lf 12819243183) (lf 15569420296) (lf 12819243183) (lf 12819243183)) (lf 23622975520) (lf 85764591550475) (lf 109959216431144)) (node (node (lf 4228309023) (lf 118759605059606) (lf 4228309023) (lf 4228309023)) (lf 7449960527) (lf 126451891093515) (lf 8412670155297269645356)))) (node (node (node (node (lf 352267) (lf 94566053969964) (lf 352267) (lf 352267)) (node (lf 1745097) (lf 118758664650788) (lf 1745097) (lf 1745097)) (lf 2023651) (lf 1053925882802274328)) (node (node (lf 102265185861787) (lf 7527109351664846848054) (lf 102265185861787) (lf 102265185861787)) (lf 16040730831) (lf 3211553) (lf 7822194192156302082076)) (node (node (lf 15436529831) (lf 109959216758856) (lf 15436529831) (lf 15436529831)) (lf 119311441666201) (lf 3375461) (lf 1026906484464451612)) (node (node (lf 3959873587) (lf 15571025928) (lf 3959873587) (lf 3959873587)) (lf 13208400242012121219110) (lf 1026915279751708683) (lf 837764092583641132))) (node (node (node (lf 1187857) (lf 1035930175722176564) (lf 1187857) (lf 1187857)) (node (lf 1035945575865450695) (lf 1044931881713664038) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 7986667575) (lf 1026904284635496472)) (node (node (lf 1310877) (lf 8634031089679745056822) (lf 1310877) (lf 1310877)) (lf 101553901283135817486237712) (lf 3391797) (lf 1035913683047710748)) (node (node (lf 128654538801323) (lf 8634103163766457532500) (lf 128654538801323) (lf 128654538801323)) (lf 122610245001371) (lf 3375473) (lf 1035922479140667432)) (node (node (lf 9076653869361651925142) (lf 127557308121100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638249672) (lf 8053489675) (lf 819749698234925100))) (node (node (node (lf 1812111379) (lf 1026932871938015284) (lf 1812111379) (lf 1812111379)) (node (lf 99739700883462732043010058) (lf 127555698245674) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3547567) (lf 8412616101106624823320)) (node (node (lf 12819095707) (lf 8412679170193105797178) (lf 12819095707) (lf 12819095707)) (lf 14430150867) (lf 3424585) (lf 8043618171436002656284)) (node (node (lf 1441965) (lf 1026940569324912730) (lf 1441965) (lf 1441965)) (lf 6376054815) (lf 3539321) (lf 100063611633704)) (node (node (lf 104466155454618) (lf 15570763796) (lf 104466155454618) (lf 104466155454618)) (lf 130857655943338) (lf 1035940071326973963) (lf 8486403088396713525292))) (node (node (node (lf 18143619768341) (lf 1026940568519524404) (lf 18143619768341) (lf 18143619768341)) (node (lf 182524299550732) (lf 130857454469230) (lf 182524299550732) (lf 182524299550732)) (lf 3260687) (lf 1053925883742339096)) (node (node (lf 725166411895472272) (lf 8634040106774604464200) (lf 725166411895472272) (lf 725166411895472272)) (lf 12618104422856248573974) (lf 3359063) (lf 918820093407363100)) (node (node (lf 16040452267) (lf 127554086502408) (lf 16040452267) (lf 16040452267)) (lf 6778806339) (lf 1026906483658555399) (lf 1053954470104891432)) (node (node (lf 12819325087) (lf 127557845565462) (lf 12819325087) (lf 12819325087)) (lf 131407411994799) (lf 702645107438092312) (lf 954857687056285740))))) (node (node (node (node (node (lf 548883) (lf 8634058105779951190060) (lf 548883) (lf 548883)) (node (lf 12416589985) (lf 1044926383752790048) (lf 12416589985) (lf 12416589985)) (lf 62129856716849) (lf 8412417942723020161048)) (node (node (lf 119309428007063) (lf 1035953265466703924) (lf 119309428007063) (lf 119309428007063)) (node (lf 5436465223) (lf 127557845991498) (lf 5436465223) (lf 5436465223)) (lf 3277077) (lf 900805692213231644)) (node (node (lf 29140078370853) (lf 981894677446475848) (lf 29140078370853) (lf 29140078370853)) (lf 122610110881943) (lf 3391835) (lf 8634031075386093895708)) (node (node (lf 26941189365801) (lf 118758396182536) (lf 26941189365801) (lf 26941189365801)) (lf 128658297356515) (lf 3489988615) (lf 116556286296104))) (node (node (node (lf 9887797121270329483274) (lf 981884780365135924) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1876181) (lf 14497021988) (lf 1876181) (lf 1876181)) (lf 1728691) (lf 7379472332187444281368)) (node (node (lf 18143888236565) (lf 8412616117599299239990) (lf 18143888236565) (lf 18143888236565)) (lf 16040714439) (lf 3424553) (lf 8633850931400998748188)) (node (node (lf 26940786647049) (lf 963882477960216652) (lf 26940786647049) (lf 26940786647049)) (lf 119311374549144) (lf 3359079) (lf 1053928082765594652)) (node (node (lf 1499191) (lf 15569551372) (lf 1499191) (lf 1499191)) (lf 131407143526567) (lf 102258474123275) (lf 981879282806980652))) (node (node (node (lf 2214731785) (lf 954873077803057204) (lf 2214731785) (lf 2214731785)) (node (lf 180325276262408) (lf 118759605190694) (lf 180325276262408) (lf 180325276262408)) (lf 25233924214) (lf 7379535382582227583000)) (node (node (lf 2080595991) (lf 981884781841825846) (lf 2080595991) (lf 2080595991)) (lf 114912791199888) (lf 3211583) (lf 7527091322972686172188)) (node (node (lf 3288703019) (lf 8412697199984778100822) (lf 3288703019) (lf 3288703019)) (lf 120410617757850) (lf 3506545) (lf 102258474123304)) (node (node (lf 12416630936) (lf 101165404733460) (lf 12416630936) (lf 12416630936)) (lf 58830516477995) (lf 918834384642424839) (lf 8043618180232095678508))) (node (node (node (lf 46732801187861) (lf 981901273039798324) (lf 46732801187861) (lf 46732801187861)) (node (lf 129207314784459) (lf 972891880533131312) (lf 129207314784459) (lf 129207314784459)) (lf 3260681) (lf 918817894384107544)) (node (node (lf 2214846493) (lf 102262635364410) (lf 2214846493) (lf 2214846493)) (lf 22817710162) (lf 3342667) (lf 837755300651417628)) (node (node (lf 7449485359) (lf 119854821408858) (lf 7449485359) (lf 7449485359)) (lf 122610177982622) (lf 3383707) (lf 102262634922024)) (node (node (lf 483357) (lf 127557308121108) (lf 483357) (lf 483357)) (lf 62129856929871) (lf 1035953265466703883) (lf 7896125292435443646508)))) (node (node (node (node (lf 581639) (lf 8634103141776224976940) (lf 581639) (lf 581639)) (node (lf 104465954111648) (lf 1044949473497317408) (lf 104465954111648) (lf 104465954111648)) (lf 202317723467824) (lf 83566373699608)) (node (node (lf 1269787) (lf 1053968763756265524) (lf 1269787) (lf 1269787)) (node (lf 6375989323) (lf 1071984268622544976) (lf 6375989323) (lf 6375989323)) (lf 3277079) (lf 1053928081825529884)) (node (node (lf 10773348927599370608674) (lf 1026930673720262728) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 122609976631447) (lf 3318163) (lf 8412697168098940895260)) (node (node (lf 11215841098488869093392) (lf 127555160375304) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 195719848542244) (lf 112155286634507) (lf 1053967664244621352))) (node (node (node (lf 1302673) (lf 100063611633716) (lf 1302673) (lf 1302673)) (node (lf 98531217785703672605851654) (lf 15571025956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147495) (lf 819738698689445912)) (node (node (lf 18143888187405) (lf 900819989085880374) (lf 18143888187405) (lf 18143888187405)) (lf 5436448841) (lf 3244331) (lf 837755296490618908)) (node (node (lf 90067113590792198824411146) (lf 8634103159368411021388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 52232909840411) (lf 3391851) (lf 837764092583575592)) (node (node (lf 101717107957927) (lf 127554757672972) (lf 101717107957927) (lf 101717107957927)) (lf 9076870068535266394278) (lf 125351036878855) (lf 94565516607532))) (node (node (node (lf 5436088337) (lf 1035937872303685684) (lf 5436088337) (lf 5436088337)) (node (lf 128107668906183) (lf 1044939578295173158) (lf 128107668906183) (lf 128107668906183)) (lf 210014640652382) (lf 8043618169236979400728)) (node (node (lf 6375596055) (lf 100063612108854) (lf 6375596055) (lf 6375596055)) (lf 5839167571) (lf 3350935) (lf 8633895967397272535068)) (node (node (lf 3020251149) (lf 981902374564741206) (lf 3020251149) (lf 3020251149)) (lf 778327) (lf 3252619) (lf 117653515960360)) (node (node (lf 34638576115755) (lf 14495809556) (lf 34638576115755) (lf 34638576115755)) (lf 1630361895557480490) (lf 1053942375476805643) (lf 837764096207568940))) (node (node (node (lf 84022336846697872777953286) (lf 116555749425204) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 128657491853515) (lf 118760007991358) (lf 128657491853515) (lf 128657491853515)) (lf 3195149) (lf 954846691403137048)) (node (node (lf 2214797329) (lf 8412670170690432434248) (lf 2214797329) (lf 2214797329)) (lf 14564368595) (lf 3490125) (lf 8633977032190565351452)) (node (node (lf 7449600047) (lf 126451891175526) (lf 7449600047) (lf 7449600047)) (lf 23623090256) (lf 3506559) (lf 981894675969933352)) (node (node (lf 1564735) (lf 1044923084546768918) (lf 1564735) (lf 1564735)) (lf 7584210991) (lf 125351842578443) (lf 918828889500385324)))) (node (node (node (node (lf 9740205152083120300038) (lf 1035922480349102124) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15369609417) (lf 936839987327189028) (lf 15369609417) (lf 15369609417)) (lf 811059) (lf 963853888912687128)) (node (node (lf 120407194837147) (lf 128650914381876) (lf 120407194837147) (lf 120407194837147)) (lf 14027448523) (lf 3244315) (lf 6715389547731715719196)) (node (node (lf 88859811084653856798556166) (lf 1035937873511891016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9076770979996205891734) (lf 3473761) (lf 981870488727535644)) (node (node (lf 97318457409680) (lf 15570763784) (lf 97318457409680) (lf 97318457409680)) (lf 1892455) (lf 837764092583575563) (lf 128650914381864))) (node (node (node (lf 1695903) (lf 963872580610506804) (lf 1695903) (lf 1695903)) (node (lf 117661570236615) (lf 828755801064947750) (lf 117661570236615) (lf 117661570236615)) (lf 974935) (lf 954846689523826712)) (node (node (lf 10738704538) (lf 8633995060882726027318) (lf 10738704538) (lf 10738704538)) (lf 7583965257) (lf 3211569) (lf 963856087936040988)) (node (node (lf 129205167038635) (lf 112158240014412) (lf 129205167038635) (lf 129205167038635)) (lf 1558295504352788506) (lf 3285391) (lf 963864884028997672)) (node (node (lf 105015642841239) (lf 15570763788) (lf 105015642841239) (lf 105015642841239)) (lf 128108541542600) (lf 7516618759) (lf 8043600165833586163756))) (node (node (node (lf 14027202705) (lf 954875276826345524) (lf 14027202705) (lf 14027202705)) (node (lf 1663051) (lf 1044957170481479718) (lf 1663051) (lf 1663051)) (lf 3350935) (lf 837753101091291160)) (node (node (lf 12819112095) (lf 900822187572265018) (lf 12819112095) (lf 12819112095)) (lf 5839151171) (lf 3260743) (lf 7527109337371195686940)) (node (node (lf 11812577450) (lf 1053959968602800214) (lf 11812577450) (lf 11812577450)) (lf 6376087631) (lf 3449251) (lf 7516618792)) (node (node (lf 105015911211163) (lf 118759067353108) (lf 105015911211163) (lf 105015911211163)) (lf 129207851638955) (lf 963880277192015879) (lf 7896107278036934131756))) (node (node (node (lf 117658348617879) (lf 1053959967663112244) (lf 117658348617879) (lf 117658348617879)) (node (lf 1495239061920104460) (lf 127557308973136) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3162383) (lf 1026904285441196056)) (node (node (lf 10805813401) (lf 8043744296414825070664) (lf 10805813401) (lf 10805813401)) (lf 52232641372183) (lf 3424597) (lf 8412634117704157593628)) (node (node (lf 16040468655) (lf 101165136265224) (lf 16040468655) (lf 16040468655)) (lf 1859683) (lf 774704900767711243) (lf 954875276826345512)) (node (node (lf 11732412989545260630046) (lf 127555698081814) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7449960495) (lf 128650377510923) (lf 8486457131592242069548)))) (node (node (node (node (lf 614411) (lf 837769590141796404) (lf 614411) (lf 614411)) (node (lf 1876169) (lf 127554757672996) (lf 1876169) (lf 1876169)) (lf 2023635) (lf 83570400231448)) (node (node (lf 119857371906203) (lf 7822257256844736544822) (lf 119857371906203) (lf 119857371906203)) (lf 13893198023) (lf 3244321) (lf 7895981168451274506268)) (node (node (lf 126456052433063) (lf 8412670172889455689804) (lf 126456052433063) (lf 126456052433063)) (lf 119311307448473) (lf 3391845) (lf 1026906485001322524)) (node (node (lf 12550856883) (lf 12348194828) (lf 12550856883) (lf 12550856883)) (lf 128108608643271) (lf 1053936877918584843) (lf 900814488306352172))) (node (node (node (lf 1140957193) (lf 1053944574500094004) (lf 1140957193) (lf 1140957193)) (node (lf 1646665) (lf 855785095410728998) (lf 1646665) (lf 1646665)) (lf 16577781975) (lf 1035911484024455192)) (node (node (lf 2214846491) (lf 954863184077553718) (lf 2214846491) (lf 2214846491)) (lf 114912858317001) (lf 3473717) (lf 1053928081825628188)) (node (node (lf 128655344107691) (lf 1026937270790029396) (lf 128655344107691) (lf 128655344107691)) (lf 120410684874907) (lf 3408241) (lf 1053936877918584872)) (node (node (lf 9076626847213796245654) (lf 15571025932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15638233288) (lf 837769590141796359) (lf 7379535393577343860780))) (node (node (node (lf 1812127763) (lf 1035940071326974004) (lf 1812127763) (lf 1812127763)) (node (lf 99740291179273090748661770) (lf 127557845729322) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3383707) (lf 8633977029991542095896)) (node (node (lf 14966579355) (lf 8412697184591615311930) (lf 14966579355) (lf 14966579355)) (lf 14698586323) (lf 3457353) (lf 8412553052910864777244)) (node (node (lf 1433647) (lf 8634112174264247173210) (lf 1433647) (lf 1433647)) (lf 122610245099727) (lf 3187075) (lf 900822184887795752)) (node (node (lf 104466155389082) (lf 118760006991892) (lf 104466155389082) (lf 104466155389082)) (lf 129207784521898) (lf 1053954470104891403) (lf 8633977040986658373676))) (node (node (node (lf 13745439023113) (lf 1035947767908483124) (lf 13745439023113) (lf 13745439023113)) (node (lf 14027432139) (lf 127557845893182) (lf 14027432139) (lf 14027432139)) (lf 3293455) (lf 83570937692184)) (node (node (lf 2617548835) (lf 963880278936961096) (lf 2617548835) (lf 2617548835)) (lf 119311441748167) (lf 3408215) (lf 918820093944234012)) (node (node (lf 12819226791) (lf 12348325896) (lf 12819226791) (lf 12819226791)) (lf 7181492323) (lf 1026906483658555403) (lf 112157702848552)) (node (node (lf 12819292319) (lf 828750302701420570) (lf 12819292319) (lf 12819292319)) (lf 131407344877774) (lf 6346382606463792283672) (lf 8043744281021662281772))))) (node (node (node (node (node (lf 73735) (lf 981879284283686956) (lf 73735) (lf 73735)) (node (lf 1515697) (lf 855785095008075808) (lf 1515697) (lf 1515697)) (lf 202317723713616) (lf 8486204919017992585240)) (node (node (lf 101165808427158) (lf 1053967664244621364) (lf 101165808427158) (lf 101165808427158)) (node (lf 6376005711) (lf 127557846040656) (lf 6376005711) (lf 6376005711)) (lf 3162391) (lf 918820090991149084)) (node (node (lf 55528357437477) (lf 981894677983346760) (lf 55528357437477) (lf 55528357437477)) (lf 135804250415303) (lf 3440987) (lf 954848890426392604)) (node (node (lf 62125695688745) (lf 127554489204744) (lf 62125695688745) (lf 62125695688745)) (lf 1876069) (lf 3489988619) (lf 1026938369496236072))) (node (node (node (lf 253969) (lf 1026920777309929524) (lf 253969) (lf 253969)) (node (lf 125358554317000) (lf 122058139484196) (lf 125358554317000) (lf 125358554317000)) (lf 135255098540210) (lf 7822194189957278826520)) (node (node (lf 18143888236557) (lf 8486403093894271664182) (lf 18143888236557) (lf 18143888236557)) (lf 16040845519) (lf 3457321) (lf 774704905331245084)) (node (node (lf 1333091880732508196) (lf 963882478497087564) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 119311240331416) (lf 3424615) (lf 85769960947740)) (node (node (lf 34638307581975) (lf 101166210138124) (lf 34638307581975) (lf 34638307581975)) (lf 135805726941351) (lf 112155286732811) (lf 1026915279751774252))) (node (node (node (lf 3288473609) (lf 963880277192015924) (lf 3288473609) (lf 3288473609)) (node (lf 14027399367) (lf 999900283486847014) (lf 14027399367) (lf 14027399367)) (lf 25233924214) (lf 7527109335172172431384)) (node (node (lf 4228112411) (lf 1026920778115612726) (lf 4228112411) (lf 4228112411)) (lf 114912791167120) (lf 3244351) (lf 7822239228152575868956)) (node (node (lf 26941055131661) (lf 8486484176279750525014) (lf 26941055131661) (lf 26941055131661)) (lf 1826911) (lf 3359091) (lf 109955995041832)) (node (node (lf 1531963) (lf 101165807435796) (lf 1531963) (lf 1531963)) (lf 1630363545429098570) (lf 981884780365135879) (lf 8412553061706957799468))) (node (node (node (lf 10182836931263069331474) (lf 1026937269984591924) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 129207314800843) (lf 1044949474571059248) (lf 129207314800843) (lf 129207314800843)) (lf 3293449) (lf 918817894920978456)) (node (node (lf 2214846489) (lf 8043699260418551283784) (lf 2214846489) (lf 2214846489)) (lf 186922681647124) (lf 3391821) (lf 7527172387765978988572)) (node (node (lf 4228243499) (lf 1035953266674679908) (lf 4228243499) (lf 4228243499)) (lf 122610177917086) (lf 3408255) (lf 918844280247222312)) (node (node (lf 434221) (lf 122060286967828) (lf 434221) (lf 434221)) (lf 62129856929839) (lf 1053967664244621319) (lf 8043699245025388494892)))) (node (node (node (node (lf 40134926082057) (lf 1026915280557473836) (lf 40134926082057) (lf 40134926082057)) (node (lf 5033746499) (lf 127557845647392) (lf 5033746499) (lf 5033746499)) (lf 974947) (lf 837753097467265048)) (node (node (lf 85231410240267290920763402) (lf 126451354222644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6375989319) (lf 130857454731374) (lf 6375989319) (lf 6375989319)) (lf 3326231) (lf 85769423487004)) (node (node (lf 1368103) (lf 1026930674257133640) (lf 1368103) (lf 1368103)) (lf 122609976533143) (lf 3375457) (lf 8486484144393913319452)) (node (node (lf 91882494582086001678942224) (lf 104465953177608) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 23891583012) (lf 125351036780551) (lf 125352379449384))) (node (node (node (lf 1433745) (lf 900822184887795764) (lf 1433745) (lf 1433745)) (node (lf 98531217821735768226848774) (lf 127558247759908) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121147479) (lf 837753097467363352)) (node (node (lf 2214830101) (lf 7822338321638029361206) (lf 2214830101) (lf 2214830101)) (lf 62127843418185) (lf 3260715) (lf 900805692213329948)) (node (node (lf 90068884478223274941366282) (lf 1026932872743518284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1558297154224275530) (lf 3441003) (lf 900814488306286632)) (node (node (lf 105015777091751) (lf 118759067353100) (lf 105015777091751) (lf 105015777091751)) (lf 9076843046387410583718) (lf 125351036878859) (lf 94566053478444))) (node (node (node (lf 5436219409) (lf 1053952271081603124) (lf 5436219409) (lf 5436219409)) (node (lf 14564335817) (lf 972891879862042662) (lf 14564335817) (lf 14564335817)) (lf 210014640652350) (lf 8412553050711841521688)) (node (node (lf 6375858207) (lf 7822320309438543102010) (lf 6375858207) (lf 6375858207)) (lf 6107603027) (lf 3162439) (lf 819740901605031964)) (node (node (lf 3288703013) (lf 1026938370301657174) (lf 3288703013) (lf 3288703013)) (lf 778319) (lf 3375481) (lf 119852807651368)) (node (node (lf 11584834533905444192282) (lf 15569551380) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 131407411962059) (lf 918836583665713163) (lf 837764096744439852))) (node (node (node (lf 84023517438318590189256710) (lf 116556286296116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1679437) (lf 127556101013566) (lf 1679437) (lf 1679437)) (lf 3244301) (lf 954846691940007960)) (node (node (lf 10625473221738958618640) (lf 8486457146985404858440) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 14497259730) (lf 3342673) (lf 900805694897848348)) (node (node (lf 11879702699) (lf 128650914431082) (lf 11879702699) (lf 11879702699)) (lf 23623090208) (lf 83566373568519) (lf 1053952271081603112)) (node (node (lf 4228341815) (lf 101165136379926) (lf 4228341815) (lf 4228341815)) (lf 7449960551) (lf 1053968763756265483) (lf 918828890037256236)))) (node (node (node (node (lf 106507) (lf 1053936878321745964) (lf 106507) (lf 106507)) (node (lf 1679561) (lf 118758396182564) (lf 1679561) (lf 1679561)) (lf 679987) (lf 981868287690604568)) (node (node (lf 120409073885339) (lf 8053981236) (lf 120409073885339) (lf 120409073885339)) (lf 14027448519) (lf 3277083) (lf 6862963500321660567580)) (node (node (lf 12215238823) (lf 1053952271484534856) (lf 12215238823) (lf 12215238823)) (lf 119311441764553) (lf 3490145) (lf 8486529180390187106332)) (node (node (lf 1466419) (lf 118761215098888) (lf 1466419) (lf 1466419)) (lf 61029808136231) (lf 981879282806915079) (lf 8053981224))) (node (node (node (lf 1695919) (lf 981886979388424244) (lf 1695919) (lf 1695919)) (node (lf 126457663258823) (lf 828759099599880230) (lf 126457663258823) (lf 126457663258823)) (lf 974903) (lf 963853888912785432)) (node (node (lf 10738704538) (lf 918834387058524214) (lf 10738704538) (lf 10738704538)) (lf 5436416017) (lf 3244337) (lf 981870486713958428)) (node (node (lf 129205167055019) (lf 963886876543598676) (lf 129205167055019) (lf 129205167055019)) (lf 122610245066955) (lf 3309935) (lf 981879282806915112)) (node (node (lf 7010591510958326464662) (lf 127556100014092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15638249700) (lf 7516618763) (lf 8412535047308448284716))) (node (node (node (lf 114361021759633) (lf 963882476215304244) (lf 114361021759633) (lf 114361021759633)) (node (lf 58829174317131) (lf 972874287944171562) (lf 58829174317131) (lf 58829174317131)) (lf 3482023) (lf 837753101628162072)) (node (node (lf 14966595743) (lf 900822188109135930) (lf 14966595743) (lf 14966595743)) (lf 6107586627) (lf 3342663) (lf 7822257242551085383708)) (node (node (lf 11812577450) (lf 8486529214475047567450) (lf 11812577450) (lf 11812577450)) (lf 6376087583) (lf 3473785) (lf 8053489704)) (node (node (lf 102816351084699) (lf 104465953177620) (lf 102816351084699) (lf 102816351084699)) (lf 130857656139978) (lf 963880277192015883) (lf 8043681230626878980140))) (node (node (node (lf 117659959279767) (lf 117655261069364) (lf 117659959279767) (lf 117659959279767)) (node (lf 1495239061920104460) (lf 15571026104) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3211535) (lf 1026904285978066968)) (node (node (lf 10805813393) (lf 8412679177889687191624) (lf 10805813393) (lf 10805813393)) (lf 12618104422856248672326) (lf 3473749) (lf 8486421093999130017820)) (node (node (lf 11745452199) (lf 127553415331848) (lf 11745452199) (lf 11745452199)) (lf 6913040483) (lf 85765396856843) (lf 981896874993221672)) (node (node (lf 12819325111) (lf 972891878788300822) (lf 12819325111) (lf 12819325111)) (lf 110620845065368920025317422) (lf 128650914381831) (lf 8634031084182186917932)))) (node (node (node (node (lf 42334217707533) (lf 900819985864507444) (lf 42334217707533) (lf 42334217707533)) (node (lf 15369674957) (lf 101166881308708) (lf 15369674957) (lf 15369674957)) (lf 2023603) (lf 83570937102360)) (node (node (lf 119859250954395) (lf 8633913996089433210934) (lf 119859250954395) (lf 119859250954395)) (lf 14966972619) (lf 3227941) (lf 8043555121041219354652)) (node (node (lf 26940786663461) (lf 8634031101774372962380) (lf 26940786663461) (lf 26940786663461)) (lf 119311374647496) (lf 3424613) (lf 1035913683719208988)) (node (node (lf 12483739827) (lf 101165404733452) (lf 12483739827) (lf 12483739827)) (lf 131407277777095) (lf 94565516541959) (lf 918828887084269612))) (node (node (node (lf 2214731789) (lf 102262098051124) (lf 2214731789) (lf 2214731789)) (node (lf 44535120453641) (lf 891813892429758502) (lf 44535120453641) (lf 44535120453641)) (lf 16577781943) (lf 1053925882802372632)) (node (node (lf 2214846487) (lf 963870383332311094) (lf 2214846487) (lf 2214846487)) (lf 114912724066449) (lf 3359031) (lf 85769423585308)) (node (node (lf 128655344124075) (lf 1035944470581657684) (lf 128655344124075) (lf 128655344124075)) (lf 122060489244874) (lf 3441009) (lf 94565516541992)) (node (node (lf 9076653869361651826838) (lf 101165136265236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925227) (lf 837769590141796363) (lf 7527109346167288709164))) (node (node (node (lf 29139004497941) (lf 1053954470104891444) (lf 29139004497941) (lf 29139004497941)) (node (lf 99740291233317385788735498) (lf 118759605272624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3178761) (lf 900803495874592792)) (node (node (lf 14966579351) (lf 8486529196882861523002) (lf 14966579351) (lf 14966579351)) (lf 14698602707) (lf 3490121) (lf 8486340029205837201436)) (node (node (lf 3288719403) (lf 1035947769116541018) (lf 3288719403) (lf 3288719403)) (lf 122610245099679) (lf 3219847) (lf 918836583665713192)) (node (node (lf 102816283967642) (lf 118760543928340) (lf 102816283967642) (lf 102816283967642)) (lf 1957999) (lf 112157702848523) (lf 900814490990870572))) (node (node (node (lf 18143619768329) (lf 1053962166686400564) (lf 18143619768329) (lf 18143619768329)) (node (lf 13960323274) (lf 999917877820375110) (lf 13960323274) (lf 13960323274)) (lf 3326223) (lf 774704900767809564)) (node (node (lf 2885984291) (lf 963880279473832008) (lf 2885984291) (lf 2885984291)) (lf 119311441748119) (lf 3424599) (lf 8043735265026314502172)) (node (node (lf 16040452263) (lf 14495809544) (lf 16040452263) (lf 16040452263)) (lf 15504023779) (lf 1053928081825431559) (lf 1026937269984591912)) (node (node (lf 12819243169) (lf 828753601236353050) (lf 12819243169) (lf 12819243169)) (lf 131407344877742) (lf 702645108243398680) (lf 8412679162496524402732))))))
set_option maxRecDepth 524288 in
private def p19021 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1474215801d002e2de42f085370712110c2ed83750aae084c22b85d9076a0ad420383df07ae09f44dd4b798bc617945bbc4f30a3a0e2420982e4859b0b345afc4f305c9178e00e8ad30aa2141400c84e716ee178459c85e30a9e2a5c29684f300360b94165841316f2176c5b98b5e96f7025c05c4b7388560e04132833f16e60f5a5bccad30aa2139c00e801704f12dde00e80170432087c2ec85db055a09d25bac4e70a212dce1ef834708992dc616d82ee96df110403881ba96db04d40ef4b6b87c60f2a5b4c38107ad2d9e132833e96cb14441b64b63812e0d025b0c34b06652d7e1e685ee96bb15442234b5b85520db25acc2dd067d2d5e00e801b07952d562a98a9296a704d41ec4b5187020e4a5a7c13503b12d3627585089697007400b8b449693007400d8b3c968f154c2974b45856209da5a1cb151683141c59fc553088d2cf61bc83cc9677066c0f781ce96730b3c19a4b37849208d224dc0ef09360082036c009007e2ccc0368b35890e11aa599c0ad00412cc60b181f4965f0e0c1eb4b2d82c62cae23e84cb03e925264a4801296530d74593c2df067d2c6606c809a95eb0ce404e406783ce019a554c24b046d159658b80228ac307ec01c455d81c2157224dc46d09351536153854c8abb06045544555852e08d22a6c1810805152e0e3808e8953006c0a180ff0951152628b836c8a8f058408f804102a2151a0dfc075088206e20dbc1b7083e06fa257c4af099207d2254c15f0951151e00b8af488e7005c2394535802e14d22a1c017163101b605f806c8a7302fc2a44467817e119a00ac0070029004600380108027001c009408f8032023a089c00b0225009600b8024825f006c097409180320242116c00d0459008600b802084bb007412e422b801a08aa118c00d046108be006822e822b002c08a406f801201ba12dc01d04b5008e00b80228a6f0ac4139425f803a097a293c5550a95147e2aa852689ff155427f44db8aaa136a252c555094914662aa851e89cf1584273449f8a9a127a241c54d090511d62ae847489c3157427045178a32145a285c5190a15140628c850089f3146427c44ed8a3213b226fc51909bd14c62a185308a53150c29444eb8a8613aa26ec54309b914862a185208833159420c452b8aca14aa292c5650a491336266853889df1334277450d8a1a14da20cc547083112d60298aa2895312a409744ab896a12aa592c36706d22b8616f83448997143426547fd869a1ff2272c4cd09c912462ae849088e705840208ae1028e11ca591c01700820544010406d80b201ec0364af981ba2be2590c10915412c7e069803888f70a8c1d8402b88f600aa57cc055053200e229acaf90049121629a8484963b101415d4949899e117a2afc34d1291134626884e38abe138a577c02b15de01ba001c1a7000511e6015847908c6005223fc47f00551526003807f00dd11d623a802a894715842a4841888e7008423984a295cb118c25b446780fe011409181610007001c233850d0946044c0018ae488cf001c2338010899314d426444b18a1a12c206fc0df060a01d226bc4cd09ad1b4e0f086d295f32be4015447788ee00aa58dc1e111c12c66003803d0042004c58bc46308dd2c56169834906612c4e16782e4825b006c0964b1195a6049c2538556961f07843e544c38ac2130a239c50d08e51b860f086e0961b10ac585c34b09812c2607a80b4960f05c408b44a78a86129a56ec2cf15b9116622c84f8960b07844144ab38ace14162b085048aa715542a9447d88fa00aa279c56109e512a62548ab303192c0e21a834d08a1158e2b2856315a92c0614d803895ff0784394469783c21a5a575c12f00562bac25544a18a9a1282231c54d08c52bf603f80ee88db157c23644b38966063a57dca970a352be623a855d08d51c5e35186bb02161c5a22ac4d70056115423f4af788f200aa269c54d09a52bb602e8aec95eb00840c6846d096b157c25a4af3852a00e2576caed0055122e2a6848a95e30f8c30e4aef8916153423c4aed88f6123403644878aba121a2a0c0110056150422f44978a6a125a249c55f0925133e2ae84ce95d7157c23b4ae980962b9e077802b0a821262572c06d0022121c2ae845e8903157c2404ae38ace14b62b0852c95c304040894adf831a12ce01584b30a83157423a445788ae150254cc42b1531130615a8ab888b7116c2604add85ce2b6e27c844708b311642ac445d88ba158a56cc0e906dd2b5e216844295ab10ac22844bb8ac212ea22ec45d0a9e111a544c3e315112b4e215844695a310dc22844bf8aca12fa567c4f30ac21442566c2db06320bba565c2cf05cd2b2635081e90f4d152e2a5841889eb155427a45038aca140a27dc56509f52b1e09d81dc958b05ec09d4ac381ee02da560c43b00d60be255fc17902712af60bb813a9577113420385630aca14ea55cc443156f0db4164c5530aaa144a160c2c100620b2255ac2cd05c92ace2ae84b2956300c401a80fa891b14d42464aaf846e2ab61ce83a3084d2aae14e823495530a9c01c4aa7883610841894aa581ae0d8a1b8c34b06e12a8e14c82c686cb0a74134436186ca00d41b04aa1888a0e2c54fc5510a3b158428e4a9d884a107406c80db03752a6e12c833495331114227854f152f15942b14a95885e111a549c431088d2a461a482d3065d) (ReplayFast.packedGroup 6 0x2012678c2f719df13fc2834ca583ce3292676c08d194d329640b8b0d0fb91a963528ca50d7925161a5894499d7042c084874099d307a43904ce7957a0762672c1df03b605e409d4ce382121cea670c2ad06d9264652181231321337e085873699bb06745ed4cdb83da077266cc42303b1308e61186c08d5307a4354472b96421caa66bc43d084d335618e82ee99a70d2c283856916c232066408ad48feb079c3fa4cd183ce1fea667c1e70fe12e765ce8bd6995307a465446a583ce07a435242e780c60b9a666c80503ce21fa665c1e710311a7e0f3869e999315b4663c3ef08661132662c1991801330e0f388029983041c5504cbf811a0772359c7a103d61aca65ec1eb0d5532ee1a6844c997307ac35d4cb783d61ae265ac5250a9d32ce1bb842d154113e627c8ab499630cf42134caf83ce2252656ccab0d651aa60f386a89957079c34d4ca983ce1a82653c19d03ee076a652c1eb0f55328e0c18156994310f41d54c9f853a09aa64ec42503b515de2bb857983d207842bc45778aee07942d24c9b986216ca64cc43d07611b4e62281e90da525161a68944992f03d405d4c958a0a2d9222cc4590891324e0cc81a2857f0afc01c4add80c62b72648c1e50d6d148e27c852298eb219463a886a991f31dc62e8568991b06ec645c0d901393226260884e990f014c1634c8585421002641c1e90e4932060f6808d03b531fe0f4871a98fb14b463dc53d080d31e615a840698ef10cc1f4844c98eb2f544364c7386f230aa638c5f30812047c1cd4c6f859e2f425a0c2cf17a210ac5a04c6d96ee1542635c34b0ac531a61bc8b2098cf140c2874c658326056a164c2c90891311e1f18c1a8dc31b846234c6387c62a62630cb6b07c6317e298856b089d31762a98ad298b70fa45d44c5981a200e262bc5e3071531562158aa0968f2d1c5b54c53907e079435f4c5183c207a436b4c4f8d66079441946e183d21b82626c17b0801312e41c81e50d71312628b8532988f20f40f286bc988b1abc0f2882e88e7002c2394c078866301a5f5c04917d52f8600b8be0975b002c5d64c0f80b6303a5eac3e317a9310e06b8368988300f40124af581ba2bd2562c3d1158930fe0bb8138987b04ec01b826a9877025c1a14c39812e30de1a0842503bd30d61518301166d30ce158836c986307a42c04c2f812e307a616c19d037130ae084838a985313b42a24c27820e17ca0b8c171023930962068b950891308e0f481eb0f5d30861f483e3122130164cd8c051501044e07e816b0225307e16e8340983710ac60d4be7873e2f9a5c8c03d172200421ffc3ff183e1a4c08486a0983f041408386b887ff19fc345810b0d010ff61fe803707fd307609a815497bf10b41bb8bdf088930066008444982f305c2ac4b5f859e2d7a60dc45d0899306625b818c97632e5c22144b1825a12c45d8449b807e126a170c2e1084d305e28b8372982b09f41614c13819a0bd403740038196000a248c491093203ba608c0ad007e008a607c0ab00d130365ca8406981705440124c0981fa044a603c3e90731137e26f824088b311641724c05847e2a1a2b1c56315a5300e26e8244980310642a74bff86fe0e4a5fec42108360c524c6c98d130d137e26f8558800705ac0014bfb956e11225fcc44908b22ad25fbc42b08992fd61ba838897e709941eb445588aa08c25f8c231072a0eea572c20f04b527ae1bb8388938f018c175498b823e04844c5418f95ca063a4bac07b12e926fe4e3807f010226fa4e3c9c700fa27aa5becb7d0a1d15262a4856c931b047c4c64bef812e02d25f6cbed1581287e0918121143d0ebe1bf83ae97db13ec2874beb88ca2fa611f8012966303045984be7854a08da5f2c3f907060eaa5f1c05b015602425f0c16500822bda5e0c009019a11f2380c261165119a65e083f68c0b2f84334860500c61c02334c05f00ca19a25f0c63b0d7201844334bdf8aa22f7628e838897b70b6c5ecc441084d2f5e1bc838897ab0d2c5ea841308220f1c571844c97ab0d2c5c0cb8117a10e36209838c97a70e0409983d88bcb0f8c1bc85e5078d2f461a5832e979f0f841be83c6979b060c2044bcb8a3214fa5e4c4fb05f12f1e083838e978b0abc2034bc3952e113a4e2c3df089d26764e389c5014e26725e0c50d08f92efe0f78a98977b041c5cc4bbb84b20cba2adc2dd0689116e22b8406835310c40d4844708b6156a5dcc4f90ab22a4a5dbc34b06612ed62938568976705dc08c4bb18036057c23e44d18516083c11884d104bd2ebe00e828d08e92eb60b580cf15ed2eae06d81d501352ea6219844e81ab035401c4ba780a22e9606b803897470a9411d45638ac6153a5d0c2cf06612e7e1c78b9d953e11125cdc2df16c52e661bc838c972f10245cac4570aad25264a4822a95672acc1984b9384e2008a5c8cb1700412e3e024828315df00245774b8d887e109a5c5c19302ad12ae0af818d095604b2097c15f01fe050c0974b8986122e1e06c8076970b0f245c1c1ed025607625c0c50b0ada142429883e3078e2dfe207844c87e707dc0ce81d886ab0d541f9844c96fb2a5c2264b79856a2aea2f9c377071517c616f83408bdf0f8c22745e58712178e28c852e8bb317642f945e186960dba2edc2dd05dd17662ec855115a517662f185e50a5a17645a485ee8bb3178c2f285f109ce)) (q (ReplayFast.packedGroup 6 0x23469d85070a12142c27a85310ada0f345c2862b102a149c3dd81f7038610fc6734527833210dc2934bb5994e076c3dd81ed033210dc5da8ad0995f3344657819d032e10940f38895105a0de421b8d1311060b3c29385070a5e15a422988969a2722541bc809719de2d8c1a38ac706ba2b0c01c889703f2344c5714caf99a2354c65783791aaa079c653808d07e604ac4418d3b0a1214c41e483e3112d35560f3882d11060d2c6aa808d1a76142c2b68ad7112d35561a5837903be04ac6a84d53812e33926a8cae3112d330e1f18cc295c70f8c56b8ae30791353e1658b629a9b079c4394d4b8fe6079c4334d49803e351e40881e7111505260f38882828b051429e851d0a5a2e640a48cf6953f2a7c22444b182be12c2662c431198934660f38800887710ec1bc8cca8877079c68c87bb0876141a6a2c1e710dd2a7e54f8b989a832a4c56084fb0a9d0afe16982bf06612f0e5e1853a99cf06746738c2c9a5f10d416983531566114266fc10919bd10ee0cc843b0a4d341604680b49987041c5cc8bcb028932fe661887a95f72bec5cc47fd8ffa079c4384b7f96fe0f2262bc4110661114e1a5837907c6114c65f844c828b0de42048145029e315c67b4b7d96fa0dba681c34b069a252a3fec34b0ff9317e62f8cf786f20f22677c09716c60d145638d2a999f079c4074cc996ee31ea63ac37d08720f8417cc11107350afe67782f8857b0af415f455b812e156a291cb7504e50c565898523071d0c4e189831505460d9a633c2af04e531760188368968710bc5a14363854e0d8a412c82506d92fb65f6836c98070ac45dcc18918492de61f18b9696cb0db415a893496ab14b454b8b84969b0ac46824b418a0e13d45894b3f869a31da55bc3e316f1209628b85448f670b4c1a48ac0835f06bc0ec445d8a163322205c1ed18b5007e00f809704461ecc22e889710c60ac444a87af104a0f8c1a38ca7105a2b5c2b58457081606243ab445d803e088c3d98825068e1174623885f102710ac55b445d812e34bc215845d11262b546638bf703da204c44747b38446007c04b8ca7104a0d1c3d981e710321fbc40d87bb0562152456bc3e3086e1132409c1dd03b60f7c55e8425083e0ec464f83448f67007c04b8825068e329c11181e70fd6204c3d98431088e153c54b8d108f67340c3d948138fd634bc3dc87ed0862111c2a78559152e145c5688bf7198e0db40f683df10260ab40ee81db0fbe2af420f83b307591fae21588170fd62ade1588ab890cb0a7c1354825812e33dc1a147f199fe2e5456b414d86fe05321e6c06315950b46650827782fe045a00fc21d003d095e0e18b6e829b08cc650401f84462adc112801f10c6214c62e886e803f2adc11187f104ee0f3441287a510fe216442482ad0b562ee417282eb156a104c20b82d110ca095c21884470aa21564273852d0a2e09ec1b68373003e05341a883c907ea112c0d4807b15dd21961398b5509d10f361e68865109e09645ea885090cb0b3c1568b3f162609642798d2316c90f36421882108620d2c260886084ef2adc11182250fe22154422886510d61e8415682591682104c5a6855109ce14b413b814d07992d06435825916812d36549882296830d2c64a8bd0956f1fc41118ab6967f0ab4172827309d613da55bc22501462adc0f38b3f101220643f78b4d0fc12cfe0f38b3f0f6a1f5c3f38431055a111c2a8855909ce13cc28b827b05d60db41b9806306a2126a59fcc0303ce10ac5a0834b167e09642898ce10fb9300e16781e70f661fac0cc843116820d2c59f84470ad2154422683c109452b6e56d8b12956f333c0f387e30ff62adc3e947f18fe2088c6338c0310c6214c62ec883112a2d3612c82ad18de2d341394c0398ba21644248d45055a10ac0e184470c721d3c2ab800f1805317662e850719da34ea633c22510aa2194435825918e91fc611187f1194e02340f3880910321fbc63387e08fe3088c3f88ca7011a35026a2c3f3157a329c04981f7185a06dc220807501ea34541064d4183ce11242a885570a0a115c6a04d43859e2a6a6a0cd3b100a201c3f38d3f856234a23f8c2250446329c04681e70fee1fc43f187d318cf0d2c6334b8d86fe2e3269ec259168134ee1678bb69a7331e44294d37886e113a668ccd110dd34d61f18c789a67079c3f04d3183122e5a697c42319c934b65818ad1118134ae14f83689a530f8c2034d2783ce3462692c2b1056a210a691c34b10fd347e58a83491929319e12c82ad18cd20a643a863f1052347c1698ac09a430df41f083c898cf0db463383329a3f21fc1a488749a3b09645414871869a0d2c4384ab786962adc5694b0b912610ac4278b0b10fd346e01883629a33202458a8800971f00745c74d17806e00c40ca4d1582de04ea689c12b03b92b160ec8ac5084d340e1f182b11a052ade1568ab69a230f8c5fb4d0f84b22f540f3881a9a1b09645ea4aed80122bb2685c2b1055a2412684c3e31a0f0ac46064d05855a1f7a5c2c37d07de2e145d44cbf882207b41e48331025632fa681c54917ed2a0e1568a829a0307dc0ce81c1185a070c03a4b97972e2b4a67fc3e9080d0a961528234958f00cc0708ac699fb0ad4606cc0d15a5336e0958cda99f70d3460d425384a60b1a67cc0e3016933de61c8223187933d61a68ad8982f305c2224cf383ce) (ReplayFast.packedGroup 6 0xd1459480dd0071034606880a091cf0d2c473497983c2235a4bacb4118dd25c64df897912ea25c2070c0e103b526ae4d18a57135e052c51049a39346050c0a889aa9347268c0a38a1a95c32b841a18b0b85320da2584c2df17b105be0b7817507b12b8e0b78138929b036403a407381b201ca223c94d088e255256dc05900dd0c4e0fe8312958f264c52f812314892ace0168d1a82fb05f408c4a9f9a560d12518c2a3046d119e507899b14d227ec2338a52837f06fc0db4a1f807226261af88c1812a0d023b3c76f1a7a1d9a402c80512fa287c50948059182201249bc2ad06e5239e1a6894c91cb2914512812113252306092811f130521c615682449053235c40cc1e110a5203621281b8900b28dc50f898886ab10ac1aa47f783c223923f6c2b51a16239a3f0c381026a0f645c587e1012e30dc2ae81dc8fc3088c3f047eb868e306a2b0c1f90ac11f8609a838107ba0f643dac2a104d11cd604981dc8e5708040ab45b787c62aea2dac16f03290fd61fa85ee8b3f2c843c1459783ce2142284c43d0759139604b8344899b05445c8445386f20f1a223c259124d0fd65c18cf68783147463d4355886a10dc46043538faa0b660f3884685af10d41a982d3156611320a2c2cf05a624da00fc01f028a0b5c40681e7110d0b5e16c801f05ae051465f834b06a90b6616c801f05ae05145cd834706ab10ac223854f152e3444667888885b3007c1aa8197084a0b5c0a28cef197e0b642158945088e0b4c2a8854f0a0a14b42518a9715220f141e08b7e86ab007c0a282d71aa632fc1a5842b088e153c54b8d111112079c26642d99a9a1ffa16bc01f1a8e05160a282d705b20d545bd81e7100a0d2c65282130fd50d5616c814519950b6616b8145112a2dec6918ad30ab2145c4498b0b06da084c158885e85af14240a2842b05b20b5c0f3880515b61fda16bc2d70a1210945b18347012e10ac22385590a2e0cce67c836e85b305144358c6d0a11051616b819d0fc21fb40a2859703ce0b643da834b188e1ee216cc37908562c8405181c7198a111c22985510a9e1564282852d152e145c5a4880706960b641aa8bf715aa0dbc1b683f5018201342cf84770926023c27283328b2f05143f687e105ae06740f3872b06f210ac5908cc508a61ccc167880688a710ac22385510a5a2d242a78a970aae115c28283e3188e114c6318b97080e0d3c1a8859703e22a7a0a2c2d7033a1f8439a87ed1032065c0a287a50f320d2c623842b159a0de405181c711022b4c2a8854f0ab214142518a970a2e19042db85b505b22b541aa836f03e20304076802b092e023c19982590442218240cc7ed0fc20b5c0cb8819199a1e9240cc37908562f243a7874b059e30023f6c7350fc20b5c2128b9b012e0d1412a83470fd91cae1bc842b0e551fb621587ed088d051616b87e1033a05142158bc90e8505163f08145086228c23f6c5510a9e14b454b8b3d19b62b5239ac7e105ae06742128cef0fda079c40c837908560d2c6238b210f72331416987348fdb0b5c2128cef0fc206744388cc710e220a40a28cc310561fb46574829828a22023f0cae316f6142416b819d03ce1eec404834b086e1f8468787ee8fc3084c40d8ab70fc11fb60468b0888bb025c0ed436786a6320216bc2d708ba0d9c3f681e7069610ac2238c8108262c8439e47ed85ae11741b3837908560d2c6238b210aa7079c39f44cd869610ac26682cf0ff2111c2a98cd309cb096411087ec899b10ac6408446828b0f8c0a242d788ba0d9c660882906960b5c31f8acd10d62b4c1678c8085af0d2c21585b10b662b4c2a785590aa6320454b851719a60b5c56a844d06de0db4141816d01da039c23f84e5099a2b1a640c5510a9e141454b8c81066120a643a882901ea2b4c2a885051a0a2c52636cc6d15a520a643a842f088e21d419485510a9e141427d8b1519da20a2660ccc108ba0d9c666c34b198f311c3d64cc3968621da660c45d06ce10ac1a58c47146132be43b864105a635025e4c379198128c61bc8cc10ea911766a98ccd1462354c22e83669463354c1b387a5146221fa562c163153f013c56f4a318e9e041c54f4819999a117621583791642079c39b443b9792153a1b3c509195e0ca421d82db08ba07dc1f98ca70882024c562813b006e0d9c1a58cc303ce20643a0810914620f8c40d4cc3912a2b8e3d787571986225a22ec45d19ca02340f3834b10321eec1bc843715c604ac0ec81ed08a2159c2b5850508ae2d8412c83c30fde084c40d8c790fc12b8e1a58ae288bb0d2c44a882d086e3394046845d025607640f684510ace15ac282845716c209641e18863112e084c69c445d8696334221dccaf065210ec1f98ca7157a02340498d01087e0d2c22e8cc70a16349a663c56d03ce2064663881488bb0d2c44a88791122117458a443b995e344c046843b069621e469781ed03b204ac6684d138696076c0ef81ed025634b42b48cd103ce20643dd880106f20b4c2934cd1912a20b41bc8d508877346419482d3087532be6a98149829220225dac31716e12b1e12e82b117be0fda284cd4919a232bc3d7881906f21424212819d0f762b1c40482cf0a4e141c297856908a6206a563c81906f2025c6778b63068e2b1c1ae8bb503ba04ac571cae310352ed60fc8b85958600e2284c8191aa62024167834b176a))) (q (q (ReplayFast.packedGroup 6 0x10f416f8d9106220ac4274831b0c7e2254074842b182d13a621e82df1b220c441ca8329109e0ac41788d9309a214dc29184e9015e03a427a863f05d60c644354d93909e225421581c89b2309bc16f8c9f067d1c063808c89960a056a1d7c34708560eba409c81311250ebe1d788931912213c44a8cd5952a156428b836d0562217c1098bf910d532266c98892910f0b7466a43af90ea224c6c88887112a0ebc647888d076632221d7c89511260ebc647888c875f225421e8d9706fe0ebc6ca83aa9b2f224c1198c889b2b05fc5f34d9190ea224c6c8886b176a213c6c9c4c11129364663688949b1f084c4354bdd98ee0ddc5ee85669a0b0b3c68283309b1b08cc21e82db0621362e1bb82f89b130184175483d8f56078c0f5883d003e1af24b7cd8912da0fbc4b74d8987c60fa44b54c19823e05440208c189b0f0df41f7839a943f030c0608562935f26bc1338a1e87830f8c1e08bd688070f741eb817b08052f0e5e18406958b0fa45624aeb80362baa6c2c37f19ad360e1a68ac0837b06ec0be81bc96df07dc0ce8b6e8f9f07843e749c585be2d9a4aac53f0a3e0be24a1c2b10fa1103e1ba840f138a0f623fbc67b12aa0c644a14085810a0c144a6476383c21d8a3b0c1e10ec119ae3fb88968a730a1429c44938102124a08ec3a10239181e303866b00c2019431e466b8cd6017c4344d0b87c633da5bec28f05ea08c2495c34b16f91fb63f68d0b125536061578c248a470ab429189369aff04d40ac4d7d8562101a22dc2af08b52e9611983ae943b003c4ca49b1957a2bea383c70700c2018c35f47078e0e017c43647ef90360ac43f749ad853e2e924d2ca1d136226940a189ac9383002400689c0928f0d344a344b3802e057c0a384b2958b0ddc562436785a60d9a6bdc251063d27ee52981a713f52f3621c815507be2f326bcc13507b9296613283dc9447108c20d81b883030a1c067847481ab060406a4a1d943a29640a58a22943b05440a38a1c9aef0ff420182a107b935d61318b2e9a37020c03a4baf847e0052580c29b058d094e029829b04a52a960618bae82eb01540ba43a7853e2a921d2c3a5074d0e5e02a82c685230a240b68af6845b0a441cb822c82eb05d45804047808e346a6b9c251064935c602484789adf014458f4c15852a30526b6c01b02ce2bda6b5c08301bd2f9e1538400802b012400a499f84962f9a4cec99f133926860928a2c89e326842784307860e0bf42134afd808a2bf234dc1e10f7d189e3138d6b0d36018c3494d6b80be01843d046278c4e17f403286209ad32ecc0ac4d67800a08aa381ca29149204844ca46078c0e1c0c03186ba88230b9454b84110899359616d8cd69ac70ac41b944ab809e12aa6b0c3e31a612d761bf8b5c9a1f0d14687833e8bcb09fc12a85e49abf0ac43334d5d962e3102037c059019a01ba6adc1170a112a9619d8aa49ab304243484d57812e329a0c6c04f031906860d08cb29aab04d41f9411582c204526a9c0cb15b53546321810b0ced326638480630d812bee21f81c08a13142464c8233077929be57d85ee88730e0c1ec42f988720be24faca4913ea069c5374d4d84aa2cba61bc183186d2d7608b83b094330c04555498d96ee2d72070c2651875037606e80e0930328644c689809433286409181211445286650c81251475261e08f89869a930d2c5fb4d41885e0d2455c4d398f8e1e6c084872c94d70edc5354bbb85a62eea696c3e3079127f665881de933f34b44fe899e9833128460c4abb87d210cc55d4d2d815a267a406c41d101934ae01e801498af0304026847e93430d2c54b850318ae11324cfc9a1014a267a4fec0ab13f9349e3c7875702161d02082c105020e222a4bdc97b0819348e0c0840080bb0174037409180ba024268dc1250021091e12385549a33083c145822c9a2707843e64d0f81ba026a255c0ff028612aa0bbc34d0c6d045e0bb811699f30a4c144836c99df002400581aa99db09941a24ce587d60d3c226411d82fe04720c7c047031e00525e5c29f04d12dce1f48bbe96570abc562c40717960e221d6c43f07060eb226fc0cf050e2caa257c287019e2b121ccc0f303fb07f410641cd85be2dca0e4c4df088504b60e180f5041904061f1842b06fa2b4c54c8c1b1a6215442ab80cf0a5a14a422b83c9073200340e481008207073408184af0259336e027828715bd30de2988c3698fb31f41e342e98a3a13cc1c781a105d1334e09b8131003d11e600384788927016c05280450122124c0094cd182ee00e2666c28b041e08aa665c05b017a0242664c3d31899331e1c083d8998b0ad46644cc387062d4a660c2cd0a21327604b8c9c995f09541eb4ca58ab2110a63dc3d304d531c61cb8c1a887710ec54a497b972a111203dc07d00f625ea637c19d169d30de67b812b02a9302e1bb85670ad215ac28e851f08ae31c25e7cb53026a3362080c3e9085a2f3c1be83c919fe2e5c146839b020212c602784b0980310bc5ce494980f625225ecc04118152cce01f8b32965b03045964949817e2b6a29cc07f17d608fc2468539000a2522582c193032200e244fcb05113d2e4628e838e96ff0f7c2034b4193b2264c03e89f295a3056c0ac8191027d295e1a58ad094370f6461f83b08a8f297c51289b30a8e29124dfc16f0329124e2498460874f0e9c21349af867e) (ReplayFast.packedGroup 6 0xed61da8ae50dd22b4c2ab83b50b82261c375c6ed0b8707a411743eb826a2e2c66183df07f210242b0818303b20fac0ee45c1833604d4569855708ae2f340cd8ad3076a1bac2ab845707d21b8c20443b58dd210ac0cd83b50a4610ac39a891310a20ddc26f452390a2245c1bc84df96421dc21dac19b0dd22b4c2ab83b50e6a10ac4c3822f0ede04245cf43b58a46066c569855708ae137c1da85c1026a325c0ab81710416081c10080b700e627d22e0cc2107fa306c53d8347185e073c56681c48a472b4c2a886e90a462ddc479452383361ba456985510aae115c28e85230e6a2ddc422876918e623c2291c42b0a46060c60e89108a4710241f48c6d11dd137e0e388ab0b82170c29184091532306c2038163009e137a39ac13519862e2c39a46e98336212c56988a5121a153c54b81e903ce1ba43ec882912160f8c56b83471a92204c4808b9b11ed20a609a8b8b10522424417ccc30e6b0fe41fd85610e6a00e2414c54f152e31dc1a38c3906962402291c3df07d20f8c4538cc31151073e1a58522833720a444c88cf105e078442881ef03362dcc54c856318c62b4c42683df068e08bc2a8854f0872130c54b812b039e023452b8c1f109120be44c88d3105e10c450d8b9e919f20a446781e1108a31b442548cf91a631b4467498787c6261a580c3f907f600e257ec3f917ca0a745974aed991607023edc84d03ce1f6a44cc81f03c22262572c6ef15b307a4428452b8a3614ac67b4aa785522dfa545c0931609034606880b892232f7c5ce89108aab10842aa4a8382a21cba357c1e90dd11a6634c81e903d61e7234cc6af03ce1a6253fc6f103d2214a518c94d03751bae42681e90dd5286e084875c9417104c1c449ed8706286a4dcc033005a06541cc47bd8f7a078c0f0879c8f7b1ef40f3882e930f115c61b8408930b07844254965826a33646bc4963993a13922a6c54d03aa33b24b0c2a7164915361328a5907b60e0c2a6495396ce0384210826514b22eac1a1494b87760e4a498c3190bb5034606880ba924f149c2b4492585522b12013c027002523d61f0840691832fcc2108b66912b04944c24893995232dc3d3488d96322e1c06c8d0090ff1a9c0f487ac90eb109c0eb813882f70f5c1ee817b027105e60bc813e90d709c462047c183c21f0242fcaab165d213e0f088468fef00645764337866e2f2a2d8c969129e256c5dd892e80db26e44f1806d141513f600e85b0879313f42014143888a15442968bb102860f223f6cd7905422d4a371c18318391a5e0f281e10d8119a61a6894e83a70a8463d40db81b6074c04d44ff89fe2a9a2fcc1e903ce1a5a032c7070c12019432045f7826a331a2b6c265165d155611a83b08a6b0ac4206451384aa2d82280c3b317fd13fe5188bfc89fb0fec5974011807a0042141c271050614d202fc4fd1932018402f886e89fb19bc30580650c85111e1f48d7c863b2a5c5d442f7939601ec4f6422982d6059c51a41c998a607840f486e2832f07bc58140c790e6078446d404d86320c7455582a508460f5c0e48319063a01e402680c7088e10bc27f82d3032e08a41a482f70fda13f42518221044a0de447444ff83920c7418c8079009a111c169842f018e065c114834909820bdc3f684fd094608841128379125d111e063842b046a0a8c2aa8aab0696111c62388fc888f130468e8925043e2e744a740c7818e23ec215834b0982254a063c22905a610bc1a482f70a023292026c239072a08d414082e30452111c2fc87f7123217dc1698349086a0bdc27e850109fe14142b68513162a2c0c40985e106da05b4063804d056a19a2223caab0aaa08d4151844705a608a41a484350fda0bdc27f8513109e087c5b288ea909f0d24169819704521fb417b84fd094608841bc8930888f2d64110844711fe249c4738a828fdb0b4c6788bba8393217c18c831d046a2aac1518b59054a07244838b59109e2414623890283930c6418e885f155608d41518b59054a155442781c912c6259415a83e315150726555823505462d64114842b0fda087c0e48961129630044ad47ed96b21fb45fd485f86320c7411a8aab05462d6411488e70856148c68181c9856a0722427c42307ad20f62198d86892702f42494813886a32ea3d5c125130d02fe05f8afc8e030a2c57246e180aa2c0235ec0d31a3518fe01e80128b670a8466440a5814a332a1ccc1c30731028606c80a08b63012c5964523869a23d202ec0c500b90ebe1648ad886230d1c617422f912622541178875069a0c4466a884e8623224c44a822f10ea0d3421a84c0845f20f444a83af045e1af4449831115a6154428285590a2e148c43f82df11821c02291c42b06960dbc26080e3109e34146c744e9841202ea188c85f112a224c15884490aa21564273851706da0d1c1a5887f164e095429b422f81460c4442f822f10fe18fc2f881eb0f561b8404c870087d7075c0ab422f869618fc449852307d222341f583ed05e216c42d9889508560b2426084e906da0dbc427856318ae0c6c11984d7045e29fa188c8930a460fa4446863f062221fc1a58813112918fe1d788948a47224c44a83af0a46217c15888130fe20d2c446831110fd148e21584430aae115c4498407056a085c42744e98c7e03a44498373056a0ac4427885f042621ac44a842b088615442798d888623)) (q (ReplayFast.packedGroup 6 0x9d41198c7501d6140464c81e7191a1a62119c5810cfd03ae2ec867e81cb10c4222855708ae09d411780e51a7e1ac2072c2750862111436a80e501d608bc61b8bf907ca2174119885687cb156428b855109e62d9417540eb888a156428b855109e60bac0578d2506e5039611785590a2e155c22b85850b0e1a043a481eb1afa14d46b183e507ce03ac0728ade8dab089413a822f08621d2c42a86b3186e21a4280897b108910f621e882a8d8f07a4363467f938e2b9a13ac21d04ea11242ab84dd0e8610f413a84490aae13743a186d50cfd1d0e1608b51023a1d0c4158a15103d1b566bf86c383d207843614275844a2c0c6bf8275039210c4222854f097e06646778d7f0ab2145c2ab84570aa213cc62881e903c215e44e38ae70da909d61128431088a155c26e855109e6139c5a883bb072a0efc3a288510d7e218443682c9055a2ad41758b13015a090426882748e8b2c0c6bf82c1086211142ab84dd16a204743a28a1518891d1634081e50e8908461478210960721fc21884450aae137433fcb51023a2c0c1608699142a19fa581c87f0d320b0450a8b0290b32154589885892f70abc4bd4ca58f4a07ac35b488f973e223a64ec695197a1e6264cc2b112f5285615a8245184a04940918a14991b11242ac85170aae13742a884e705920ab4670824504f6030c00781e90935321e692897b94be25ea574c4450aa2139c16482ad15d12dce6128a5f8306056a4ceca251326049452f46cf904220c45b9885c8d671b3c35945fd933a07a40f385fc933b18840f585fe8c072674301477794e62d0430440119aba00423bac77516261dda52ec5371afa262e12a83df16d10c8e5a88323131622541d089ec835f2ecc0d749a18646266c4d08a68875f0d2c1d74473998e2da409c803704d110ee4de899b14ba294c534812308e510be217843a98f719c412c86668c3b1874158861084c7098c01c4c5d8e6235f439f452b8a562e6248fc2b1123d314e08b8438986f2a4c65a8c748f6708741dd469d8f661a72610c1891761231e463867500d6253a50bcd730bb518263048a168ccb19940ed4c1f854e100a1a7ccf9069e306a60ccb130fcd305e48c88eb04b2241a22dc45b09ed12ae255840892e70d1c1ef88c085ef19ec1f1867c80f70bdc03d897294fb0c9c53e4977856a25da600c3a107b12a7e54f834097fb099c5944bfb841602da4e1c3bd0e0d0c1e1ce830685ef0bdc040807f13852a261c18d6494730ab415a877c944319ec544867c92ef246c15888ea80f701ec4bb49fb94fa27ec2334a178cbe0ac432c4665929a06da08ec117023a331a11fc23f1305182615682b50cc9180e30086090c163604301423f947e08fc52149bf9aee0f624c5caab073e2da24bfc051137d225644a898b12fe048c51048959472225450b414b9426269c0a58a3497cb00bc01980fa97870a8c11a4bbb87c62f0a5d2ca8f14d210145434935855a24d2412c82508192ba6058827a94172ac4643495592aa35f222accb508890bce28e8bd68423003410882f308a90b26164893685d3282c1744ae7856235f46b18c33081a33e40b280c315d10ace1598ae6973f0df41f782f896ff0f8c5e24b65815e358a504c1ef18c526be0f3822e84670ecc1194871877629da383c32714ed19b60078870895f12bc203406580ca1c1c33645c387c235f22a0c1e715bd14e62e1871889ff0dfc27f41d1808a14e20a6c3b3029905e60e881788967058460c4389800e1502020c0410965059e16f89ae8207059c081437b86f60e222aac41d0aa9261e56989870aad26c60f181e7107d22664d888990d051f063e087a103c620ca3e0c1e70f81244600f891114112cb600f883894630f8c40945f58bea2d242f64a1b862e3632356ca310d26078c35646cf83d232aa364c25516d51a560f48a1b0d2910f60f486ce85a307a4364423384660dfc168843c964b02645928343084a0372592c0990689251e1a589468f932c9435181e50f912c960f581e30dbd19fe0f481e70cfd2b96572867f03ce1a02572c1e915c92c0e3408ae583d61ca23d8c7b103c607843cc47b18f62079c40e48398f8e20e40f187a6946307ac0f2879a887b10f45d24a1b83ce32f239acd1116d60d1c39a48a1905607844504a098f5a078c41f49f583d21d424a1cb13110121fe43f894303d61afa4d8c1e503c619fa3e3c1e103ce1f1a39cc73903ce1d424c4c75103d21a2a4a1c1e710fd245e3d481e303d620ec00f86ba9227079c0f081e90f92007c351491183ce078443f801f0f991d8e3b1875492131d540f4868e837b108c0de48f1932627640408a08837b106c0de48ef81e2025405b48cf85be2622396c8cf03c2079c39648cf8e8a078c39448ab99be1d3a426c19d03ee007c42648a9805a3172453c19d03ee213244cc1eb0e59213665383f3191626c2414c2dd084d0b3616685668dd3067437447db869a1ffa3b8c42b06962ae239ac25516b11bb60ce81f7191a329a374ca3103b51a160ce81db129a07022cbc34b1736256a1dac3b50336165c342801f0d31165e2cb87de8d0b2b4c2ac85170aae115c2a884e7076a1ba40cd86850d32088421586ed03ce210c6be82b107be0fa44bd87db02a635345a246ed92860db41a3834b185e1f5a342c68503ce31b4422468598da1f4a207c1ed081d170639781eb0d09) (q (ReplayFast.packedGroup 6 0x3c01b808905820eec38380f307fa0c7c5d2891081e701c4079408980ae00dc00f800f03860c9c1608089077629a45168239137a26846028a828113028c1dd81a5072613fc09e81b1087500de0ad8089006e0c7c438409f83ee339c20d894a811300dc18f8057001e06940e1809f033a0fcc65381af129a04ec5f283bb08cd00de02b800f006e2b44044419583921f243de82b50fe102260078057006e027c1dd80f3027a01c44d28327011103ce0de8392813f003c0e1832700ae0eec53489e9027a268c313403782b6110465383f303ee06746738abd038607041938c8b161204ec0178037046e0b0c44a8391180a1702044c62713d1015e112821d00ae059c0078b5100ae09141c08d7f02b6060c044809f041603cc6bd832700e2021a079c08b01e502260c98141011235ec19380710416021a044c16f03060b041dd81a5011206545588b1f0eed06560368b1901e723c4301406d858225c4304806d13ed02260b7808b011203cc6b78b0104ce0f5a072c3df1531015e1c0805701ca25fc05d40e5801e2d441dd843f048a0e040ca80e5033a07dc21382e103760bfc4ce85730891065602b8195192e0c9a0cac057001e2d441c08245077609d447780a3017603dc5808cc7187e151a02bc24507022d440078233087e0b040fe827500ae05bc0ca820115c600b4663809b07be0e8440687eb068107f61c080e5033a329c2138a9d0139015e21f838116a209d40fe8d7b064e0b7c1cc809b02f60d0450c805713da03e458041fd96a20e0413a83bf0646015c5f28139198e26ac1d08627158e27544f189cd13a6013c254405783fa083402b8abf1602331a191cb51070209d421f8399011603e4580808907ae27b40388267046909d621f819d03ee329c616842707420cf41eb4245848a081c0ad424589d2081c5a88233001e070c1938381048a039444c843f0702225419181ad1611091621f819d084e0b2c224855109e60b94359423387762d42072c381077611cc1fc83fb04d204e41ee400f844a003c1198245113e228407280a3089215442ab855909e6115c28b827503c222742de889b0b7e19fa13acd0910410916007823301ca09145bd8275038e028c22485510aae153c2ac852d08ae2a5c28b849b16f2344463183e30306058c0678b57080e05540fa804f050e04ac2648b6b0056171412c85c6893708bc2e588bb0b9a22d421588c315ba2b9a13ac8bd119622dc69e88c4848b08cc00780e5003e1ec2119c00f01ca091411987e111422b4c2a884f304ea22bc58988b28467003c122821d09362b4c2a081e70465126e41581e70f710916072800f16f61ec408e842b088a091413a88af17f222c2122c8bd17f222fa007c2250b86003c24d82450b0a10c4222855708ae056c0c1840d147208743b487670ed9170e00782450b0a1e0c3c9877d1a7a1e222c2c49b048a03945bd8ad0848b039424d87e1001e10c422285850ec60784122449b81ca126c00f800f0e590f9e1f381e103ce244c3e585c30f7d0f9e11783e70b86245a2a0c55109e6216413a85408937126c2188445001e08942b945858eaa09d43a445738aa213cc3ba857304ea154a2b9c2750ea9126e072800f16f61cb2122c2750ebd08ce13a87e7161a1f42007c22501ca003c0b3c0bb0416056a08ec8cf18ca2ff40b38b0502660552007c00f023a08cc24d81e70489126e08e891101c90b260f087c4848b2c3c218844301ce1a6a119c0e5003e047608e800f03ce1a6c218844503ce09d4689411d81ca003c5bd84310886079c2a884f3023a09d460c87e2823b1fe4589880681d7079c587400f886203ac117811d088a155c22b800f10c20f8c63c82191085003e21880e5023a08cc051800f0432321a007c431088a156428b855709ba154427381410432214467082ad048a0b2413d8351001e126a2a0c94310d9047621880eb046611142a8855709ce13cc22b8ad101ca08bc10e8b7b023908ce07580e5086208bc11984450aae244422b8d3e87cf1e7c0f1883084671e7c6b08860823b216408e8b1304b22114633886c823b21245bf888081d710c40758233088a08641608b51023a156428b855709ba15442738b5107760e541df83e704ea285442143e790c221441568ce104821dc4139834d09a10f960f78a56846721b442a8275088903ae07282e30862110c2a884f316262ad42ab845709ce08cc63280eb01ca1f842ab84570aa213cc13a885910ae1b3c0b38133179909d62ab84570aa2139c52e4233846609d43cf885903c62dec41842758562300c29b8d7d19fe09541ef8b2f0f5108ce44087ad16f626c2075c7e110ee220441f8167177e0f7c5e940e7972a34fa072c0e5087a10c4072827501ce07a411787551526155c29480eb0a02223a075c0e510c22ba442840e78862039413a87230d7e1a3c222855703ce14a40738b9f0e3d039e35f86fb0a02323437740e581ca089407386c71045039e07380e503d220841f2844881cf039436282b116e63272072c43101ca039c0f482250de6326465640e781ca10c422281e90aae115c294827501ce1a1c37c8c750dee140469a86e681cf0394218844503d206642a784bf19de156428b855708ae03ac2b98d7d0a6a358c6198ae70526059402580e70a8103ae0728431088a15440f481990a9e12fc67785590a2e155c22b852909e6) (ReplayFast.packedGroup 6 0xdd46538d5719ba023409d414f827a079c087872d1aae1cdc0fe8552827b043c572413b8fce2d0c3f24125832e2b4a06fc0eb00062b4c2a8851d00ee049406f8bc70e91037e09d8ad30ab2145c06f872d1aae1d3c3aa834b186504ee56985510a3a10ac57281eb020e2ef4613809f154208bc35d819d194e0dd421f88291512023435b8b430d69049656985590a2e155c22b84dd0aa2139c28e879f02221e743d68d7d18660fa41a3834d0f52286c3d1411193d6053a075cad30aa201dc07581e70222043e56981950aa103ae21580eb01be26343a540df95a6037c2a840eb885626343d040df8a3a2f1a03bc003001e01dc06f81e701be04ec3a840df8f4e224c06f87f30f8e06746538d57109a023465f8a8916861ffa06fc8930f4e2b4c21587c7033a07dc6ab8cbf15ba0d9c31482570ffd01de001800f00ee049439c407790161e9c03b88930f8e043c647880e80ef16642cd87a70fd22b4c2ac85170aae115c2a884f30fe607a4350813d079a1f1c6ab88028007037c0018395001e03ac03b8ad315ca15442ab85590a3a139c26e8517046e079c3a4814f0e5a1d1c5da87550e9a06841588d410e9d08de56985590a2e155c26e855109ce14741ca8731029e1cbc3968bb503421cfc39b81fd85621dc20cbcb910aa101de00780df01d62b4c2a8851d178e003c06f80eb15a6154403b81950f3d01de007800301be03ac56985510ab2145c2a784fb152e155c26e84e70a3a10ac1ca8077013e1ec464b814f03362ed40cb81e11642188c3e184131b05065e3d181970f35053e67082ad17ae0d2c1a6827309a2090203bc00f01be03ac56985590a2e01dc64b81c5029e2ed40d087fd06c230cc51381bd82121eb20d0c2dd11de025c54f414f877a0b045a68a7480ef2b4c2ac85170a9e13ec2a884e70a3a053c0e285fd00ee1a640d081bb02121a540f48a250d3e0c5c34e41bb8d260ebc3d241a1976a06840848a17145106863498cf50f4506560848b90829f01e42158ad30ab2145c2a784bf0aae115c2a884e70a3a01dc34c8887029e1a540cc81e919de15d457386a6829f1e941a58c3310fd01de1568937071e01dc13d40eb8e72053c07587e8829f2b4c2ab8457029e05c40f38888829f2b4c2ac85170f4e1f1c449810f1866203a087c347069630bc40140df801e037c56987390aa204440f38c6d0e95037e00780030856037c0a781e7020e2a841ba819510aa21840c48d3116220f7c087850917f2215a0cac1e708562b4c2ab8457131a21b40b8c1890a69053e215898d15a6154428e87a1027f04241c740df81be04fc092c0eb03ce049209fcad30aa213cc3f987a7138e18a206fc0df01462b4c2ac85170aae115c03c813f01d6079c2d685af15ce222209fc0df00f2028c56985590a2e155c22b859b0fd2166409ecae7101d037e06f8ac88223147439482e90e6503ae0f3885a81bf2b4c2a8851d178e224a035cad30aa22ddc3594003801e000c56987390aae115c06f81e70ea61d24659814f0a6a1d52001c0eb000610ac56985570a52003c0e2806b027e0444083813c827f042409ec3b7145104463d487991b160fa43d6406b827a079c569854f097e155c26e86290f6e202c3f48199022206ac03587ff176a19b43ec413d8f4e04ee42d812598062222075c125192e2b4c2ab85290aa212ec075869503ce04240f48c9303421a8a075c51d01d61ea43cc8d8b07d221fa092c00f192e224a075cc271971037e39f873b07d2317203bc0b107fd000e00780eb001e037c09280a311de01dc09d81c5064227cc5a08993023602ec2a389b311ca29140ff803d000629b209dc00f192e049621584430aa204ec44940df801e03ac00783b7085604f40e28a29132a037c05c80970e5a1c0c092817114c1037e0e280de827b003c113831b192e003c1db89e9137a28b405983fe827714744f5838f07fe03ce0f581e90f5103ae21584430aa2147427980eb13d62ddc3fa886881d732fc5898d4a81bf003c11384430aa21474075825101be276a075c9d901bf18144f5860681170f7c65740898db207a441a408780ea06ea036c3f3194e2ecc06f4057985a1104332403781a603ea007c21d044a015c0438ad100da003c02b8037010e060c0ce81f7194e355c046826d01122e3416584490aa213cc28282e5011630945bc891e811725044908a9b12710226160814107fa35a41dd83931446070c102832714fa266c4de8a8f141e2a14543816d000e01240608282810f01b402b80370306007c4888b7901d608ba036c2250112022c1bf803702b206440a0800f087e015c0d2813f033a07dc6538087064e082c103806d0dd22c2464540878386082c043407b80f617f206fcc8b036d022e01b8057001e02240c883bb02b235a41c9813f083607dc1038c2c810f022c0438071063d022604f803700ae003c68a83f2806f056c1128057006e007c04480bb01ea0c9c4ce872c811313a401bc15b001e015c01b837f0112027e2fc86ac811310fc0ce81f707e6329c4538abd1612223457d403782b6015c044815b00ae00dc007809f032900de00783bb00ae070c01b82c10d3203cc0ca81c3033a07dc1f98ca7035e037c57640f388820c9411c8c0481bf037c19285da81bf06742208b71038230f406f8b58806f056c01b40898856110c2ab8457003e0f9c488403780ae))))) (q (q (q (ReplayFast.packedGroup 6 0x9544ba42f383ce1d040f0876507e63554095879506f234b4179852f0f1613d41e642f383d207843488d570ec90b9e67187a8837b08bc08482e68217042c0de873e8217041c085875485d322ac66f81070f490b9e117810b0e7907f61f781fd170614aa166c697108207a4372427384e61ebc0f1884084e7079c3e74263859a204a121c977126a246a0dfcb6704ca0682043c19d03ee0fcc653801f012606fc5d9843f1512021a116c177186618ca0e4c1f71859068660f83d681c3068421080e08023265400889b483770b7c13a4143828606ae1108002829f053c60e41a985e615420a1c04b00060e1c0a180f5038a085c4e141a184ca13920cac3d907ae334c13140e184ca2fcc0708097164a258204ac26517e602545808402828702ec025409584ca02541a1410f8ab2145c2ab84570aa2139c5a58ae681e7080c05a40bf953225cc2b1406b868e2302025c1a100d608bc0f4806b045e0e1c366872300960ed4001821300d631b4382404b833216042bf8ad30aae115c2a8851d06f633f45ef82b5081a0fb415a8ad30a9e2a5c2158ce50ab2145c2ab84dd09820dcc1a8844b009611d423f81a90932135c05f8b7d0485022621583e3028501ae0018ad30a9e2a5c2a88505085601ac04480f3021e07a40f281951a920d2c1ef845103da2f3c0e483e910760e0c04582cf0426313a0cacad30a9e2a5c4408837032a108c1c18b4f081621f2087c0f3011201ac0018ad30a9e2a5c2a88505085606ac6a4834b07be11440f68bcf0392043c1f4822d0706022c167821304e506ae569854f152e1c4c35b81e10db606542118383169e102c3874195826a2d4c1ef8ca3172d03ce044806b15a6153c54b842b070e0ed407981e903ca06ac1a584c1032a10f20d5cad30aae115c440883717be0ad443e840707be330a079c387076a2b4c2a78a97085603cc6a4834b07be114426081ed179e0722079c7130d6e2f7c67e81e10e1e0f7c66186da811301ac0018ad30a9e2a5c2a8850505c221fc04482e703d207ac6a481bb07d21884079838301160b4c16781ab159a1aca173c2e115a6153c54b85510a3a0e1c6a483e905ce0dd41c1871707150b9e569854f152e0b842a8850501160b3c10986b2811735240458bd0811321fc1c38b0d076901ae56985510a3a000c035813d021e2fd413a8bf305be0f7c5df8cfb011104f61328d7912ca108409e406b800621fc10b800304ca10ac1c383b500d62d641a384c085c332940f4869f19490b5609a8b4f0fda2e2c2b0410f8d86043a0cac6bf110207946a48a57032a20fa13acbf316ce0f7c3f542738dfe0f9436b4245826a103a116c6cb0e1e0f9436f41fd8be60c7428d41ab8f4607ac35a413f83fa312a09ec54d12a504ee06287f6821f20740f286aa81d707a40f0868280ef158404c81dc800701dc569855708ae154409d8003021e04f407581e10a3a04fc3af413d95a6154428e813f0ec5043e00180770276003c08781e111b1043e569855708ae03ac58d407780ee2b4c2a8851d0276000c0a0800f1afe043c09e824508562e7456985590a2e155c22b84dd0aa2139c28e81ab022235f415883e9045a30cc3b883470abe240c50d895c845b156c4328c2e83572b4c2a8851d027e1e4a09ecad30a9e2a5c09e81ab125e24b41f18d111a920d1c617892883572b4c2ac85170aae115c1398d3f038e2b4c2ac85170a9e13ec25f842b0bda17ac33a82750ac6306c670834f06de2ae40b6890d143e03b462b847d09ae132c0fa81a503322ed44a788c7158206ac17d82d5045909ce4b482b10ee230cc1888958827b2b4c2ac85170aa2141407a8acd17de251460d85b107c630cc496410f800601dc6bf813b0282043c56985510a3a04f4122c13f04e504f6569855708ae15442158237027a0de469f859e827b2b4c2a8851d046e04fc3c0410f9afe2b4c2a78a970aa213cc215800f027a043c4978663125a24746888add05ce0d1c6a78928821f2b4c2ac85170aae115c2a884f3048a043c69f82751a7a0dbc170895a821f25a43398d63021e0b860718bee827b003c6bf813d125e24b4159ca5f16f104f603c800f1afe04f2122c93d1a7e24ea09ec0a315a6156428b855708ae1544273813d1a7e028c56985590a2e10ac2f685eb04ea158c60d836f15720d3c0b680c1056504f64b4813d048909d61a385970cd109164b485e715cd043e4ac83cd127501de56985510a3a04ec007807703fa07a40f0813f0d0501de569855708ae154428e813b000601dc08781e90d0e1bec0848c73196609d2087c13b000601dc569855708ae07a46bf8245021e34fc34642839af21fb413442758df20fac37b407795a6155c22b800f03d21bd438d80770dc614d2139cad30a9e2a5c2ab845708561df43bd858d0b1617bc5bc8c4707c612ba122c42b0d1e31a439142378a3a0ba20fec1e103d21b720d0c42b1739065e06e8368827b2d2c2ee413b800604ec0b3813c829f04d44b281dd179e0a84545413d95a6154409e851d029d04f60cb8ad30aae115c21586b110c207944188c1d026a060c09e419795a6155c22b8d7f01d607220cac1ed07be2f3a0a7cbd7045d04f65e68bb107d2217209dc003001e2b4c2ab845710b62224075ca5f0a69037e095873480ef1c6c69f8718800701dc001842b01d6037c0f3813d029e1cc40f08b210f7e) (ReplayFast.packedGroup 6 0x562096c26517e60f6c210813319da04b40ad413781c2007a096c27f15f20cfa060c16f02a9021e09586c880c7224467480c100c6064404388e301f304c40aa4063810e238c031809301e202da031c0f9010e238c060806312d62d3c09a8423137d018e03180f912da021c4718bd512be117404b842515862a7c5b1835d0071018e07c896d010e238c0608063119209544b2896312d6257c12c893304fe0aa408cc437069616da07cc96d010e238c0608063119207b40fc81fb086e03e44b3812d12d625bc2f785670ad6115c09b8721023204ac630816b18f224520b5c25502d635f44994119810e238c060850500c6232421b8b8b007231e448a8119082605f40ba842503be023404b8bb712bd05f612a829f17aa30e44af4175810e238c272895f1a1a05d208cc52d00c62324448819909460f1c1658255023205d6499816b857a09fa09bc1e9112104b609a834281f3021c47180c11afe25b403188c9086e07b4448896b0bde159c28e80f882330954448808711c607a412c872109ca257a082c5ef0ad6115c62f8a6f09562eea074c0e906d103e6639879080c7018c04388e280c725b4031844112a2015c448896b194e023451881e90ace1c842828d57162a257a031c89107e60304098819d03ee018c08c81b880c71e44031810912ce33a44b6805712d6355c4af82231a1a24ca031c0f900ae0fcc0fb81fd038619e40318ca712da04ac046896b034607a420a84170e4234b46ab853312be142c5db40f98f2207dc0fe83f312da04ac653808d00ae25ac0ce84bd09721484298850318e634b44b3837519ba2c24111893f12be350c499406380c624fc66e82250709030644881e71029021e0f08890810b293c5328123132d01ee0f4871c80eb0d342a4881280db0cec5e54065803e015e02b809d00ae0674032817d194e07dc1db800300da28a40e1820900ea07040d780bb19160b7c5b38221068e0214187834e80eb107420d8429088206fc22283610aa228bc28e89470be62512036c057000601940ce817d03ee01b40db81c10386081c1048441076e088419089fa80db015c0018065194e07dc03a841d083611040d981bf129a325c0364075994e015c0018065076e09bc0ce817d03ee071c0d281c9040e082403a8a4d1476281459884c508da2f644d44075834a01d45318115096626da03ac1a502d601d40fa80cf018228440428a0e80eb069426384a11302302202fc1051a4d015e0ce806502fa355403a805700be081c16c8d5706c2239c03d87b316a101ee1db8a6b14aa28bc08f8d2680bf0674032817d00ea015c1048ca703ee11040e0805f0176322a02fc1f707e60674032817d0882070403a80571aaa329c6ab8b0905be0e041ea83b7067e082404282ef00be273c4e583dd0731015e0fb819d00ad01d61f981371aaa07dc0e189b900ea01ec096820d00da03e4133803880f706740fb81c31aaa01940be8a2312fe02ec6aa82d880eb07dc0ce806502fa070c511880d1aaa0684201833f1a2e04b40364065887e019403a81c3192e1bb203acd550706021c0328b2f07f210fc0ce8427194e0fcc0fb807b03921bb454e807519a101ee21f82090176322c0e083a100f502761118002810f09540328383087e329c046819d1aaa109c165808705b211242a88505066a0b82043cca707060fcc09b8d55013a16cc0328093032a2bcc0ba84e9010d05d60018175043a090c19380bb041229ca0bac2f3020a05d40f388110ff60c54404417590de220c18a888a820b0d4c0828ceb0f5d02760328ca7005a027403ac0f7017501961c1843f033a329c658806503ee070c65380991aae35545978b0101f208340ba827f0755019621f8ca701320eec16f8d01033a355c57a8383105235540fb81c7034a01d4374820704122cbc19083df07520a3c02f80650c4e34c4572428f93ce27844e489dd13aa27044ef828f09f90eee21f819d0706109a1d5c00305b10bce3c787850eae1e5c179861e86a71e3c082881085b31aa4611424592360914428835312362b4c2a884f315b21bbc48d800f10a2087c47982eb00c62c4c32f890501ea2fba122c3b510a2091416c435383c22352122c90d03ce1f7c21584450a9e2a5c26f81e111aa091463742d98856148c48641018202211a0fec1c3035d040647e81fd11ee0b6447c88ff0ed60eec0808b5111f506be0ce81af0d0907f61f582d911f20ddc1a988fb0ed604241c5851b0a4a2e7c451819d03f90d4e47f814303ce35543ea42d985b20eac47e42d986a623fc16c800f02b605640c886e104fe0f4c64242d987de211c16c87d519860faa1f7c76b11fa0fbc0c1818902b61f521f7c8fb11fa2de447f43eb83c223421d5c8ff076a0ef40d28ad30aae115c1f583df07d20f8c47c88fb070610fc42f83aa87d7175c2ea8a991836101c20480cf050e013c0b1847d0996213c0fa43e783d21bc21f2c00d003a0a2c57b411582c2047c60440fd81fa12cc08f811487bb03a41ff408b8aa2153c2828a9701150e7e1cf8ba287b3121c26782f5051e359c60943af843e003a1cccd510c550e46153847a86f7357c33e417d976605f40ec43698bc22b3c5654367856a0ac4474434f93d22a045298c710c0d0d0e1c089be86470994687431d87022fca18dc34d15750c461c18c3f18010bfe0fb806d80da10fc37642fb84fe)) (q (ReplayFast.packedGroup 6 0x274405689a6804729145238c35004608fc5238031008300245514023948e00c44e880150012260c022801308c211b40118299058609bc0284023934e27440568024800b29144e88015134e001402a8a3f0046290c0128043015a02ac50189ff130608fc009845f0d7a27c41ec83a7148d0096012898313a2010402c89f100b627fc00a8543047a08fc0238a4504722e1c35e843f01762232020c041148900960a08009004a16d40a540419486010c4e880151306014c520827117260104237823d047e120c2458c3500d2291c1718037063d014e4c18a430086274400a800500aa28fc11f8be900a6150a02ac2491555013618f832505da0134213403793a20054178830900de27c2012c9831426005451b88050999001601882f113a20054002803714320c2452389f1019a2b6c24684650c7e260a002c0051486008e13e8024800b260c0218055147e0a144e882f1002a2fac0098485092e117c2308469099e11b4277822b000a01744f88305148e0dac501806713fe03240558c0f17c6008c2a1808f05c60ca41378141038e09b411387b508e5019e1788a3f00aa010c00a801308d213bc142845f099e08ac002805d13e203641828a47001a005c0048067054200e406a815d030228f2033ca3f050a0054021801308be003400b8a4b00ce28f40b6818080cf0054021801308c607fc51b835117c1017600a8beb091a0a144e8800903a201746a98c13140627fc51e8a47135a01b42ae817304de292c58e8a3680ab0aa411f403780aa291c01b823d053a2aac0048067182a290a033c2f105520a1c02389f1056e0ab44d3801713a200540048059019a2bbc56d815d091231642368c11140500de02a823d15560bc44e8801513fe019c137827d1486011c4d3804313e202ac01b802280cf2aac2f8836480ab08f450c8a4480a71184240806680a330444d34047847e0c2452240418c7e00f42b2403b8496292201bcb3500b900c61288a48804b002414a82c4802b291400a8a43004a00be1608a4904460ef2012c015049e290a00ac025148a0aa405e8a0302a627c400a8163047d005601780a3134e260c51b8a13100a2c8c58b8014805f260c017815113e100be05e8a0300f2002401b4025817a082c5014009814e291c0048a03008e00861b58a428013029c523802f00a2269c51b89d1001212540108141028e031451a89ff019204e4055805b0a950086004846f0062269c4c18021008e290c01d886b004a29041378268801327444d38983014e0024231863f00fa27c45228163025e28fa010c0a7008210941948341134e010401080a301b628f4016809b03ae28d40538a47019e011c52182870076014c51b80511406260c00380551ad9014e0208021014600b404d81d7146a006c06d8a3d0452029c52380cf0306260c0238a43014e291c1438009100a35c2010c0471486029c5238287001200ec4d38053140601444c18a37025e291451f80cb02c627c4010809102ea27fa010c007002e125424b846308e200ac6958185004105d60288a371306002406281510a85058e18486bc8197029c0978a3f148e291402080c9019a033c4ff89f1147a06d45c44053808e290c02980a7814e22a2062c0410846107c212802f0282051c06240a7808e290c0538289050a065452540c590ea28d2053c2f10082011c52180c5148a0c041828a3f13e2054c4c180a717d6280c24680ca82a7260c0a8c07d13a1032e02e89ff01ee036a062ca45147a00c401780c514062e9c51b8163134e260c00b800900760c144f880cb100a11e2062c983008e290c52280a78602063c51f4041948a269c0238a4302a628fc0a88031005e029c5018ba7018a28dc5098041162e2f62062c03102a200bc0a98a3f014e280c5d38047148605d41378151134e011c5218271148201b44ff8865066e00c40178153147e029c5018ba7146e0a140068c4306060c1421389f1079e03145f08a4a814f269c4c180471486038c02a818f02f211bc24e8047148600ec559819904e2290419d80a6833330444e8418f85e20c140e889f082f3280c05ec0bd1305054e0a88301115205460188a45025e28fc524824d02a20e7c11d85551559054612682fd155d04be0238a43148e0dac50189a71306014451b800902a629040bc82b1025e292c0b28151100a063a0a8c151146d05e60238a4306d6280c4d38051146e05440238a4306d6280c4d3898300a231040ba846e82a7011c521836b1406014451b89a713060a1c004820f04e20544435846f08d6134c2708ccd0692096a0a8c151142504be0288a37008e290c018826f02a628d413583bf025e12b40bac463008104be0978a1282a709bc0e940558012118c05e863e8083260c4028bae801329145248055133e01540238a430062054c5238aa9166e0e54183830913e2002451b805106d6280a004c9a7008e290c525840502ca060c52380cd00120a2401d80171782112c2868a3d07ee0efc0bc8a35100a01020a9cc3500ab011c11f405386d6291a023c055146e260c0ba8053008e284a029c0531406269c02a8a3702a627420caca49133e28fa0bec26f0581054e230846d02a62cca0bac98300a6280c05ec08113a1029e4ff80a7017a03ba0b7c1d5146905ae2f282a907810256132827f025a0a6c0b58265079209fc0ad8c6517f62be404a416b87a2) (ReplayFast.packedGroup 6 0x1446b140c58caa02f42ab8457015a191c055864f1afa0f7c1f4814d0ca102f65698656815b195c05680550ca502b6055864f070202b4324865715a600f40dd864c815b02ac10f864e8157195c0148ad30aa202ac32382370c92195c56985590a2e155c26e855109ce14740888bb5014902ae32b8ad30aa20884014851d0c92016c084838d08b1029e0e58b6080ab0efc01480a716f2060c0f0815b00a9029e04e8029085619d41bc8b2100b502960148661014a1974053806f03c2016432240a783c21914052865d03ce07a431287e10c0102960148661014a01bc1bc8c550212016a052c6610446196456980e7048901fe0f78d3680b7016c30c802903c2183c30f80590286112430d83f30aa204ac2968af119ed016e30f802900fe0784307805b0bf6088c0508ad30ab2145c308861d18661dc41a38c2f0c2d01fe30f800f0c3e184c05080a5042a01fa052cad30a9e2a5c2ac84f9056a2c3430a80370c2e073430d40a18f2e1d8c4848b7b0f1211242ac85170176038c2f0409b88623082030c06101d102460e18b6e811f00ec44b408387f235d203fc77300061dcc3a3822300de050c21581e10eba2e7402b876e80df243c04188ed00fe2294425842b088a01bc48082cf15ba196c0e1898511a606746408b6f039d01be425806f00fe22944258d570d5d020e03f88a5048a020c487842b088a15442a7852d152e2614469805707e6037c485408392020914487877104420d9a03fc1a5076a243a037c1e111a501b6132856d154e09fa034c3e9172d019e1f1807480bb07a4305405b83d200a202ac02903ce188c00f85fc80a7078401440518162043a017c2b5015e0dca014c6410c8600a402880548053190c014863b043e00ba028c0290c76014c320402f805e016c31d402f805e003c321402f805e190c014863b0c8209bc028863108560ad42608037068e0d2c11789c50c7100be31b843502ee190401786310982190a017c05b0c761904017826f00a1016e0148642805f18d431b8cc1045900a6320802f0c4200a44c3822e805f050401740298c8215bc0178ad300b218bc0f2805b0c7200a4087863280b72b4c2a78a970aa214141a58d4918ee158c1ef863d0396144c597402995a6153c54b812d00520392018cd41162a0d2416982ab057204ec217402f8c8610ac31080310c8618840a18057005d016602b814280a718cc0298d0680ab18dc54a85590a2e08b2029c63307be014c2ff80550c6211242ab81e508ae18bc2fe8b7f0bee08ba02ac3df029a0fa431e40538c66028c2b7810f0891014610a8632809b045c0aa404998f619ea023c62b03ce190a022c05f145101061f18104807700ec020800e808704c40fc81dc8083088c01d403d859e022a01dc1ab10da31b4444403787c63032018c22f17921832017c1e30c5d00a60f6802904ca258c09e85fc805307b431781ef0c5a190c0148637086a00bc2108bf307be204a017c26516ce33b413a8347129a108c20d8383089a07041ef8bb307b500a616f8b67068e190c5fb83df0ada18f463b8640804f10b422a839a804b069c09340238e9a041c3d1402193de25f403f8a00802b079c3ab40138a6600262768536800b002401d8a450012004c1788235054a0084501816300120a8c523898305e2091c521804914960a040028a41003a00544f880cd004628dc0b288050711008e52580090546291c0108a0303fe008a009c9d11306001c004802114060014520801d002a29244cf8a4b005e290c0248013148a30d41848a4713e200dc02c80cd09162e3c1488165147a07fc51b40138012292411c83a3073a01345224009801200845018013148a29241298a4b1ad6080c5238023889628f2004c009014600944d340098042280c00980d3001203ec0418a44802727c451f80051482274400a89830026008c0138ccc8047004c4e88983004627c402c8005148228fc107828b0042280c00e8015047a08fc5228a4904a6292c0208a47019a304c244848f09c6135c12e823107e22bbc01e89a68027260c01189f1147e008450182f105ea291c009823d096a08fa009c0211406035c0028a41147e083c14580150052290c024801308be11a426784e109de3464380825d05760f841948363149500a60108a0301ae2c2a013c4d509ae1234234802715b5008e0118a4304de291412782c0804700145208271134d008601180210046030c4e880150062010c4f880471292122c24e8045005203ba022c023008627c402389d100b20014520828d0186007400a8aef008a260a023c2f105ea011a021c043047a00145208023051a030c4c1804500a227fc06c8a49148a014c02a8a3f0652083c050805b07ca0d242698bf080b700240ae80390536292c0b6816902de28f202ac053147e01444ff80e300aa0014520804313060114003823d00460a34061801d08ee138c0be870080ab0364004815d00720a6c525816d02d228f451a80bb1755014e184824680a3260c02289d10062001452080230186005419684910149011e1238a3e8087011c4ff804301b2260c0028a4100460a3400a8009000e0114009845f099e1384552815d00720a6c14b8a4b147e083c6668d1906920fc412f40438046274400a89f113060114009845f090e0f6402140478046001452089d1065a124c4c14043929228fc17882468063))) (q (q (ReplayFast.packedGroup 6 0x1f4c11087d081af026c04380430f7a016406b806e8197026c3de80870086016403780cb01af038400740cb8f7a021c021805900de2b4c2ac851707020914424834b007a032c11088448137021c34c8d7f0da5021e04d86eb0086026c369808702860fcc09584490aa214b468582448137010c04384490aa214745eb822f03ce059c3ee408780860274037404d87c614bc2b483f48087214c1f38245009a01bc043891902d6206446b8087003e2464026824511d634344838043185e089a043c81911ae214c6bf8d32809b206446b8853009a24643f08d32809b088c04d804d1032235c1df801f048a010c61c80871875026e40c88d7077e007c12285310ad601340218d57173622b404d8ad6809b23ac1228d0d120d010e429804d06ba0d7c1f3809700862e12026c04d084a29fc04b84e500862b0c4d680b6809b03744298a7f012e2db454f82cb068e091402682df01b2088c06b404d92f2246412283e3068e040421a844d0ace14b42b482cb009a018c1be8d210a4e04ac1f988ac809b246412283e3068e040421a844d0ad6115c2128421083a036c1c88409030601340ed833906c101360fb804c81b710940cb40d9848a01bc1a380d917ba018a06cc30b061a109406c82a701b625e4699842508420b5206dcd23080231340bf81d915f6066a06cc421077a328206bc907182e2e0448c40d591b2078442d40ab81561c6a069c02d19110346667803a81370d34080405d809e0a1c02e402787d20ddc0d28449004e323c0348cb31532155c08a852908ae12846038cff050a013c04d40cd86922fb2065cd2506d9005e00b8ae6818b005c10840bd802e336a04dc017175900ae00b802a80bb005c23e405b802e2b7a029c32500e20c9a024ca690246294a023c7b3072500c639383e30e49004e014809b0026011c02482dd03d207843058031185e21942724049813619ec02386670cfa34343384047844619dc04d867d02d619ea009c02900ba011c00982550136016c111804900a600c404b80f312c5016e00982550cde026c33d86770cfa016c13f80bb01e202f409583c302ae33140c882bd0cc102f602d801304aa02ec071867d0cee00a405e827f0552026c33d8b7b0ce2342c624837080b7004c12a809b06f60124029803109ca025c5928c3b05be010c5708be706422882009c67d018a00a404d867b0256016c06586770446004a065cb3d0bc631ca009c09b0cf604ac33380cb00260f2a065c09b05ed03261be83e118f903160ac8046813700a40f381e10c5635fc018401d826a20ba00dc38314b100665af82fb0a222d6a00bc0c5089215442968019002e03142f685f500b2006a00bc55109ce007400b822304f2177a00dc5d303c2023a00cc0c90aa2026c06580c50286153c54b84c3019a17242f484310032174409a80d3003607b40a7401b889e316c06840198032006c59d40d38afa07a42d740d187be10e42ec40cd81361544065854f152e03441ef80cd045e168c03f8d7f0b49033604d85510196139c00e801703c2034c11180cd0fc22d142ee40d3986235fc2bc4055826a0152068c0d50136154406584c301a2034a06ac5510196155c294837507020dfc2e685d907d20be42c840d38032006c11785a30bee2cec2d240d18aa2139c00e801703c22d1411180cd16a6177204dc5510136032e296801b003a2daa04dc09b135e167204dc0c50286026c04e859a8137079c06281430aa216bc2d18587070214140628019003a026c1ef83d7001e0ebc13285a9167216aa064c5510a5a03245a480cb03ce03440f185a481a3015c11740cb8aa214b40648b490196059c2a880c90a5a2d242bb80571935032e062859d00b216540f085928193032c06480d10aa2139c00e8017168a088c2d340d18aa2032c068805709ce007400b8b4504461772068c1e109ce03361118b4b0b9d032e2d781e10ba2015c2f480c9818a007400d8b4715a503162dd81e90b06059c0f385a0813f000c110814303d605041c380c503ce2b4c2a8809f0a3a015c1ff8050818b050c0a0806515a615445bb87c080fb10dc5dd4071959a2ed406580cd019201c416d80c50442000c1d2824300fa0b040d88a7480fb0b044f2899913f22a3403e82f6818b033406583950442000c1608243018a29445158a6701fa26ea066c225019201c41c28bda819708941de40c980e206745684071844201c40ce80c9023a0342064c003059901c622082db019201c4498825706320c4a064cb71062e2a245ed8221070235a41dc815b018b000c12182c11456266452889e514ea0484102805b01022832060c56103b502f60f08030815b0b4c5f640ab83d200ea052c1c305fd02260e381f480ab0e04060834280a32e6411740318caa195c04480a507be0fa43288383006219345f980028063195c05e8055034a195405283ed0aa2141402880310c95015632b80550286193a052c65700a233ec325408980aa193c05e854f152e155c22b85510a5a147432a80510c96195c2b8865306f20f8c6888b991a161024203835906b6022407f84b080ab015405e855109e601443258219156a192202ac0a50cae014432580bd0ab2145c32a834d00aa33ec67082b50ca60f7c3238d41063a1932028c0ab0c9e02b43238571017a155c22b80c5014a19545bf8bc50ca60f7c5b482550ab2145c2a884e7168a) (ReplayFast.packedGroup 6 0x3e00086d0801b00043844007992a2e82002c001045e320c0b3800c8007012c0474001813a00040018005000d000600784490a9e2a5c2ab84570006000400280290056078446f83e9191e2cfc6a483470046236a015c00f0002001444283e9191e2cfc6a48347005d00a6001800f000a00a401b81e1005500de22388848053000c00280d48007000c000803700ae00a201bc00f04660002017c01d138a21ca015c8df11c2111c46c401b832601dc582400f813a003c0148003842e000a007c01b033a027400288390006006c04e8217008606742128001000a003c055832300d1003e1de8c97001e014c53b899b035a081c024401b80060274002802b003611242a78a9700020e0c007802f17e60f7c5fb86691a621f6a017c0010056006c1c1843f084e0b2c22485510a0a0274002801d128a0cbc1988255011a329c0bd402b8002006c1c1843f084e0b2c224809d005e00ac01b8d79026a27f201bc01b013a00141a680c68057000404e8449070610fc21382cb003600bc015833d000a2db42ac851706de038c05b813e8057153c54b802a805f153c54b85510a0a001400e8945065e0954015cb2f07be2fda013c08304ca085c13f839702b5006e00083831612007421f84270596022c224400d845e078435281e70019004663c80ae800302740008011000a224a000c0110002001429c400781862382000cad30a9e2a5c2ab8457085605040088005001e006c0d2802719ca34445bc8d290bde0d440c58187000215ec02e809509960222000cad30aae129c00281e903ca07d426384c9093e00ac00580070002043409440278022009a00dc01b004f023c0028c7e803700a410b801a8023059c008401b800a00dc0434011800a2cb2007c011001e088c008c01b004e001456985590a2e004400e809706660d1c1a68b9b0f0d004656985590a2e00140088779069630cc0504011800a2b4c2a884f3014200bc00e8b0d16260042017c005005e1a2c050858f004e038409b8d570f1a050405e8758805f00144fa40118022010a013c005004e1d8401380eb0446028c01384490aae156422b851703c216243af80a103ce00bc00b4027800a02743a84023938a007200dc00513110046109877e800b000c10b8387077a001400d814300460044029820714ed0046137814100f2070c51481090021008e0ad80048037008c01d814300b211242a78a970aa21414215801b004e01ac00e8d4906960f7c2608043042601b41c18b2f007a0954053883280db2d7c434406b8286008c01d80270892155c22b855100da08845bb8868804711240d4822e803711242a78a9715322b5463583df00d500160a184490a9e2a5c2a8852d034a027c065800506f210ac1f18c471a1617bc2298347019e040c12a841905960cac05f400d803e1f2a002c4490aa214741c780050286000c065809f089206f4013805705ce10fc1c1800d035a30fc213801b0596022c00e400d837a027c0a180cb004e0b9c1c38005001a008c1de8251040e2252011c4490aae115c1d683df0f561022006c05715fe34e2002c3870286032c04f8125037a009c02b8d3905ce00340028aff013e050c065802705ce0e0c1c380030892155c22b85510a0a042408f840907be14242b68b2f0046007412a8a90801b050c09281bd00ae30fc00180cb013e11242a78a970aae115c21c831100360f7c1d48a5b003a101c2048bf714e203fc1ab815f009e0a1c0068aea8197027c0a184490aa214740858b99102e015c3e680c383c200ea05fc33f003901ae035801c81672e6c00e40b19ab21b0203dc88b00f6059c6a34037806e342446c83e318360d1c1a5801d17361bd40f4885a806f282401b4095856620e2043c3e319f634244914067856a019a017cc331afa14d41498165005d00de0f088268053050c01b88930006050c01b80290086034403481370f8d01a6586801c806f000c021802902ce050c034801d05a2010c0f4871b056a00dc38c813d017e07bc36e406982862c3463f402f9866358c04380c300b500a60a180430ea22b4c2d683bd111200a403c802f01460ad4586810f006e2ee400e885b045e02543d3402f8086050c44486b900d22b4c2ac8517005d01a60a18ad30aa213cc03482eb10cd01a61de89e902861d44413843100860ef44448029063221cc1a684c08053010c0e28a1d0051014613b8c5280970f8c117401d81960074059804b0892154428e82e9173233cc028404b819600741c38059013e0b24058401d803a0274065401d997e035c46e895b003a032c1598958803b032c0258135171600744ab8ca300d1035e0f0887a817b2b4c2a78a970aae115c21585ef16f234a456b81f303e202f2065c1490167059c02540b18f4a027c43d40af842a010a025c0cb03d2220c025809d10f5012e1c380b3015e02c402540cb8e2a032c025809d0e19032e05980af0e2a027405840b383c23242058c0b10d6e1c3402c871108560de45908688816311242a8852d03d221ec02c83f3045e04ac685808e815f1b6c0f48836813710e41c18d5a810f013c076837280df0ab403782eb09ee13cc275851104f602c41b9406f855a02bc059893716ea09ea00cc34b0031010621983e30082302c5d440438086059c04d4043808610ac04387bd00b201bc1c082450196079c06b87d706962b4c55c803d0562)) (q (ReplayFast.packedGroup 6 0x460b38bd506960b3c1e28ad7124e0182005c167001e10dc00585310ad611341a580008017342c690807b00c61404033811900010026653808d05ae000600481fb00a6077409a8005006a31340958003005a0304211841f084a329c019816700ba00740178255001601ec1bc8b3d0a5e07a428c80010715002e10e804717862d72004c009032203e2004c1670006002c21180210036067400880090846107c2128b05160e009c03d80bf17ce0e44012402780f6321464f83b10049002660e80050006004403d8155084a059c09581d700ba095459e81e90a6601b40048076804b02841db80b114650086212815b160a056402a81d700b900461118423000a011c10e80a3033a000c0b38395044a009c69481e90a7a14fc29d8545001e01dc00684e709e6136c54b851715ae01f413d82e51ac60d440f8803f018a010a005c00302ce009c0018025000a059c1f1800b002201ec0f483e301060004639852b0a3204ac02683f3086e003a008c501002207a400cc02300ce01d2008c0191b09002e00283e302ce0504031837d08660084005807b03d234fc00880768017018c1be843300420f8c0e3804d0a32147c020883d173223d42048c2b180e002c0b0818d009e0a1425b805b094207cc0894025826a1cac5a740218a7a14ec2968a970195005600a80aa803f00840b38003003e086c03380268043086c00f802100ce012a010c1e700ce023a00fcacd0052089410d8021072e056c00f4021843600a40128a0b044a004c01082990536007c0ad81c5077a08040158a79089629ea015ca07131e02044eb4029959a00840e28a75044a086c1de402783d201b2012c167002a02ba00fc01f015d00861128071015e01c400fc021015500560108015042a009c0038017011e00ac0c4834b00ce209200ac007002a001c0358007003e079c043401f804200e400f8027004a01441678007005214f429d8505152e079c0348bd1086e262c059402982e2001a00fc167003d00961128021800e079c010808b004a009c1a4816700ca00dc0148025014a023a014c00706da145422b8029015a009a014c089005205c401e4037992e004a012c02102ce0194003802701720234110834b013a0cc428384a506aa022c034808f0056017c69782bf03120092010cc9702ce01940e2816700420edc022402182ce007c00980650172024c039809b160203dc02f8020802f079c003c00702ce012c04f821700cd001e0b380270696005c02c80b9011a001a00bc0270442059c00f80570092027c00b8037002601bc5da803b05a60332037c3bd0582017c515403781ea2b3405a803b011a347a00bc167013e007c02b8017017202341a5803700262b3468f803a806f027c01b804b00f2086416081c513222092028c167017900e60b38064805f00bc0288038804f009c05c406b83ce023a021c2410085019e15a8042803b0d0400e405d868a007202ac2610039014e04c801c80a30d7400e402f86be0072013c0970039006616f801c802f014408d4003811e000c0b380a6800700bc001801d0442006402e40038006021c02980270006021c00b805500f5014e0018087002e01ec031805300ab05ac002405384ca249413f400384de014c01780a700aa0f7c001843902662cbc133806711de00e2033c26701a50156158801700f601fc021821b00ba01d40458055068e2c9c12a853709da151420340559866144428784f30821014e043801700f6018c1588ac4805f005c03d80871afe001415883c0802f088c0438017011e014c1bf8d7f000a000c0178069033a089402e8055003a2c2410e808b0086116c55a405584b208740218bc51852319a017cbff086e023c04383b300862f1429d8a97016600bc112806f00b9014e00b8223010e0154002802b00c60df41f489551a7e01a429e853b033a2d5200bc223010e01ac03380a703ca023c00b80630562014c55d8347164e095446782b1019200145fe8c8880a70c6c0454017802e089402e401780560dfc04780870562005c27384f3012a233c063821d00860b046338255165202ec58280f501ee055c0cf805319a2021204acab50115005e015821d0a7a144426c8095008619b400b4067803a019c04740a58562021a033c16700c300bc061802f1afe0014033805d00c2004c00183290152029403440a980ce01741a5843715ae159c2828d3b015224aa033cd0d010e0d2c109804300ce022c0388069086e2ada059c813089a022c1a3834b016501fe1578b2b178a14ec54b83c1000a2b140318375070e09bc00d806b00fe01a421f823d077a2bf4067401b826a30743f6801b0505033e0478043055e056c1de8193058e081c53a40cb9a5a2e0c2f740c785be335a05ec0bd00b1030e0f2806a816307a4000c001016101ee000807a802b000400a40458002011205ec0011a8900c600080308027000400940b7800219aa031c00100c5017e000805e815f000413940ab80020b62053c0010599028e0008242814300044b7409f80021fba04ec0010289025600085b88117000443c4089800222e2043c00110c5020e000869080ef000437e406d80021c9a035c001108101a6000882c80bb0004437405980021fea025c0011035012600087ba807b0004466403b8002200201bc0010e8100be00086c0805700043ab402980021d6a011c0010e15) (q (ReplayFast.packedGroup 2 0x35fc00040098156001e0b38017015d001604780b703d2079c003806c8003059c0188005194e02340048023003e024400680130006000427883cc800b059c0188005001e002c00c80231026159c296801b00f6342c0008d0d002201dc109800c80370864131800c8017059c0078031000a007c006800b0002) (ReplayFast.packedGroup 0 0x1015e0054000c003000e029c00481e9000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19021 : (runProg 6 (evenMask 217) (s19021,get4 s19021 0) p19021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h52 h63 h64 h66 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have good : Claims4 f s19021 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5283 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z7401 u28 28) u82 82),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R (R Z2875 u120 120) u127 127),Z4739⟩,⟨⟨Z557,(R (R Z5394 u90 90) u120 120),Z557,Z557⟩,⟨Z1977,(R (R Z7828 u44 44) u52 52),Z1977,Z1977⟩,Z3413,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u1 Z823 1),Z5681,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2220,Z3722,Z5015⟩,⟨⟨(R u71 Z1175 71),(R (R (R Z6804 u52 52) u68 68) u82 82),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2538 121),Z4107,(R Z5153 u84 84)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5316 u90 90),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u98 (R u66 Z1756 66) 98),(R (R Z7518 u44 44) u82 82),(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,(R u121 Z2961 121),(R Z4768 u90 90)⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5428 u120 120),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u71 Z2019 71),Z3501,Z4931⟩,⟨⟨Z973,(R Z5714 u120 120),Z973,Z973⟩,(R (R Z2291 u112 112) u124 124),Z3780,(R Z5049 u124 124)⟩,⟨⟨(R u30 Z1305 30),(R (R Z6936 u28 28) u70 70),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2646,(R Z4247 u124 124),(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5338 u90 90) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R Z7591 u28 28),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,(R u121 Z3060 121),(R (R Z4796 u90 90) u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z5479 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z2077 u112 112) u120 120),Z3579,(R (R Z4950 u90 90) u124 124)⟩,⟨⟨Z1076,(R Z5783 u120 120),Z1076,Z1076⟩,(R (R Z2344 u110 110) u125 125),Z3829,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z1393,(R Z7046 u74 74),Z1393,Z1393⟩,Z2731,Z4321,Z5225⟩⟩,⟨⟨⟨Z453,(R (R Z5370 u90 90) u120 120),Z453,Z453⟩,⟨Z1899,(R (R Z7695 u28 28) u52 52),Z1899,Z1899⟩,Z3352,(R Z4847 u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z5574 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z2131 u73 73) u97 97),Z3661,Z4975⟩,⟨⟨(R u7 Z1135 7),(R Z5832 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2448 u112 112) u127 127),Z3875,(R Z5109 u84 84)⟩,⟨⟨(R u62 (R u30 Z1507 30) 62),(R (R Z7159 u44 44) u74 74),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2826,Z4571,(R Z5256 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5290 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z7449 u28 28) u44 44),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4748 u120 120)⟩,⟨⟨(R (R Z596 u68 68) u74 74),(R (R Z5405 u90 90) u120 120),(R (R Z596 u68 68) u74 74),(R (R Z596 u68 68) u74 74)⟩,⟨(R u7 Z1987 7),(R Z7845 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3424,(R Z4913 u84 84)⟩,⟨⟨Z879,Z5693,Z879,Z879⟩,Z2224,Z3738,(R Z5019 u124 124)⟩,⟨⟨Z1195,(R (R Z6829 u28 28) u68 68),Z1195,Z1195⟩,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z4133 u84 84),(R (R Z5169 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5323 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1765,(R (R (R Z7529 u28 28) u52 52) u82 82),Z1765,Z1765⟩,Z3018,Z4778⟩,⟨⟨(R u30 Z655 30),Z5450,(R u30 Z655 30),(R u30 Z655 30)⟩,Z2030,Z3517,(R Z4935 u124 124)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5726,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z2295,Z3789,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R Z1364 u28 28),(R (R Z6969 u52 52) u70 70),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2658,(R Z4275 u90 90),(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5355 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u98 Z1846 98),(R (R Z7595 u28 28) u52 52),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4816⟩,⟨⟨(R u7 Z720 7),(R Z5501 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z2082 u112 112) u120 120),Z3610,Z4960⟩,⟨⟨(R u30 Z1081 30),Z5792,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u48 Z2402 48),Z3835,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u30 Z1449 30),(R (R Z7078 u44 44) u74 74),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R (R Z2741 u54 54) u61 61),Z4347,Z5230⟩⟩,⟨⟨⟨(R Z462 u2 2),(R Z5377 u90 90),(R Z462 u2 2),(R Z462 u2 2)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7728 u44 44) u52 52),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3359,Z4862⟩,⟨⟨(R u48 Z771 48),Z5657,(R u48 Z771 48),(R u48 Z771 48)⟩,(R (R (R Z2161 u34 34) u46 46) u58 58),Z3674,Z4996⟩,⟨⟨(R u7 Z1145 7),(R Z5857 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2452 u112 112) u127 127),Z3883,(R Z5128 u84 84)⟩,⟨⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z7168 u44 44) u52 52) u74 74),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u63 Z2830 63),Z4679,Z5262⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),(R Z5301 u124 124),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u1 Z1674 1),(R Z7486 u52 52),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2940 57),(R Z4757 u84 84)⟩,⟨⟨Z621,(R (R Z5410 u90 90) u124 124),Z621,Z621⟩,(R u7 Z1996 7),Z3441,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z926,Z5698,Z926,Z926⟩,Z2236,Z3759,Z5032⟩,⟨⟨(R u96 Z1210 96),(R (R Z6843 u28 28) u68 68),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u98 Z2589 98),(R Z4175 u84 84),(R (R Z5185 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5329 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1791,(R Z7565 u82 82),Z1791,Z1791⟩,(R u57 Z3022 57),(R Z4787 u90 90)⟩,⟨⟨(R u30 Z666 30),Z5455,(R u30 Z666 30),(R u30 Z666 30)⟩,(R u48 Z2044 48),Z3524,(R Z4941 u90 90)⟩,⟨⟨Z1051,(R Z5741 u124 124),Z1051,Z1051⟩,(R (R Z2318 u46 46) u61 61),Z3806,(R Z5062 u84 84)⟩,⟨⟨Z1375,(R (R Z6990 u52 52) u70 70),Z1375,Z1375⟩,Z2665,(R Z4297 u90 90),Z5208⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z5360 u90 90) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u98 Z1858 98),(R Z7625 u52 52),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4821⟩,⟨⟨(R u71 Z733 71),Z5523,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u57 Z2093 57),Z3644,(R Z4964 u124 124)⟩,⟨⟨Z1088,(R Z5809 u124 124),Z1088,Z1088⟩,(R u63 (R u48 Z2411 48) 63),Z3859,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z1484,(R (R Z7097 u28 28) u74 74),Z1484,Z1484⟩,Z2758,Z4399,Z5247⟩⟩,⟨⟨⟨Z529,(R Z5382 u90 90),Z529,Z529⟩,⟨Z1928,(R (R Z7752 u28 28) u52 52),Z1928,Z1928⟩,Z3376,(R Z4881 u124 124)⟩,⟨⟨(R u96 Z787 96),Z5668,(R u96 Z787 96),(R u96 Z787 96)⟩,Z2189,Z3707,(R Z5000 u124 124)⟩,⟨⟨(R u71 Z1161 71),(R (R (R Z6738 u28 28) u68 68) u74 74),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R u48 (R Z2478 u46 46) 48) u64 64),Z3993,(R (R Z5135 u84 84) u120 120)⟩,⟨⟨(R u63 Z1571 63),(R Z7217 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2838,(R Z4699 u120 120),Z5269⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5308 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u98 Z1752 98),(R (R Z7499 u52 52) u82 82),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4762 u84 84)⟩,⟨⟨Z641,Z5419,Z641,Z641⟩,(R u71 Z2012 71),Z3469,Z4925⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z5703 u124 124),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,Z2272,Z3763,Z5043⟩,⟨⟨(R u57 Z1239 57),(R (R Z6876 u52 52) u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2634 u52 52),Z4229,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5334 u90 90),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7584 u44 44),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u57 Z3033 57),(R Z4791 u90 90)⟩,⟨⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R Z5462 u124 124),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110)⟩,(R u48 Z2050 48),Z3563,(R Z4946 u90 90)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z5765 u120 120),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2334,Z3825,(R Z5067 u84 84)⟩,⟨⟨Z1389,(R (R Z7027 u44 44) u70 70),Z1389,Z1389⟩,(R (R Z2716 u84 84) u124 124),(R (R Z4305 u90 90) u124 124),(R Z5219 u120 120)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5365 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1879,(R Z7641 u52 52),Z1879,Z1879⟩,Z3337,Z4838⟩,⟨⟨(R u71 Z742 71),Z5536,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u57 Z2102 57),Z3653,Z4970⟩,⟨⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),Z5824,(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,(R u63 Z2418 63),Z3863,(R Z5096 u84 84)⟩,⟨⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z7133 u28 28) u44 44) u74 74),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2767 u118 118) u125 125),Z4495,Z5252⟩⟩,⟨⟨⟨Z546,(R (R Z5388 u90 90) u124 124),Z546,Z546⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z7766 u28 28) u52 52),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,Z3385,(R Z4896 u124 124)⟩,⟨⟨(R u96 Z801 96),Z5675,(R u96 Z801 96),(R u96 Z801 96)⟩,(R Z2212 u44 44),Z3713,Z5008⟩,⟨⟨(R u71 Z1169 71),(R (R Z6783 u28 28) u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2512 57),Z4067,(R Z5142 u84 84)⟩,⟨⟨(R u96 Z1581 96),(R Z7285 u52 52),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2863,(R Z4715 u124 124),(R Z5274 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5286,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z7413 u28 28),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R (R Z2876 u120 120) u127 127),Z4740⟩,⟨⟨Z579,(R (R Z5395 u90 90) u124 124),Z579,Z579⟩,⟨(R u7 Z1981 7),Z7834,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3415,(R Z4907 u84 84)⟩,⟨⟨(R u1 Z828 1),Z5683,(R u1 Z828 1),(R u1 Z828 1)⟩,Z2221,Z3733,Z5016⟩,⟨⟨Z1182,(R (R Z6808 u28 28) u68 68),Z1182,Z1182⟩,(R u121 Z2544 121),(R Z4115 u124 124),(R (R Z5154 u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z5317 u90 90),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u98 (R u66 Z1757 66) 98),(R (R Z7520 u52 52) u82 82),(R u98 (R u66 Z1757 66) 98),(R u98 (R u66 Z1757 66) 98)⟩,(R u121 Z2962 121),Z4770⟩,⟨⟨Z652,Z5445,Z652,Z652⟩,(R u71 Z2021 71),Z3505,Z4932⟩,⟨⟨Z976,Z5719,Z976,Z976⟩,(R Z2292 u124 124),Z3782,(R Z5051 u120 120)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z6955 u44 44) u70 70) u82 82),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2647,(R Z4255 u90 90),(R Z5199 u90 90)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5352 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7592 u28 28),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4797 u90 90) u124 124)⟩,⟨⟨(R u7 Z714 7),Z5484,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2078 u112 112),Z3591,Z4952⟩,⟨⟨Z1077,(R Z5784 u124 124),Z1077,Z1077⟩,(R (R Z2345 u110 110) u125 125),Z3830,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R u96 Z1426 96),(R (R Z7051 u52 52) u74 74),(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2735,Z4323,Z5226⟩⟩,⟨⟨⟨Z456,(R (R Z5371 u90 90) u124 124),Z456,Z456⟩,⟨Z1900,(R Z7703 u52 52),Z1900,Z1900⟩,Z3353,Z4853⟩,⟨⟨Z758,(R Z5579 u124 124),Z758,Z758⟩,Z2136,Z3663,(R Z4976 u120 120)⟩,⟨⟨(R u7 Z1137 7),(R Z5833 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2449 u112 112),Z3880,(R (R Z5112 u84 84) u120 120)⟩,⟨⟨(R u62 (R u30 Z1509 30) 62),(R (R Z7163 u44 44) u74 74),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u63 Z2827 63),Z4631,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5298,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z7479 u44 44),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R (R Z2902 u54 54) u64 64),(R Z4749 u124 124)⟩,⟨⟨(R (R Z598 u68 68) u74 74),(R (R Z5406 u90 90) u124 124),(R (R Z598 u68 68) u74 74),(R (R Z598 u68 68) u74 74)⟩,⟨(R u7 Z1990 7),Z7847,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425,(R Z4915 u84 84)⟩,⟨⟨Z882,Z5694,Z882,Z882⟩,Z2226,Z3739,(R Z5027 u124 124)⟩,⟨⟨Z1201,(R (R Z6835 u44 44) u68 68),Z1201,Z1201⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4145 u84 84),(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5324 u90 90) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1787,(R (R Z7559 u52 52) u82 82),Z1787,Z1787⟩,(R u63 (R u57 Z3019 57) 63),(R Z4782 u124 124)⟩,⟨⟨Z657,(R Z5451 u120 120),Z657,Z657⟩,(R u48 Z2038 48),Z3519,(R Z4937 u90 90)⟩,⟨⟨Z1023,(R Z5729 u120 120),Z1023,Z1023⟩,Z2306,Z3801,(R Z5058 u84 84)⟩,⟨⟨(R Z1365 u28 28),(R (R Z6978 u44 44) u70 70),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2660,(R Z4283 u90 90),(R Z5204 u90 90)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5357 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u98 Z1847 98),(R Z7596 u28 28),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u63 Z3231 63),Z4817⟩,⟨⟨(R u7 Z722 7),(R Z5503 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2083,Z3611,Z4961⟩,⟨⟨Z1082,(R Z5793 u120 120),Z1082,Z1082⟩,(R u63 (R u48 Z2404 48) 63),Z3837,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R u30 Z1450 30),(R (R Z7080 u52 52) u74 74),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R (R Z2743 u54 54) u61 61),Z4353,Z5231⟩⟩,⟨⟨⟨Z503,(R Z5378 u90 90),Z503,Z503⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7730 u52 52),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3372,Z4863⟩,⟨⟨(R u48 Z773 48),(R Z5661 u124 124),(R u48 Z773 48),(R u48 Z773 48)⟩,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z3675,Z4997⟩,⟨⟨(R u7 Z1146 7),(R Z5864 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u48 Z2463 48),Z3884,(R Z5129 u84 84)⟩,⟨⟨(R u62 (R u30 Z1520 30) 62),(R Z7192 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u63 Z2833 63),(R Z4681 u120 120),Z5264⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R Z5304 u120 120),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u98 Z1749 98),(R (R Z7491 u28 28) u82 82),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u57 Z2945 57),(R Z4758 u84 84)⟩,⟨⟨Z628,(R (R Z5412 u90 90) u120 120),Z628,Z628⟩,(R u7 Z1997 7),Z3443,(R Z4921 u90 90)⟩,⟨⟨Z938,(R Z5699 u120 120),Z938,Z938⟩,Z2238,Z3760,(R Z5033 u120 120)⟩,⟨⟨(R u96 Z1222 96),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z4191 u90 90),(R (R Z5187 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5330 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1799,(R (R Z7566 u52 52) u82 82),Z1799,Z1799⟩,(R u63 (R u57 Z3029 57) 63),(R Z4788 u90 90)⟩,⟨⟨(R u30 Z669 30),Z5456,(R u30 Z669 30),(R u30 Z669 30)⟩,(R u48 Z2045 48),Z3545,(R Z4942 u90 90)⟩,⟨⟨Z1053,(R Z5745 u124 124),Z1053,Z1053⟩,(R (R Z2319 u46 46) u61 61),Z3808,(R Z5063 u84 84)⟩,⟨⟨Z1377,(R (R (R Z6997 u28 28) u44 44) u70 70),Z1377,Z1377⟩,Z2695,(R Z4299 u90 90),Z5211⟩⟩,⟨⟨⟨(R u71 Z369 71),(R (R Z5361 u90 90) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1861,(R (R Z7628 u44 44) u52 52),Z1861,Z1861⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4822⟩,⟨⟨(R u71 Z736 71),Z5526,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u57 Z2095 57),Z3645,Z4967⟩,⟨⟨(R u30 Z1090 30),(R Z5811 u120 120),(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u63 Z2413 63),Z3860,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z1485,(R (R Z7114 u44 44) u74 74),Z1485,Z1485⟩,Z2761,(R Z4411 u120 120),Z5248⟩⟩,⟨⟨⟨(R (R Z540 u67 67) u73 73),(R Z5384 u90 90),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z7759 u28 28) u44 44),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,Z3378,Z4890⟩,⟨⟨(R u96 Z790 96),(R Z5669 u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,Z2200,Z3708,Z5002⟩,⟨⟨(R u71 Z1163 71),(R (R (R Z6746 u52 52) u68 68) u74 74),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z4051 u84 84),(R (R Z5136 u84 84) u124 124)⟩,⟨⟨(R u63 Z1572 63),(R (R Z7253 u28 28) u44 44),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u63 Z2839 63),(R Z4703 u124 124),Z5271⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5310 u120 120) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u98 (R u66 Z1753 66) 98),(R (R Z7508 u44 44) u82 82),(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,(R u121 Z2955 121),(R Z4764 u84 84)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5420,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u71 Z2013 71),Z3470,Z4927⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z5705 u120 120) u124 124),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,Z2277,Z3775,(R Z5044 u120 120)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z6879 u44 44) u52 52) u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2635 u52 52),Z4231,(R Z5194 u90 90)⟩⟩,⟨⟨⟨Z334,(R Z5335 u90 90),Z334,Z334⟩,⟨(R Z1816 u67 67),(R Z7586 u52 52),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u57 Z3034 57),(R Z4793 u90 90)⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),Z5469,(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110)⟩,Z2053,Z3564,(R Z4947 u90 90)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z5775,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2336,Z3826,(R Z5068 u84 84)⟩,⟨⟨Z1390,(R (R Z7029 u52 52) u70 70),Z1390,Z1390⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R Z4307 u90 90) u124 124),(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5367 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1893,(R (R Z7650 u28 28) u52 52),Z1893,Z1893⟩,Z3339,Z4843⟩,⟨⟨(R u71 Z745 71),Z5553,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u121 Z2112 121),Z3654,Z4971⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R Z5825 u120 120),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118)⟩,(R u63 Z2420 63),Z3864,(R (R Z5100 u84 84) u124 124)⟩,⟨⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z7135 u28 28) u52 52) u74 74),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2769 u118 118) u125 125),Z4535,Z5253⟩⟩,⟨⟨⟨Z547,(R Z5391 u90 90),Z547,Z547⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R Z7768 u28 28) u52 52),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,Z3386,(R Z4899 u124 124)⟩,⟨⟨(R Z806 u112 112),Z5676,(R Z806 u112 112),(R Z806 u112 112)⟩,(R Z2214 u44 44),Z3716,(R Z5009 u120 120)⟩,⟨⟨(R u71 Z1171 71),(R (R Z6791 u52 52) u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2515 57),Z4097,(R Z5144 u84 84)⟩,⟨⟨(R u96 Z1582 96),(R (R Z7288 u44 44) u52 52),(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2864,(R Z4733 u84 84),(R Z5275 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5288,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z1649 96),(R Z7421 u52 52),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2888,Z4745⟩,⟨⟨Z582,(R Z5403 u90 90),Z582,Z582⟩,⟨(R u7 Z1984 7),(R (R Z7838 u44 44) u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3417,(R Z4909 u84 84)⟩,⟨⟨Z875,(R Z5684 u120 120),Z875,Z875⟩,Z2222,Z3735,Z5017⟩,⟨⟨Z1183,(R (R Z6814 u44 44) u68 68),Z1183,Z1183⟩,(R (R Z2556 u81 81) u97 97),(R (R Z4125 u84 84) u90 90),(R (R Z5155 u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z5319 u90 90),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u98 (R u66 Z1758 66) 98),(R (R (R Z7527 u28 28) u44 44) u82 82),(R u98 (R u66 Z1758 66) 98),(R u98 (R u66 Z1758 66) 98)⟩,(R u121 Z2963 121),Z4772⟩,⟨⟨Z653,Z5448,Z653,Z653⟩,(R u71 Z2022 71),Z3510,Z4933⟩,⟨⟨Z982,(R Z5722 u120 120),Z982,Z982⟩,(R (R Z2293 u112 112) u124 124),Z3784,(R Z5052 u124 124)⟩,⟨⟨Z1341,(R (R (R Z6957 u52 52) u70 70) u82 82),Z1341,Z1341⟩,Z2652,(R Z4259 u90 90),(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5353 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R Z7593 u28 28) u44 44),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4814⟩,⟨⟨(R u7 Z716 7),(R Z5485 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2080 u112 112) u120 120),Z3608,Z4955⟩,⟨⟨(R u30 Z1078 30),Z5790,(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R (R Z2346 u110 110) u125 125),Z3831,(R (R Z5074 u84 84) u90 90)⟩,⟨⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z7058 u28 28) u74 74),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,Z2738,Z4325,Z5227⟩⟩,⟨⟨⟨Z459,(R Z5374 u90 90),Z459,Z459⟩,⟨Z1905,(R Z7723 u44 44),Z1905,Z1905⟩,Z3355,(R Z4856 u120 120)⟩,⟨⟨(R u48 Z762 48),(R (R Z5584 u120 120) u124 124),(R u48 Z762 48),(R u48 Z762 48)⟩,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z3670,(R Z4977 u124 124)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5835 u120 120) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2450 u112 112) u127 127),Z3881,(R (R Z5113 u84 84) u124 124)⟩,⟨⟨(R u62 (R u30 Z1510 30) 62),(R (R Z7165 u52 52) u74 74),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2828,Z4675,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5299,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z7481 u52 52),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨Z599,(R Z5408 u90 90),Z599,Z599⟩,⟨(R u7 Z1992 7),(R Z7848 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427,(R Z4917 u84 84)⟩,⟨⟨(R Z889 u2 2),(R Z5695 u120 120),(R Z889 u2 2),(R Z889 u2 2)⟩,Z2228,Z3756,Z5030⟩,⟨⟨(R Z1203 u32 32),(R (R Z6837 u52 52) u68 68),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z4147 u84 84),(R Z5179 u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5325 u90 90) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1788,(R (R (R Z7562 u44 44) u52 52) u82 82),Z1788,Z1788⟩,(R u57 Z3020 57),(R Z4784 u90 90)⟩,⟨⟨Z663,(R Z5452 u124 124),Z663,Z663⟩,(R u48 Z2041 48),Z3521,(R Z4938 u90 90)⟩,⟨⟨Z1044,Z5739,Z1044,Z1044⟩,Z2310,Z3803,(R Z5059 u84 84)⟩,⟨⟨Z1369,(R (R Z6980 u52 52) u70 70),Z1369,Z1369⟩,Z2661,(R Z4289 u90 90),(R (R Z5205 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5358 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1852,(R Z7603 u52 52),Z1852,Z1852⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4818⟩,⟨⟨(R u7 Z723 7),(R (R Z5506 u120 120) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u57 Z2086 57),Z3613,Z4962⟩,⟨⟨(R u30 Z1084 30),(R Z5794 u124 124),(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R u63 (R u48 Z2407 48) 63),Z3854,(R (R Z5079 u84 84) u90 90)⟩,⟨⟨Z1458,(R (R (R Z7091 u44 44) u74 74) u82 82),Z1458,Z1458⟩,(R (R Z2744 u54 54) u61 61),Z4355,(R Z5232 u120 120)⟩⟩,⟨⟨⟨Z514,(R (R Z5379 u90 90) u120 120),Z514,Z514⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7737 u28 28) u44 44),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3373,(R Z4865 u120 120)⟩,⟨⟨(R u48 Z776 48),Z5666,(R u48 Z776 48),(R u48 Z776 48)⟩,(R u98 Z2164 98),Z3677,Z4998⟩,⟨⟨(R u7 Z1149 7),(R (R Z5866 u120 120) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z3885,(R Z5130 u84 84)⟩,⟨⟨Z1553,(R Z7200 u52 52),Z1553,Z1553⟩,(R u63 Z2834 63),(R Z4683 u120 120),(R Z5265 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z5305 u124 124),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u98 Z1750 98),(R Z7496 u82 82),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u57 Z2946 57),(R Z4759 u84 84)⟩,⟨⟨Z629,(R (R Z5413 u90 90) u124 124),Z629,Z629⟩,(R u71 Z2007 71),Z3445,Z4922⟩,⟨⟨Z940,(R Z5700 u124 124),Z940,Z940⟩,Z2239,Z3761,(R Z5034 u124 124)⟩,⟨⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2613,Z4199,(R (R Z5188 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5331 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7568 u28 28),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4789 u90 90)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5460,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R u48 Z2047 48),Z3546,(R Z4943 u90 90)⟩,⟨⟨Z1058,(R (R Z5750 u120 120) u124 124),Z1058,Z1058⟩,(R (R Z2320 u46 46) u61 61),Z3823,(R Z5064 u84 84)⟩,⟨⟨Z1379,(R (R (R Z6999 u28 28) u52 52) u70 70),Z1379,Z1379⟩,(R (R Z2713 u120 120) u124 124),(R (R Z4301 u90 90) u120 120),Z5214⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5363 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1871,(R Z7630 u52 52),Z1871,Z1871⟩,Z3328,(R Z4823 u120 120)⟩,⟨⟨(R u71 Z739 71),(R Z5529 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u57 Z2097 57),Z3647,Z4968⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z5812 u124 124),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,(R u63 Z2415 63),Z3861,(R (R (R Z5085 u84 84) u90 90) u120 120)⟩,⟨⟨Z1487,(R (R Z7124 u44 44) u74 74),Z1487,Z1487⟩,Z2764,Z4477,Z5249⟩⟩,⟨⟨⟨(R (R Z541 u67 67) u73 73),(R Z5386 u90 90),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R (R Z1946 u34 34) u46 46),(R (R Z7761 u28 28) u52 52),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,Z3382,(R Z4891 u120 120)⟩,⟨⟨(R u96 Z796 96),Z5672,(R u96 Z796 96),(R u96 Z796 96)⟩,Z2207,Z3710,Z5006⟩,⟨⟨(R u71 Z1165 71),(R (R Z6754 u28 28) u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2507,Z4055,(R Z5138 u84 84)⟩,⟨⟨(R Z1574 u32 32),(R (R Z7255 u28 28) u52 52),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u63 Z2840 63),(R Z4711 u120 120),Z5272⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5313 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u98 (R u66 Z1754 66) 98),(R (R Z7510 u52 52) u82 82),(R u98 (R u66 Z1754 66) 98),(R u98 (R u66 Z1754 66) 98)⟩,(R u121 Z2956 121),(R (R Z4765 u84 84) u120 120)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5421,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u71 Z2016 71),Z3471,Z4928⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5711,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2283,Z3776,(R Z5045 u124 124)⟩,⟨⟨(R u121 Z1274 121),(R (R (R Z6891 u28 28) u70 70) u74 74),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2642,Z4239,(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5336 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1818,(R Z7588 u28 28),Z1818,Z1818⟩,(R u121 Z3058 121),(R Z4794 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5470 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2057,Z3568,(R Z4948 u90 90)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z5776 u120 120),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,Z2339,Z3827,(R Z5069 u84 84)⟩,⟨⟨Z1391,(R (R (R Z7032 u44 44) u52 52) u70 70),Z1391,Z1391⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),Z4313,Z5223⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5368 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1894,(R (R Z7683 u44 44) u52 52),Z1894,Z1894⟩,Z3341,Z4845⟩,⟨⟨(R u71 Z746 71),Z5560,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u121 Z2115 121),Z3656,Z4973⟩,⟨⟨Z1129,Z5828,Z1129,Z1129⟩,Z2438,Z3866,(R Z5103 u84 84)⟩,⟨⟨(R (R Z1497 u94 94) u125 125),(R (R Z7141 u44 44) u74 74),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2770 u118 118) u125 125),Z4539,Z5254⟩⟩,⟨⟨⟨Z548,(R Z5392 u90 90),Z548,Z548⟩,⟨(R u98 Z1951 98),(R (R Z7792 u44 44) u52 52),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3388,(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5677 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2217,Z3718,(R Z5010 u124 124)⟩,⟨⟨(R u71 Z1172 71),(R (R (R Z6796 u28 28) u68 68) u82 82),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2518 57),Z4099,(R (R Z5145 u84 84) u120 120)⟩,⟨⟨(R u96 Z1585 96),(R Z7297 u28 28),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2872 u120 120) u127 127),Z4734,Z5277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5289 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z7444 u28 28),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4746⟩,⟨⟨(R (R Z593 u68 68) u74 74),(R Z5404 u90 90),(R (R Z593 u68 68) u74 74),(R (R Z593 u68 68) u74 74)⟩,⟨(R u7 Z1986 7),(R (R Z7844 u44 44) u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3422,(R Z4910 u84 84)⟩,⟨⟨Z877,(R Z5685 u124 124),Z877,Z877⟩,Z2223,Z3737,(R Z5018 u120 120)⟩,⟨⟨Z1189,(R (R Z6816 u52 52) u68 68),Z1189,Z1189⟩,Z2560,(R (R Z4127 u84 84) u90 90),(R Z5159 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5321 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z7528 u28 28) u82 82),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4774⟩,⟨⟨Z654,Z5449,Z654,Z654⟩,(R u71 Z2023 71),Z3512,(R Z4934 u120 120)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5723 u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R (R Z2294 u112 112) u124 124),Z3787,(R (R Z5054 u120 120) u124 124)⟩,⟨⟨Z1358,(R (R Z6961 u28 28) u70 70),Z1358,Z1358⟩,Z2657,(R Z4271 u90 90),(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5354 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u98 Z1845 98),(R Z7594 u28 28),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4815⟩,⟨⟨(R u7 Z719 7),(R Z5496 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2081 u112 112) u120 120),Z3609,Z4956⟩,⟨⟨Z1079,Z5791,Z1079,Z1079⟩,Z2401,Z3833,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨Z1447,(R (R Z7072 u28 28) u74 74),Z1447,Z1447⟩,(R (R Z2740 u54 54) u61 61),Z4337,Z5229⟩⟩,⟨⟨⟨(R Z461 u2 2),(R Z5376 u90 90),(R Z461 u2 2),(R Z461 u2 2)⟩,⟨Z1911,(R Z7725 u52 52),Z1911,Z1911⟩,Z3357,(R Z4857 u124 124)⟩,⟨⟨(R u48 Z765 48),Z5655,(R u48 Z765 48),(R u48 Z765 48)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3672,Z4991⟩,⟨⟨(R u7 Z1143 7),(R Z5855 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2451 u112 112) u127 127),Z3882,(R Z5127 u84 84)⟩,⟨⟨(R u62 (R u30 Z1518 30) 62),(R (R Z7167 u44 44) u74 74),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2829,Z4677,Z5260⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z5300 u120 120),Z161,Z161⟩,⟨(R u1 Z1672 1),(R (R Z7484 u44 44) u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2939 57),(R Z4754 u84 84)⟩,⟨⟨Z620,(R (R Z5409 u90 90) u120 120),Z620,Z620⟩,⟨(R u7 Z1995 7),(R (R Z7851 u44 44) u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3430,(R (R Z4918 u84 84) u120 120)⟩,⟨⟨Z917,(R Z5696 u124 124),Z917,Z917⟩,Z2233,Z3758,Z5031⟩,⟨⟨Z1205,(R (R Z6839 u28 28) u68 68),Z1205,Z1205⟩,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z4165 u84 84),(R (R Z5181 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5328 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1790,(R (R Z7564 u52 52) u82 82),Z1790,Z1790⟩,(R u57 Z3021 57),(R Z4785 u90 90)⟩,⟨⟨(R u30 Z664 30),Z5454,(R u30 Z664 30),(R u30 Z664 30)⟩,Z2042,Z3522,(R Z4940 u90 90)⟩,⟨⟨Z1046,(R Z5740 u120 120),Z1046,Z1046⟩,(R (R Z2316 u46 46) u61 61),Z3805,(R Z5061 u84 84)⟩,⟨⟨Z1372,(R (R Z6988 u44 44) u70 70),Z1372,Z1372⟩,Z2663,(R Z4291 u90 90),(R (R Z5206 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5359 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u98 Z1855 98),(R Z7623 u44 44),(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4820⟩,⟨⟨(R u7 Z725 7),Z5522,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u57 Z2089 57),Z3642,(R Z4963 u120 120)⟩,⟨⟨(R u30 Z1087 30),(R Z5804 u120 120),(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u63 (R u48 Z2409 48) 63),Z3858,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R Z1473 u61 61),(R (R (R Z7093 u52 52) u74 74) u82 82),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2757,Z4379,(R Z5233 u124 124)⟩⟩,⟨⟨⟨Z515,(R (R Z5380 u90 90) u124 124),Z515,Z515⟩,⟨Z1924,(R (R Z7739 u28 28) u52 52),Z1924,Z1924⟩,Z3375,(R Z4866 u124 124)⟩,⟨⟨(R Z779 u32 32),Z5667,(R Z779 u32 32),(R Z779 u32 32)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3696,(R Z4999 u120 120)⟩,⟨⟨(R u71 Z1158 71),(R (R Z5869 u120 120) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z3985 u90 90),(R Z5134 u84 84)⟩,⟨⟨(R u63 Z1566 63),(R (R Z7205 u28 28) u82 82),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u63 Z2836 63),Z4695,(R Z5266 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5307 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u98 (R u66 Z1751 66) 98),(R (R Z7497 u44 44) u82 82),(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,(R u57 Z2947 57),(R Z4760 u84 84)⟩,⟨⟨Z635,(R (R (R Z5415 u90 90) u120 120) u124 124),Z635,Z635⟩,(R u71 Z2010 71),Z3446,Z4923⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z5702 u120 120),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,Z2270,Z3762,Z5042⟩,⟨⟨Z1235,(R (R Z6874 u44 44) u68 68),Z1235,Z1235⟩,Z2632,Z4221,(R (R (R Z5190 u84 84) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5332 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7578 u28 28),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4790 u90 90)⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),(R Z5461 u120 120),(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,(R u48 Z2048 48),Z3547,(R Z4944 u90 90)⟩,⟨⟨Z1064,(R Z5759 u124 124),Z1064,Z1064⟩,Z2332,Z3824,(R Z5065 u84 84)⟩,⟨⟨Z1388,(R (R Z7007 u52 52) u70 70),Z1388,Z1388⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z4303 u90 90) u120 120),Z5216⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u70 70),(R Z5364 u90 90),(R (R Z386 u68 68) u70 70),(R (R Z386 u68 68) u70 70)⟩,⟨Z1874,(R Z7639 u44 44),Z1874,Z1874⟩,Z3335,(R Z4824 u124 124)⟩,⟨⟨(R u71 Z740 71),(R Z5530 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u57 Z2100 57),Z3651,Z4969⟩,⟨⟨(R (R (R Z1126 u70 70) u94 94) u118 118),Z5823,(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R (R Z1126 u70 70) u94 94) u118 118)⟩,(R u63 Z2417 63),Z3862,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨Z1490,(R (R Z7128 u28 28) u74 74),Z1490,Z1490⟩,(R (R Z2766 u118 118) u125 125),Z4479,Z5250⟩⟩,⟨⟨⟨(R (R Z545 u67 67) u73 73),(R (R Z5387 u90 90) u120 120),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z7764 u28 28) u44 44) u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3384,(R Z4892 u124 124)⟩,⟨⟨(R u96 Z798 96),Z5674,(R u96 Z798 96),(R u96 Z798 96)⟩,(R Z2210 u44 44),Z3712,Z5007⟩,⟨⟨(R u71 Z1167 71),(R (R Z6762 u52 52) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2509 57),(R Z4059 u90 90),(R Z5140 u84 84)⟩,⟨⟨(R u96 Z1580 96),(R Z7283 u44 44),(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2848,(R Z4713 u124 124),Z5273⟩⟩⟩,⟨⟨⟨⟨Z263,(R Z5315 u90 90),Z263,Z263⟩,⟨(R u98 Z1755 98),(R (R Z7512 u28 28) u82 82),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u121 Z2957 121),(R (R Z4766 u84 84) u124 124)⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z5427,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,(R u71 Z2018 71),Z3491,Z4929⟩,⟨⟨Z971,Z5713,Z971,Z971⟩,(R (R Z2289 u112 112) u124 124),Z3778,(R Z5048 u120 120)⟩,⟨⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R Z6922 u28 28) u70 70),(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,Z2645,(R Z4241 u120 120),(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5337 u90 90) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1825,(R Z7590 u28 28),Z1825,Z1825⟩,(R u121 Z3059 121),(R Z4795 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5478 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2069,Z3572,(R (R Z4949 u90 90) u120 120)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z5781 u124 124),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R (R Z2342 u110 110) u125 125),Z3828,(R (R Z5070 u84 84) u120 120)⟩,⟨⟨Z1392,(R (R Z7043 u28 28) u74 74),Z1392,Z1392⟩,Z2719,Z4315,Z5224⟩⟩,⟨⟨⟨Z452,(R Z5369 u90 90),Z452,Z452⟩,⟨Z1897,(R (R Z7693 u28 28) u44 44),Z1897,Z1897⟩,Z3351,(R Z4846 u120 120)⟩,⟨⟨(R u71 Z749 71),Z5572,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u121 Z2121 121),Z3658,Z4974⟩,⟨⟨(R u7 Z1132 7),(R Z5830 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2440,Z3868,(R Z5104 u84 84)⟩,⟨⟨(R (R Z1498 u94 94) u125 125),(R (R Z7154 u44 44) u74 74),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2825,(R Z4543 u120 120),(R Z5255 u120 120)⟩⟩,⟨⟨⟨Z551,(R Z5393 u90 90),Z551,Z551⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),(R Z7827 u44 44),(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,Z3390,(R Z4904 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5678 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2219,Z3719,Z5013⟩,⟨⟨(R u71 Z1174 71),(R (R (R Z6802 u44 44) u68 68) u82 82),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2535 121),Z4105,(R Z5151 u84 84)⟩,⟨⟨(R u96 Z1640 96),(R Z7322 u28 28),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R (R Z2873 u120 120) u127 127),(R Z4735 u90 90),Z5279⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19021 ok19021)
