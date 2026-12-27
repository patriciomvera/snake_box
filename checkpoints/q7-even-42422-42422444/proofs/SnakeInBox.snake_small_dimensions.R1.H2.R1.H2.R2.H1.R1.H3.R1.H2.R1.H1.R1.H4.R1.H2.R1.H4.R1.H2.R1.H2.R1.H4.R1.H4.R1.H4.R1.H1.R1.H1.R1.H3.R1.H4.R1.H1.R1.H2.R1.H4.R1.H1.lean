import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s30562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 936849888971980842) (lf 57349)) (node (lf 15100813457) (lf 1026940568519524363) (lf 15100813457) (lf 15100813457)) (node (lf 106115557171377) (lf 1117019159478976570) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564909264) (lf 936830091722391560) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 32438613270563) (lf 1080949679992553500) (lf 32438613270563) (lf 32438613270563)) (node (lf 5973286921) (lf 8634112164368642523208) (lf 5973286921) (lf 5973286921)) (node (lf 1630363545429098570) (lf 93463186325512) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013723795) (lf 1026915282369413164) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 8412724198492798189612) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101206729) (lf 9150639026026098540640) (lf 15101206729) (lf 15101206729)) (node (lf 2007267) (lf 693631313126834188) (lf 2007267) (lf 2007267))) (node (node (lf 981871590588432522) (lf 131950724382778) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076653868811560468630) (lf 981884780365168694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 134702523793446) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 765694404723032086) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597573) (lf 3522871) (lf 107764488126532) (lf 1597573)) (node (lf 15235113123) (lf 1080987064931844192) (lf 15235113123) (lf 15235113123)) (node (lf 5570617411) (lf 1080969471202066496) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 999881586956746760) (lf 15504007331) (lf 15504007331))) (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 1026906483659014172) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509461699) (lf 1117012562409111636) (lf 129206509461699) (lf 129206509461699)) (node (lf 1941739) (lf 12348604424) (lf 1941739) (lf 1941739))) (node (node (lf 12147925125) (lf 1026919680415924276) (lf 12147925125) (lf 12147925125)) (node (lf 8855301943827497320592) (lf 1008905279020417076) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698602707) (lf 134701180551176) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 765688907164893196) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386137229) (lf 1116998269764829248) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581241) (lf 1035927976699134006) (lf 1581241) (lf 1581241)) (node (lf 999919527894007962) (lf 1103492971191943216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 747682205236772890) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1071978764487606342) (lf 1409392645)) (node (lf 15369281669) (lf 1080990363735162982) (lf 15369281669) (lf 15369281669)) (node (lf 13490495621) (lf 9150620994035402981440) (lf 13490495621) (lf 13490495621)) (node (lf 6913024071) (lf 882793492458504200) (lf 6913024071) (lf 6913024071))) (node (node (lf 1695879) (lf 117656804573195) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 9150593952646429409308) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756332327052) (lf 8412697199984778100822) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175194343) (lf 114354578571272) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782210711) (lf 981884783385329718) (lf 118209782210711) (lf 118209782210711)) (node (lf 169328347742228) (lf 8855337974269622157364) (lf 169328347742228) (lf 169328347742228)) (node (lf 47834326425623) (lf 1103472078054785036) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161176) (lf 6272586620770541846548) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375858207) (lf 1117002668079775816) (lf 6375858207) (lf 6375858207)) (node (lf 12684992669) (lf 8855464076158700388406) (lf 12684992669) (lf 12684992669)) (node (lf 15101321435) (lf 134704133701702) (lf 15101321435) (lf 15101321435)) (node (lf 3178773) (lf 101165807747104) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1237127) (lf 3359063) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 8264952078723155656732) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 9150548940839411433544) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584145509) (lf 999889283538255880) (lf 7584145509) (lf 7584145509))) (node (node (lf 10805715085) (lf 1026906486007955484) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 7896107278036934131756) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 6272559594774731063308) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118759605141654) (lf 9060384826) (lf 118759605141654) (lf 118759605141654)) (node (lf 101717107957927) (lf 9150566944242804670516) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 134700241305622) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248805055) (lf 7969759133148945661972) (lf 17248805055) (lf 17248805055))) (node (node (lf 10625612834976808796176) (lf 136347495596043) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819292319) (lf 125351037141050) (lf 12819292319) (lf 12819292319)) (node (lf 6510338129) (lf 855760899175186440) (lf 6510338129) (lf 6510338129)) (node (lf 3244321) (lf 765703200816054310) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548869) (lf 3244337) (lf 882798990151155754) (lf 548869)) (node (lf 1335331) (lf 1035947770391609434) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 8043681241621995257920) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 720658405899026440) (lf 1859683) (lf 1859683))) (node (node (lf 9887652997286160605194) (lf 3391851) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 90067113590792198824411146) (lf 8486367050803601473564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14497218761) (lf 9150639012831959007304) (lf 14497218761) (lf 14497218761)) (node (lf 131407546245323) (lf 999892582073188360) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7748434236364146507923) (lf 1116987274648551468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 8855464070661142249516) (lf 12953460911) (lf 12953460911)) (node (lf 15101206673) (lf 9150621013826612281444) (lf 15101206673) (lf 15101206673)) (node (lf 2023635) (lf 828750301761896460) (lf 2023635) (lf 2023635))) (node (node (lf 2214830107) (lf 105562176651328) (lf 2214830107) (lf 2214830107)) (node (lf 12953526455) (lf 8855301946572114755638) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867454570696) (lf 1103492970520854566) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162371) (lf 936831191234428950) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3473723) (lf 122058139484230) (lf 1204363)) (node (lf 55528894341157) (lf 1035953267681312868) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 8265123235300205346880) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 747682203089190920) (lf 1876069) (lf 1876069))) (node (node (lf 647215) (lf 3252619) (lf 647215) (lf 647215)) (node (lf 1351106279510458404) (lf 1116978477548601372) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027415693) (lf 1080987063388209236) (lf 14027415693) (lf 14027415693)) (node (lf 16175177901) (lf 122058139484168) (lf 16175177901) (lf 16175177901))) (node (node (lf 47832447049751) (lf 1080962874132037643) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 7379562419573154644020) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 16443179016) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 792710504929165324) (lf 2040055) (lf 2040055))) (node (node (lf 846763051944411276) (lf 963880280480464968) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 34638576115739) (lf 8486466144289054965814) (lf 34638576115739) (lf 34638576115739)) (node (lf 794709) (lf 134702926594110) (lf 794709) (lf 794709)) (node (lf 3293449) (lf 101165405093914) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 30239724199971) (lf 1117021359777448042) (lf 30239724199971) (lf 30239724199971)) (node (lf 47833655337027) (lf 981894675970031688) (lf 47833655337027) (lf 47833655337027)) (node (lf 7986798663) (lf 972865486348091400) (lf 7986798663) (lf 7986798663))) (node (node (lf 7600842271574581133446) (lf 85771235573788) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 8855473069064303984668) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376005711) (lf 8412724221582542372950) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994831) (lf 936859778536783880) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14563860629) (lf 1026920779659116598) (lf 14563860629) (lf 14563860629)) (node (lf 103915996881045) (lf 1026919677798547508) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 134702523580428) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445854497302812229816) (lf 693635711173345300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14966595743) (lf 119856096297044) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211759) (lf 9150666024534118629430) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025162911) (lf 1103500669518282826) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 936836688792567840) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205138888510980100) (lf 3277145) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 7379517370382741323804) (lf 11879637157) (lf 11879637157)) (node (lf 5973286983) (lf 8634058121173113978952) (lf 5973286983) (lf 5973286983)) (node (lf 7584145481) (lf 101166210138120) (lf 7584145481) (lf 7584145481))) (node (node (lf 14027071633) (lf 1035913685531148316) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 8486403088396713525292) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 8855473103149164445786) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419117745) (lf 7231790286609372577804) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738724379) (lf 119852807700491) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669479) (lf 8855446060660679245876) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882121) (lf 1103473178908606496) (lf 66526426882121) (lf 66526426882121)) (node (lf 16040845503) (lf 855765297758978068) (lf 16040845503) (lf 16040845503))) (node (node (lf 10805829789) (lf 1008923973335646294) (lf 10805829789) (lf 10805829789)) (node (lf 1441187619047604256) (lf 1080981565829988410) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510288929) (lf 936825693675814920) (lf 6510288929) (lf 6510288929)) (node (lf 3227941) (lf 936849888703545382) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 8781559999676346351658) (lf 286739)) (node (lf 3422871587) (lf 1117012563684425818) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545776) (lf 8855337980866691924032) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459523) (lf 792716001010696200) (lf 7181459523) (lf 7181459523))) (node (node (lf 10537279629) (lf 3244399) (lf 10537279629) (lf 10537279629)) (node (lf 129204227498147) (lf 8043681221830785957916) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175328513094792527882) (lf 1026938369496236116) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 129207851638955) (lf 882802288551657480) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801122309) (lf 864790088797028363) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 9150666019036560490540) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353681) (lf 8855491124144743727206) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 7453205258689818394636) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397525) (lf 1026926277217255488) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622839) (lf 8265042165009354391606) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 1103512761730449446) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 7010483408616565243930) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3309887) (lf 936856480001867844) (lf 1597587)) (node (lf 15369281699) (lf 1080989263955099748) (lf 15369281699) (lf 15369281699)) (node (lf 1017928978064244931) (lf 8486511185782886891584) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130307497681093) (lf 855768595756695560) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 8412697168098940895260) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513093) (lf 1080989262411497556) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 909831583300042760) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279781031942) (lf 100064618299446) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 8855301945472603127860) (lf 12148170899) (lf 12148170899)) (node (lf 5973385237) (lf 134703730999304) (lf 5973385237) (lf 5973385237)) (node (lf 2023655) (lf 101164465569804) (lf 2023655) (lf 2023655))) (node (node (lf 2214846487) (lf 1008916277022687304) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 8486484158687564480566) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 134704134553680) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 882790194058133530) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 774704903452196892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 1053952271081701448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 792723697592205320) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473613) (lf 85770967351324) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 7379508371979579588652) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8855464093750886432854) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 999913472794427400) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416458901) (lf 1080963975187660854) (lf 12416458901) (lf 12416458901)) (node (lf 9002857884217955877012) (lf 1116991671688134708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568621101266) (lf 1103500665357533196) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105581) (lf 6272613642368306118676) (lf 2105581) (lf 2105581))) (node (node (lf 12819095703) (lf 125351037141003) (lf 12819095703) (lf 12819095703)) (node (lf 11732417495893935505438) (lf 981894675969933370) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070935) (lf 675616911396012040) (lf 14967070935) (lf 14967070935)) (node (lf 3326231) (lf 7453250307880231714852) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106507) (lf 3277151) (lf 106507) (lf 106507)) (node (lf 101166882275492) (lf 8412535038512355262492) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436416069) (lf 8486511190180933402696) (lf 5436416069) (lf 5436416069)) (node (lf 8121000009) (lf 909818389160312840) (lf 8121000009) (lf 8121000009))) (node (node (lf 1543675923) (lf 1116978478823964700) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 1008900880974118956) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 8486529217773582450784) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445818464107209818288) (lf 7969660049559096819724) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 87421711769747) (lf 125351036928011) (lf 87421711769747) (lf 87421711769747)) (node (lf 135802505322663) (lf 9150611980239078457396) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 1103478676735262756) (lf 66526963769417) (lf 66526963769417)) (node (lf 140753462083774) (lf 936830091722801172) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 15100813471) (lf 1035945568885194763) (lf 15100813471) (lf 15100813471)) (node (lf 106115691421881) (lf 1026943867054456890) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345490649) (lf 675621309442588680) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260711) (lf 909818389160575014) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 7453340386469849055280) (lf 1106053)) (node (lf 12013838499) (lf 1026943869671735392) (lf 12013838499) (lf 12013838499)) (node (lf 9445602263833815416992) (lf 1008911876090396736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789635) (lf 82468069883912) (lf 15369789635) (lf 15369789635))) (node (node (lf 11611119757) (lf 3408241) (lf 11611119757) (lf 11611119757)) (node (lf 1053937981860438154) (lf 8855337961075482624028) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772278987) (lf 1008926169741606996) (lf 15772278987) (lf 15772278987)) (node (lf 1062978719843958954) (lf 972874282441244680) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12147925139) (lf 98961684070411) (lf 12147925139) (lf 12147925139)) (node (lf 12953460881) (lf 8486322028001467220020) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 134699569741832) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 828753600296828940) (lf 2007221) (lf 2007221))) (node (node (lf 103914386186389) (lf 1035933474257109003) (lf 103914386186389) (lf 103914386186389)) (node (lf 136902151184565) (lf 9150485880549023481910) (lf 136902151184565) (lf 136902151184565)) (node (lf 122060489244874) (lf 1103496269324222506) (lf 122060489244874) (lf 122060489244874)) (node (lf 3449251) (lf 7969714100451206758426) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3440961) (lf 972888576092618822) (lf 872488965)) (node (lf 11611185285) (lf 1117018061242564708) (lf 11611185285) (lf 11611185285)) (node (lf 13490495683) (lf 8486529200181396406336) (lf 13490495683) (lf 13490495683)) (node (lf 1099004218327990436) (lf 747685501624123400) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433739) (lf 3416479) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 8412724189696705167388) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756332376260) (lf 1117019159478976596) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507192090855) (lf 909834881834975240) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12282224791) (lf 900819990360948790) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 8265042163909842763828) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 134706147213320) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 909804095509413900) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112411) (lf 1053952273028038728) (lf 4228112411) (lf 4228112411)) (node (lf 12953559213) (lf 8486511180285328752694) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756454942) (lf 134702925660222) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244303) (lf 828753601639006240) (lf 3244303) (lf 3244303)))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 8855211860285916020764) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 8265105225299742343240) (lf 1646665) (lf 1646665)) (node (lf 130857387704486) (lf 90164651393032) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 5435957257) (lf 981870489734168604) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 900814488306401324) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 9150666042126304673878) (lf 14027448523) (lf 14027448523)) (node (lf 7584211025) (lf 5682263784414951669772) (lf 7584211025) (lf 7584211025))) (node (node (lf 101165808402580) (lf 105557411708939) (lf 101165808402580) (lf 101165808402580)) (node (lf 34638307581975) (lf 8412697181293080428596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621101206) (lf 134702523645972) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1941693) (lf 720657308937617428) (lf 1941693) (lf 1941693))) (node (node (lf 1318945) (lf 126453166162004) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 1080973869248479290) (lf 12953575607) (lf 12953575607)) (node (lf 14967038159) (lf 747674506507681800) (lf 14967038159) (lf 14967038159)) (node (lf 3277083) (lf 7969786163542802956324) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155211) (lf 3391845) (lf 1155211) (lf 1155211)) (node (lf 12349472934) (lf 85767544586268) (lf 12349472934) (lf 12349472934)) (node (lf 4899512329) (lf 8486529204579442917448) (lf 4899512329) (lf 4899512329)) (node (lf 1621361844068073544) (lf 1071947978161569800) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 10403094675) (lf 94561892663307) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1116987273641623596) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 8634112177562782056544) (lf 15101206735) (lf 15101206735)) (node (lf 974899) (lf 6272586616372495335436) (lf 974899) (lf 974899))) (node (node (lf 711654513434574986) (lf 126453166161978) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9076653869361651925158) (lf 8855491096656953032756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 1103496268921569316) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105569) (lf 693636810684973078) (lf 2105569) (lf 2105569))) (node (node (lf 106113677893777) (lf 1117010364661170262) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389089) (lf 1035953265466703930) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490593) (lf 101165002031112) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244331) (lf 7969786166841337839658) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3522861) (lf 972878685991010346) (lf 90117)) (node (lf 15101075617) (lf 1026940571136852058) (lf 15101075617) (lf 15101075617)) (node (lf 106115557171361) (lf 1117024657037197370) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564909216) (lf 972858889278226440) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 864776895999770652) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013061) (lf 8855473093253559795784) (lf 119311039013061) (lf 119311039013061)) (node (lf 1630363545429098538) (lf 909820588183601160) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161207443) (lf 1035922481624170540) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 8855446056262632734764) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16174948553) (lf 9150666047623862812768) (lf 16174948553) (lf 16174948553)) (node (lf 2007251) (lf 7453178237092054122508) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 136348770959418) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 1008906378532044854) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272265) (lf 1103486373450989606) (lf 15101272265) (lf 15101272265)) (node (lf 17248952545) (lf 7010555464011580047382) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204359) (lf 3359035) (lf 111063023042630) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1080987065200279648) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644359235) (lf 1116998268757901376) (lf 6644359235) (lf 6644359235)) (node (lf 15772442819) (lf 1071939182068416520) (lf 15772442819) (lf 15772442819))) (node (node (lf 253963) (lf 3424627) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 1035913683047972892) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 1026943867054456916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 111063023042568) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626117) (lf 1035926879670681652) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 1026919677798334516) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 134701314785288) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 7969759128750899150860) (lf 7986798679) (lf 7986798679))) (node (node (lf 720662262378037388) (lf 1116998270033264704) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711688377) (lf 1080963973643927606) (lf 16711688377) (lf 16711688377)) (node (lf 794715) (lf 1103496269726875696) (lf 794715) (lf 794715)) (node (lf 3211529) (lf 765696603746287642) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 1117019160485757030) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571875973) (lf 8855491103254022799424) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024039) (lf 87965628104712) (lf 6913024039) (lf 6913024039))) (node (node (lf 1433759) (lf 123154362793995) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 8486529180390187106332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 8486484176279750525014) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 118753161953288) (lf 16175194319) (lf 16175194319))) (node (node (lf 7896026205551422750854) (lf 981884783653765174) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996995733) (lf 9150485879449511854132) (lf 103915996995733) (lf 103915996995733)) (node (lf 65427317907527) (lf 1103473177566429196) (lf 65427317907527) (lf 65427317907527)) (node (lf 141303956054201) (lf 828747003763834900) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805829787) (lf 117656804573268) (lf 10805829787) (lf 10805829787)) (node (lf 864795044384964764) (lf 9150611981338590085174) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123710025195679) (lf 134704670638150) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195157) (lf 909828290536620064) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 3408215) (lf 1368199) (lf 1368199)) (node (lf 15503646887) (lf 8486313007608072929308) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 8265123239698251857992) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121016421) (lf 1071946878649925640) (lf 8121016421) (lf 8121016421))) (node (node (lf 11879456909) (lf 1026906486276390940) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 8043681230626878980140) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 8486529214475047567450) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363537) (lf 6493920523659648335884) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118759605141652) (lf 5637619723) (lf 118759605141652) (lf 118759605141652)) (node (lf 105015777091751) (lf 8412724202890844700724) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 1103469879971020826) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577847519) (lf 792714902975676436) (lf 16577847519) (lf 16577847519))) (node (node (lf 10625756950164884652048) (lf 136348770959444) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 864796144030826654) (lf 126450682986554) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338081) (lf 882782497342062600) (lf 6510338081) (lf 6510338081)) (node (lf 3277089) (lf 882806693175001126) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155659) (lf 3260721) (lf 8781532978078582079530) (lf 155659)) (node (lf 2617548835) (lf 1080983766396960858) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695649) (lf 8265042170506912530496) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 738672804676943880) (lf 6913040483) (lf 6913040483))) (node (node (lf 9887652997285959254020) (lf 3441003) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 90068884478223274941366282) (lf 8855301932278463594524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118761216090308) (lf 9150666034429723279432) (lf 118761216090308) (lf 118761216090308)) (node (lf 131407411962059) (lf 1071950177184858120) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 9150611975841031946284) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 8855491123045232099428) (lf 16174948497) (lf 16174948497)) (node (lf 2023603) (lf 7010483400919983849484) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 105562445086784) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526455) (lf 900819986669961270) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 1103496269055787046) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 972859988790263830) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3522875) (lf 972891881070067792) (lf 1335435)) (node (lf 10773348923200854310916) (lf 1035953265466703883) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 8412697187890150195264) (lf 15235326147) (lf 15235326147)) (node (lf 6778806309) (lf 765696601867108360) (lf 6778806309) (lf 6778806309))) (node (node (lf 81605370723245044590002182) (lf 3375481) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458380) (lf 8043744272225569259548) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15906463941) (lf 1117015860944044116) (lf 15906463941) (lf 15906463941)) (node (lf 1941733) (lf 130854232637448) (lf 1941733) (lf 1941733))) (node (node (lf 10256632915856606773254) (lf 1080962875944468532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691405347) (lf 864790090139303988) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 134702925594632) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 7969786150348663422988) (lf 16712130791) (lf 16712130791))) (node (node (lf 846764701413179532) (lf 981894678989979720) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 34638576050203) (lf 8855401025763917086774) (lf 34638576050203) (lf 34638576050203)) (node (lf 794653) (lf 134703329247300) (lf 794653) (lf 794653)) (node (lf 3326217) (lf 909828290133966874) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 56628540137507) (lf 1117024657037197319) (lf 56628540137507) (lf 56628540137507)) (node (lf 47834058006599) (lf 1008916274136907848) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 999887084514967560) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 864776899690758172) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 9150620974244193681436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747535) (lf 8486511197877514797142) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 972888576092618760) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12416458903) (lf 1026920777309929483) (lf 12416458903) (lf 12416458903)) (node (lf 9002857885867424759972) (lf 1035926877187506228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 134699570216972) (lf 135804653084887) (lf 135804653084887)) (node (lf 1121531563521802424) (lf 7453178241490100633620) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671579287) (lf 123154362794068) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211743) (lf 900825483422728250) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321423) (lf 1103500669920936016) (lf 15101321423) (lf 15101321423)) (node (lf 3227927) (lf 972865486348402720) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1188989884648439812) (lf 3473755) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416508069) (lf 819740899725983772) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 8855419050058031251528) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121016393) (lf 855775192826560520) (lf 8121016393) (lf 8121016393))) (node (node (lf 14027202705) (lf 1080949681536499740) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 8855337969871575646252) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 9150621008329054142554) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731837136) (lf 666609715362562060) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85231410240267290920763402) (lf 119856096297018) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 9150593965840568942644) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 134700912394272) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753999085790) (lf 7969849205141493235732) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 106113677910173) (lf 1008923973604081750) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028272) (lf 1008926169741606970) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510223393) (lf 972854491231649800) (lf 6510223393) (lf 6510223393)) (node (lf 3162407) (lf 972878685722574886) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 882806693846089776) (lf 548883)) (node (lf 6644097059) (lf 1026943867054456839) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933595545760) (lf 9150485886046581620800) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181459491) (lf 101165136265224) (lf 7181459491) (lf 7181459491))) (node (node (lf 11611021453) (lf 3260783) (lf 11611021453) (lf 11611021453)) (node (lf 129204361715875) (lf 8265042150715703230492) (lf 129204361715875) (lf 129204361715875)) (node (lf 99740291233317385788735498) (lf 1035945568885194836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690250) (lf 96761721257992) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10182836931262867980292) (lf 900818890580885556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686381) (lf 7379517383576880857140) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906933904) (lf 9150639029324633423974) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1108019663920054450) (lf 7010501415318493364236) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88521223397517) (lf 1026926274868150283) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622839) (lf 8412616117599299239990) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287405265141786) (lf 1103478677137915946) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260675) (lf 7231844337501482516506) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3350935) (lf 972885277557702724) (lf 1597603)) (node (lf 125905692565667) (lf 1080989262411497483) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 8634085138372831739968) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 84667093172232) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433745) (lf 3539321) (lf 1433745) (lf 1433745)) (node (lf 103915728511147) (lf 8486484144393913319452) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027366541) (lf 1117018059967332436) (lf 14027366541) (lf 14027366541)) (node (lf 62129856929895) (lf 936853181466918920) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10671546515) (lf 100064886734902) (lf 10671546515) (lf 10671546515)) (node (lf 12282388643) (lf 900818887158333492) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 134704133701640) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023639) (lf 972878683977744396) (lf 2023639) (lf 2023639))) (node (node (lf 4228128799) (lf 1026930675263766600) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814563866) (lf 8855419040162426601526) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690001999) (lf 134704671424600) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260685) (lf 909811792090808346) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 8043555121041219354652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 1080973869248577608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941351) (lf 101166075904008) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957261) (lf 85767544340491) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 8412526040109193527340) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 9150611998930776129622) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 999917870841004040) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563942549) (lf 1080963973643681803) (lf 14563942549) (lf 14563942549)) (node (lf 9002857885867424645268) (lf 8043744285419708792884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917878962176150) (lf 1103512759985618956) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105533) (lf 828750302298767380) (lf 2105533) (lf 2105533))) (node (node (lf 14966579351) (lf 125353654517844) (lf 14966579351) (lf 14966579351)) (node (lf 11732417495893667069982) (lf 1008916274136809530) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245099679) (lf 693631310173929480) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162395) (lf 7969759141945038684196) (lf 3162395) (lf 3162395)))) (node (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 101166882275492) (lf 8486322014807327686684) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120437257) (lf 8634085142770878251080) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121098313) (lf 936839987327189000) (lf 8121098313) (lf 8121098313))) (node (node (lf 1812111379) (lf 810742500255236140) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1026915279752036396) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298454544) (lf 8634103170363527299168) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153054011731607728) (lf 8191020978444014092300) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120407194837147) (lf 125353654517818) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322647) (lf 8634112153373526245428) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900403601495457864) (lf 1103486373316771876) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 135255903944894) (lf 972858889278636052) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10805813393) (lf 1080981567373705302) (lf 10805813393) (lf 10805813393)) (node (lf 106115691421873) (lf 1035951066443415610) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025179297) (lf 693635708220506120) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 972868784883286054) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 882802288686039088) (lf 1138821)) (node (lf 15235063971) (lf 1035951068658057312) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 1026926274868314176) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 909809593067159560) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1053936882281627786) (lf 9150485866255372320796) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698504387) (lf 1026940568519524436) (lf 14698504387) (lf 14698504387)) (node (lf 1071985919098699946) (lf 999895880608120840) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 99516339626131) (lf 981883683873701940) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 8855256909476329340980) (lf 16174817457) (lf 16174817457)) (node (lf 6107619411) (lf 134700106678280) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 747674508655378444) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186381) (lf 1035933476740448320) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515701) (lf 981884780365381686) (lf 1515701) (lf 1515701)) (node (lf 122060489244826) (lf 1103500667370799146) (lf 122060489244826) (lf 122060489244826)) (node (lf 3482023) (lf 828752501724708890) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 972891874627551302) (lf 1409359877)) (node (lf 15369347237) (lf 1053968763756265483) (lf 15369347237) (lf 15369347237)) (node (lf 125907571876035) (lf 8855464081656258527296) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 792721498568917000) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695883) (lf 3383707) (lf 1695883) (lf 1695883)) (node (lf 103915460059277) (lf 8486511165991677591580) (lf 103915460059277) (lf 103915460059277)) (node (lf 114362766885004) (lf 1080992560946430036) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175194347) (lf 936856480001851400) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429708439) (lf 100064618512438) (lf 14429708439) (lf 14429708439)) (node (lf 169328347856932) (lf 8412616116499787612212) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232775720983) (lf 1103463281961631756) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 972854491232124940) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375596059) (lf 1080973870792310856) (lf 6375596059) (lf 6375596059)) (node (lf 12953559197) (lf 8855446061760190873654) (lf 12953559197) (lf 12953559197)) (node (lf 12913148743045081579550) (lf 1103500668712976446) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260687) (lf 765699902281170976) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 7379508363183486566428) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 8412679177889687191624) (lf 44535120453701) (lf 44535120453701)) (node (lf 135255434215590) (lf 909817289648668680) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 3288604689) (lf 981870490002604060) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 864785692092792876) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 8412724223781565628506) (lf 14966989007) (lf 14966989007)) (node (lf 7584210993) (lf 5903624713299868942348) (lf 7584210993) (lf 7584210993))) (node (node (lf 118757994446996) (lf 105562444922938) (lf 118757994446996) (lf 118757994446996)) (node (lf 11437512784544503578662) (lf 8486484157588052852788) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553951382) (lf 134700107087892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753864851644) (lf 7453205263087864905748) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 53330676293663) (lf 131950455947348) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 1117002666804314170) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 765688905285599240) (lf 14967038111) (lf 14967038111)) (node (lf 3326235) (lf 855785095276511268) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1269899) (lf 3424613) (lf 1269899) (lf 1269899)) (node (lf 12349472932) (lf 981870486714007580) (lf 12349472932) (lf 12349472932)) (node (lf 5973352521) (lf 8634103157169387765832) (lf 5973352521) (lf 5973352521)) (node (lf 1621361844068057160) (lf 792726996127137800) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 12013707411) (lf 94567328596012) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 8855401020266358947884) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174948559) (lf 8855473106447699329120) (lf 16174948559) (lf 16174948559)) (node (lf 811059) (lf 828747003226963980) (lf 811059) (lf 811059))) (node (node (lf 8043492070650799079562) (lf 128651921014842) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925142) (lf 9150639001836842729524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 1103500666968145956) (lf 15101272279) (lf 15101272279)) (node (lf 2105537) (lf 738672806958759958) (lf 2105537) (lf 2105537))) (node (node (lf 123705863938193) (lf 1008926172358901850) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691323553) (lf 1080989262411497530) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345441489) (lf 882786895388639240) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375405) (lf 8781442906086034505770) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 855777392386883626) (lf 155653)) (node (lf 123708011454609) (lf 1035947770123173978) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557105825) (lf 900825484228100160) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564843680) (lf 999880487445102600) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9887580933094851559428) (lf 3342697) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 58827831894059) (lf 8043645193033766928412) (lf 58827831894059) (lf 58827831894059)) (node (lf 13960290500) (lf 9150620998433449492552) (lf 13960290500) (lf 13960290500)) (node (lf 1630363545428901930) (lf 936842186350477320) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013756563) (lf 1080958476085461003) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 9150593961442522431532) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 8634112179761805312100) (lf 14027399313) (lf 14027399313)) (node (lf 2007219) (lf 7969687071156861091852) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236565) (lf 900825487650652224) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639157) (lf 1080963973643714614) (lf 12416639157) (lf 12416639157)) (node (lf 16711950553) (lf 1103489671985922086) (lf 16711950553) (lf 16711950553)) (node (lf 17248952513) (lf 101165136658454) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335431) (lf 3391803) (lf 114361557975110) (lf 1335431)) (node (lf 1351717) (lf 1117015861950873696) (lf 1351717) (lf 1351717)) (node (lf 6644392003) (lf 8043744292016778559552) (lf 6644392003) (lf 6644392003)) (node (lf 15772442787) (lf 720660604922314760) (lf 15772442787) (lf 15772442787))) (node (node (lf 385055) (lf 3506547) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 1053928081825890332) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415749) (lf 1035951066443415636) (lf 14027415749) (lf 14027415749)) (node (lf 16175177957) (lf 114361557975048) (lf 16175177957) (lf 16175177957))) (node (node (lf 810733704834072708) (lf 1053941277911760948) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 1035926877187293236) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 134701583253512) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 8781415867995595816972) (lf 7986798647) (lf 7986798647))) (node (node (lf 846764701413228692) (lf 109960223162440) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16711688377) (lf 1116992771199762486) (lf 16711688377) (lf 16711688377)) (node (lf 745557) (lf 1103500667773452336) (lf 745557) (lf 745557)) (node (lf 3227913) (lf 7010555466210603302938) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1117019159478976523) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543813) (lf 9150666030031676768320) (lf 15369543813) (lf 15369543813)) (node (lf 7449927751) (lf 909815090625380360) (lf 7449927751) (lf 7449927751))) (node (node (lf 1695903) (lf 126452897726475) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 8855464061865049227292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465227) (lf 8855419057754612645974) (lf 5436465227) (lf 5436465227)) (node (lf 16175194287) (lf 122052099489800) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805764245) (lf 1008906381149601846) (lf 10805764245) (lf 10805764245)) (node (lf 99517816152213) (lf 981883680853753908) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 1103475376589717516) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315284696) (lf 7010456383720266088468) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805829783) (lf 117657073008724) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 8855473083357955145782) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 134706147213382) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227925) (lf 972878685319921696) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188959098322862084) (lf 3490135) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127005875298467) (lf 8633886960198017777692) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416071) (lf 8412697192288196706376) (lf 5436416071) (lf 5436416071)) (node (lf 6913040457) (lf 765703198936973320) (lf 6913040457) (lf 6913040457))) (node (node (lf 14026940557) (lf 1035913685262712860) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 8265042159511796252716) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 8855464095949909688410) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 828743704692031500) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 9328820282) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 8486511179185817124916) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 134702523695130) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577847487) (lf 101165002440724) (lf 16577847487) (lf 16577847487))) (node (node (lf 87046201075363972919820304) (lf 981902375571374166) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581121) (lf 131948912214074) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 76970511663112) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178789) (lf 101166210400294) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 972870983906541610) (lf 286731)) (node (lf 2885984291) (lf 1080983766665396314) (lf 2885984291) (lf 2885984291)) (node (lf 141300197630113) (lf 8412616123096857378880) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 747680004065902600) (lf 7181475939) (lf 7181475939))) (node (node (lf 9731940485) (lf 3457387) (lf 9731940485) (lf 9731940485)) (node (lf 90068884532267569981440010) (lf 900805693018800156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 981902372551442516) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 101166881308680) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801122323) (lf 819754091852234763) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607919) (lf 8855473077860397006892) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353737) (lf 9150639028225121796196) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859795) (lf 7231844329804901122060) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 981890281211904064) (lf 18143888187405) (lf 18143888187405)) (node (lf 136902151184567) (lf 7896107283534492270646) (lf 136902151184567) (lf 136902151184567)) (node (lf 6107521051) (lf 1103500667102363686) (lf 6107521051) (lf 6107521051)) (node (lf 3195139) (lf 6272613645666841002010) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3244351) (lf 972881979022819390) (lf 1597579)) (node (lf 11611185315) (lf 1035953267949748324) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 9150566950839874437184) (lf 14161633475) (lf 14161633475)) (node (lf 6778560549) (lf 792718200033984520) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187979) (lf 3408249) (lf 1187979) (lf 1187979)) (node (lf 1351104630041640972) (lf 8855401011470265925660) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13624713357) (lf 1035953265466703956) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 882809985133166600) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777031044682629126) (lf 1116991672695062580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282405043) (lf 8265006135112823734324) (lf 12282405043) (lf 12282405043)) (node (lf 5704933397) (lf 134703328296968) (lf 5704933397) (lf 5704933397)) (node (lf 16712130775) (lf 855785093665898508) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302559) (lf 981894679258415176) (lf 1302559) (lf 1302559)) (node (lf 32439015923739) (lf 8265123229802647207990) (lf 32439015923739) (lf 32439015923739)) (node (lf 696349) (lf 16443179078) (lf 696349) (lf 696349)) (node (lf 3178765) (lf 972878684917268506) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 1117024658043895920) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1026930672914825288) (lf 56630687899719) (lf 56630687899719)) (node (lf 56631493189671) (lf 747687700647411720) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1140957193) (lf 900805696441352220) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 8855491083462813499420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 8855446079352376918102) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 999910174259494920) (lf 16040943823) (lf 16040943823))) (node (node (lf 14563942551) (lf 1035927978913873974) (lf 14563942551) (lf 14563942551)) (node (lf 9002857885867424759956) (lf 1053941275965423668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1103492968776024076) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153058410180837560) (lf 7969687075554907602964) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12819095707) (lf 123154631229524) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148527) (lf 1080969471201902650) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321375) (lf 1103512765085892696) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 747687702794911780) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188989885118226438) (lf 3539291) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416589991) (lf 8043600157037493141532) (lf 12416589991) (lf 12416589991)) (node (lf 4899528713) (lf 9150566955237920948296) (lf 4899528713) (lf 4899528713)) (node (lf 8121098341) (lf 882796790993436680) (lf 8121098341) (lf 8121098341))) (node (node (lf 936845490254913676) (lf 1080949681804935196) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11745452199) (lf 9150485875051465343020) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 9150639022727563657306) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153054011731837104) (lf 7453151215494289850380) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85232590831888008332066826) (lf 123154631229498) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 100617327796375) (lf 8486529193584326639668) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 1103500666699710496) (lf 66526963769429) (lf 66526963769429)) (node (lf 140753999085758) (lf 882786895523250196) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 123705863954589) (lf 1026938371845161046) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926223028256) (lf 1026940568519524410) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332287299617) (lf 999876089398525960) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 999900283486847014) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3424565) (lf 101166881488944) (lf 548899)) (node (lf 11208532131) (lf 1026943869403299936) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595480224) (lf 963875879145603136) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504023779) (lf 855766396733407240) (lf 15504023779) (lf 15504023779))) (node (node (lf 10537246853) (lf 3285391) (lf 10537246853) (lf 10537246853)) (node (lf 783720904639398026) (lf 8412616103305648078876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198019) (lf 1080981565829988436) (lf 13893198019) (lf 13893198019)) (node (lf 1071986469458690218) (lf 909823886718533640) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10182981046450943836164) (lf 900818890849321012) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 819754093865517108) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 7453223273088327909388) (lf 2040053) (lf 2040053))) (node (node (lf 103914654638235) (lf 1026926277485690944) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 8486403093894271664182) (lf 12953526453) (lf 12953526453)) (node (lf 122610245001371) (lf 134702523826218) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 720660607472500762) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 1071964470836248644) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 1080989264223535204) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 8855446067257749012544) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260036) (lf 909811792090447880) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 8855419025868775440412) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906513037) (lf 1053968763756265556) (lf 15906513037) (lf 15906513037)) (node (lf 110620845065368920025317422) (lf 972881979022753800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282159251) (lf 864791188308672523) (lf 12282159251) (lf 12282159251)) (node (lf 12282388627) (lf 7896107282434980642868) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 134704670638088) (lf 5704818709) (lf 5704818709)) (node (lf 2023607) (lf 7969849200743446724620) (lf 2023607) (lf 2023607))) (node (node (lf 6375612447) (lf 1026930675532202056) (lf 6375612447) (lf 6375612447)) (node (lf 1414162721943142426) (lf 9150566945342316298294) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690001951) (lf 134705074077790) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162383) (lf 936833390257684506) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 8264916049926136627228) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 1117002666804412488) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135255904018658) (lf 855774093314916360) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 2214731785) (lf 85771235786780) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 8486313016404165951532) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 8855473100950141190230) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 1071975465952673800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14564139157) (lf 1080963975456096310) (lf 14564139157) (lf 14564139157)) (node (lf 1499191) (lf 8412679166894570913844) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1103473178103300116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007277) (lf 7010483405318030360596) (lf 2007277) (lf 2007277))) (node (node (lf 14966841503) (lf 126452897726548) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 1026930672914726970) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070927) (lf 720652908340805640) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 7010555471708161441828) (lf 3195163) (lf 3195163)))) (node (node (node (lf 352267) (lf 3342687) (lf 352267) (lf 352267)) (node (lf 11812520100) (lf 8855256896282189807644) (lf 11812520100) (lf 11812520100)) (node (lf 5973286981) (lf 8855446071655795523656) (lf 5973286981) (lf 5973286981)) (node (lf 1621357445350457416) (lf 972868784883023880) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1812127763) (lf 819749699509993516) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 1035922479140995116) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078722576) (lf 8855464099248444571744) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1153054011597390000) (lf 8781316788803793485836) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120407060603027) (lf 126452897726522) (lf 120407060603027) (lf 120407060603027)) (node (lf 135801968320663) (lf 8855473082258443518004) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900407449987481672) (lf 134701180829732) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2105593) (lf 999880487445512212) (lf 2105593) (lf 2105593))) (node (node (lf 12953329821) (lf 1080981567642140758) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421857) (lf 1080987063388209210) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345490641) (lf 720657306387382280) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326247) (lf 1071947978161831974) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 972874282441424944) (lf 1204357)) (node (lf 11476983971) (lf 1035951066443415563) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 1035933474257272896) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 936831191234035720) (lf 15772475619) (lf 15772475619))) (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 1053937981793255562) (lf 981870486714220572) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772246211) (lf 1035947767908483156) (lf 15772246211) (lf 15772246211)) (node (lf 16175177963) (lf 1071953475719790600) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537312389) (lf 981883680853491723) (lf 10537312389) (lf 10537312389)) (node (lf 16174686353) (lf 900818886352912436) (lf 16174686353) (lf 16174686353)) (node (lf 5839151171) (lf 134700240912392) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 7453232280287582666764) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223348365) (lf 1080969472745799744) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 1008906378532257846) (lf 16711622837) (lf 16711622837)) (node (lf 122060489179290) (lf 134702523875376) (lf 122060489179290) (lf 122060489179290)) (node (lf 3547567) (lf 738675005982015514) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 999917870841004102) (lf 2483101701)) (node (lf 12148056197) (lf 1053968765970890854) (lf 12148056197) (lf 12148056197)) (node (lf 15369543875) (lf 9150611986836148224064) (lf 15369543875) (lf 15369543875)) (node (lf 1099008066820014244) (lf 101165807435784) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1302663) (lf 9328607239) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 8634085118581622439964) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756332376204) (lf 1117021358502264916) (lf 129756332376204) (lf 129756332376204)) (node (lf 132507192090831) (lf 972885277557686280) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14429905047) (lf 100064886947894) (lf 14429905047) (lf 14429905047)) (node (lf 169328347856916) (lf 8486403092794760036404) (lf 169328347856916) (lf 169328347856916)) (node (lf 48934106488855) (lf 1103466580496564236) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 1071933684510670860) (lf 2039929) (lf 2039929))) (node (node (lf 4228112407) (lf 1080973871060746312) (lf 4228112407) (lf 4228112407)) (node (lf 12685058221) (lf 9150593966940080570422) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195735) (lf 134703328313412) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293455) (lf 855785095008075808) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3244369) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 810733700471226396) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964805) (lf 8486466154184659615816) (lf 48933166964805) (lf 48933166964805)) (node (lf 135255904018598) (lf 936838887815544840) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 5436088337) (lf 1008892087498440732) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 8855301941074556616748) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 8486511200076538052698) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 6051198665889813790732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972878685320429716) (lf 109960223064122) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11437512784544503578646) (lf 8634058110177997701172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1103496267847827476) (lf 1777753) (lf 1777753)) (node (lf 17248936159) (lf 8781370836397368541204) (lf 17248936159) (lf 17248936159))) (node (node (lf 53328528777233) (lf 131950724382804) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953575583) (lf 119852807913530) (lf 12953575583) (lf 12953575583)) (node (lf 8265145767599913156766) (lf 792710503452475400) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178785) (lf 972867685371658276) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1400971) (lf 3457381) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 1008892084880883740) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 8855464086054305038408) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 101166478606344) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 864785695783780396) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 8265123224305089069100) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 9150621011627589025888) (lf 123709085573321) (lf 123709085573321)) (node (lf 1666396739890462770) (lf 7010456379322219577356) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 981871590655615114) (lf 131950455947322) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9076626847213796245654) (lf 9150666023434607001652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 1103503965503078436) (lf 14564384969) (lf 14564384969)) (node (lf 17249018097) (lf 828753600967917590) (lf 17249018097) (lf 17249018097))) (node (node (lf 123708011454621) (lf 1008926172627337306) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744817) (lf 1117018059967332410) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709622460577) (lf 81368558239752) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391789) (lf 855785095679164458) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 7453340383171314171946) (lf 286725)) (node (lf 8265006124671624773776) (lf 1035947767908483083) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288670369) (lf 7896107289032050409536) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214162190496) (lf 693636807732150280) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 9887652990688889487364) (lf 3359083) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 58827831861283) (lf 8265006121918684200988) (lf 58827831861283) (lf 58827831861283)) (node (lf 14497161412) (lf 8855491107652069310536) (lf 14497161412) (lf 14497161412)) (node (lf 1630361895557480490) (lf 972870983906312200) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161240211) (lf 1080958477897957420) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 8486529189186280128556) (lf 106114751783085) (lf 106114751783085)) (node (lf 16175079633) (lf 8855473108646722584676) (lf 16175079633) (lf 16175079633)) (node (lf 2023651) (lf 6272613637970259607564) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 900825487919087680) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 864791189650931766) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 134701315047462) (lf 16711885001) (lf 16711885001)) (node (lf 17248821441) (lf 882787995034877974) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597575) (lf 3440955) (lf 118759604551750) (lf 1597575)) (node (lf 29140078338053) (lf 1117015862219309152) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624713411) (lf 8855401031261475225664) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 738675003700232200) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647199) (lf 3539315) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 1080949679992766492) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513099) (lf 1053965465221333076) (lf 15906513099) (lf 15906513099)) (node (lf 1974509) (lf 118759604551688) (lf 1974509) (lf 1974509))) (node (node (lf 1237015) (lf 1053941278180196404) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 1080962874132086836) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 134701985955848) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 7010555458514021908492) (lf 7986667575) (lf 7986667575))) (node (node (lf 846764701413228684) (lf 109960491597896) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2039993) (lf 8043744286519220420662) (lf 2039993) (lf 2039993)) (node (lf 745501) (lf 1103512762401538096) (lf 745501) (lf 745501)) (node (lf 3260681) (lf 855785094605422618) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1117019160754192486) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 963880277192114248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 936836688792256520) (lf 7449927719) (lf 7449927719))) (node (node (lf 1695919) (lf 819740903416971292) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 9150611967044938924060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465223) (lf 9150566962934502342742) (lf 5436465223) (lf 5436465223)) (node (lf 16040943847) (lf 130849266253832) (lf 16040943847) (lf 16040943847))) (node (node (lf 12416376981) (lf 1008906381418037302) (lf 12416376981) (lf 12416376981)) (node (lf 103916265447573) (lf 1008905279020630068) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 1103478675124649996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284664) (lf 7231817312605183361044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12819112095) (lf 119855827861588) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 9150620988537844842550) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321431) (lf 1103496271471706186) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 882793492593016864) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740205138888510980100) (lf 3539287) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 8855247889082935050268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 8486484168583169130568) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121098343) (lf 792724797103849480) (lf 8121098343) (lf 8121098343))) (node (node (lf 11879587985) (lf 1035913683047514123) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 8412616112101741101100) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 9150612001129799385178) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057660081) (lf 7010429357724455305228) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50029859676187) (lf 119855827861562) (lf 50029859676187) (lf 50029859676187)) (node (lf 101717107859607) (lf 8634085131775761973300) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 134700509741082) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577716415) (lf 972878684514615316) (lf 16577716415) (lf 16577716415))) (node (node (lf 10625756967207516225552) (lf 981902375839809622) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356162593) (lf 136347495596090) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 909804095508938760) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 909828290939273254) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3326257) (lf 1071950177185087530) (lf 548875)) (node (lf 2886000675) (lf 1117012562409111563) (lf 2886000675) (lf 2886000675)) (node (lf 7121298999747529801888) (lf 8486403099391829803072) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181492323) (lf 765694402843820040) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293082253) (lf 3539307) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 7896107269240841109532) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175256455500754599946) (lf 1008923970718318676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411765419) (lf 855780690384781320) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801187861) (lf 98965375107124) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 9150620983040286703660) (lf 12953460909) (lf 12953460909)) (node (lf 123709085524113) (lf 9150666049822886068324) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859763) (lf 720652910891106316) (lf 1859763) (lf 1859763))) (node (node (lf 1946329101) (lf 1008911878976176192) (lf 1946329101) (lf 1946329101)) (node (lf 1515703) (lf 8043681236124437119030) (lf 1515703) (lf 1515703)) (node (lf 52232909840411) (lf 1103503965637296166) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 828750302701420570) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3277119) (lf 909834881834991684) (lf 1335443)) (node (lf 12148056227) (lf 1053967666190827620) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 8412724209487914467392) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 101165404733448) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (node (lf 1351106279510409228) (lf 8265123215508996046876) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15906463885) (lf 1053967664244621396) (lf 15906463885) (lf 15906463885)) (node (lf 1941677) (lf 104458302767112) (lf 1941677) (lf 1941677))) (node (node (lf 10256777044239291965446) (lf 1116991672963498036) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12148170915) (lf 8486367063997741006900) (lf 12148170915) (lf 12148170915)) (node (lf 5973385285) (lf 16442245128) (lf 5973385285) (lf 5973385285)) (node (lf 16712130743) (lf 882806691430170636) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846491) (lf 1008916276754251848) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 8412697182392592056374) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 134703731900490) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 7969849208440028119066) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 1117024658312331376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 1035937872303784008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 765702099425329160) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 900805696709787676) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 9150593984532266614870) (lf 6375989323) (lf 6375989323)) (node (lf 16040943791) (lf 972891874627551240) (lf 16040943791) (lf 16040943791))) (node (node (lf 14564139159) (lf 1035927979182309430) (lf 14564139159) (lf 14564139159)) (node (lf 9002839869819446395028) (lf 1080962874132299828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 1103496267310956556) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105589) (lf 8781343814799604269076) (lf 2105589) (lf 2105589))) (node (node (lf 14966579355) (lf 125353386082388) (lf 14966579355) (lf 14966579355)) (node (lf 34638576148511) (lf 109956800512058) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245099727) (lf 666609712007053320) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293463) (lf 7010528450110397169700) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138699) (lf 3211615) (lf 1138699) (lf 1138699)) (node (lf 12416589989) (lf 8264961085922410414108) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852101) (lf 8412724213885960978504) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584129097) (lf 91264163037192) (lf 7584129097) (lf 7584129097))) (node (node (lf 1204243) (lf 1116978478555529244) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 981879282807242796) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 9150666044325327929434) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1085498367919390896) (lf 7674512144379207122956) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590957989897410068490) (lf 125353386082362) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 8855464075059188760628) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 1103475378200330276) (lf 66526426865737) (lf 66526426865737)) (node (lf 140753998954686) (lf 909808493555925012) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 12953329823) (lf 1035945571099918422) (lf 12953329823) (lf 12953329823)) (node (lf 175926222913568) (lf 1117012562409111610) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179345) (lf 1071933684510195720) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 882796791127900198) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 855780690921766960) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1026943867054456843) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933327044768) (lf 981890277923520576) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15772459235) (lf 882787994900283400) (lf 15772459235) (lf 15772459235))) (node (node (lf 11610988677) (lf 3309935) (lf 11610988677) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 8486403079600620503068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698537163) (lf 1117010363385823316) (lf 14698537163) (lf 14698537163)) (node (lf 1071986469458493610) (lf 936845484885409800) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10537312403) (lf 98965106884660) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607917) (lf 8264961099116549947444) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 9150666053121420951658) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 7969732107153134878732) (lf 2007269) (lf 2007269))) (node (node (lf 86322065875085) (lf 1035933476472012864) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 8855337975369133785142) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 134701583482922) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 7453205266386399789082) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3408193) (lf 7969930296323065118788) (lf 1089541)) (node (lf 12148121765) (lf 1117018060974129252) (lf 12148121765) (lf 12148121765)) (node (lf 11953940559313576148996) (lf 9150593972437638709312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099008066820260004) (lf 972862187813158920) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1302667) (lf 3219847) (lf 1302667) (lf 1302667)) (node (lf 103915460059301) (lf 9150566931048665137180) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906414733) (lf 1080990361923141716) (lf 15906414733) (lf 15906414733)) (node (lf 13503516619794991923246) (lf 107756837699592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429642899) (lf 900819990092513334) (lf 14429642899) (lf 14429642899)) (node (lf 819754100241744018) (lf 8043681235024925491252) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761367) (lf 134705073340424) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 882782497476739084) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595991) (lf 1035937874518523976) (lf 2080595991) (lf 2080595991)) (node (lf 12953559221) (lf 8412724203990356328502) (lf 12953559221) (lf 12953559221)) (node (lf 105784551419033653416149022) (lf 134706147819630) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211535) (lf 972862187813519386) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3293515) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 8486276978811053899804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 8043744296414825070664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 882795691481792520) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473609) (lf 963856091224653852) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 8855247897879028072492) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 8855491115348650704982) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 5534689831825006821388) (lf 1974385) (lf 1974385))) (node (node (lf 14564139169) (lf 1116992772475125814) (lf 14564139169) (lf 14564139169)) (node (lf 30239992635415) (lf 8265123228703135580212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068054) (lf 1103478675661520916) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2007229) (lf 7231844334202947633172) (lf 2007229) (lf 2007229))) (node (node (lf 8191210140627843104918) (lf 126450682986507) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 1035937872303685690) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070879) (lf 738667307118723080) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 7453277329477995986980) (lf 3244315) (lf 3244315)))) (node (node (node (lf 614411) (lf 3514795) (lf 614411) (lf 614411)) (node (lf 12349391012) (lf 900805692213379100) (lf 12349391012) (lf 12349391012)) (node (lf 48933166948361) (lf 9150593976835685220424) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621361843396968520) (lf 999890383049900040) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 10134659219) (lf 94567060160556) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 1080958476085788716) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 9150612004428334268512) (lf 14027448521) (lf 14027448521)) (node (lf 974947) (lf 675616914617319436) (lf 974947) (lf 974947))) (node (node (lf 120407194820755) (lf 126450682773515) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010591510958326464662) (lf 9150620987438333214772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 1103492970386636836) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105585) (lf 1071938082557181972) (lf 2105585) (lf 2105585))) (node (node (lf 15100813469) (lf 1117010364392734806) (lf 15100813469) (lf 15100813469)) (node (lf 106115691389105) (lf 1117015860944044090) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025113761) (lf 747678904554258440) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 7010555475006696325162) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 972881985465417790) (lf 1335429)) (node (lf 12013887651) (lf 1035951068926492768) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 1053947873035190336) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 972859988789870600) (lf 15504007363) (lf 15504007363))) (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 1008892084881096732) (lf 1417261) (lf 1417261)) (node (lf 15772377291) (lf 1080983764853276756) (lf 15772377291) (lf 15772377291)) (node (lf 15906726117) (lf 107764488110088) (lf 15906726117) (lf 15906726117))) (node (node (lf 12147990677) (lf 1008905281637974068) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607889) (lf 98961684119604) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107586579) (lf 134700912082952) (lf 6107586579) (lf 6107586579)) (node (lf 8121147479) (lf 7010528436916257636364) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638221) (lf 1080969473014235200) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 1026920777310175286) (lf 16711622837) (lf 16711622837)) (node (lf 120410617757850) (lf 134701986136112) (lf 120410617757850) (lf 120410617757850)) (node (lf 3383707) (lf 828753601236353050) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1071975465952673862) (lf 4630585349)) (node (lf 15369412773) (lf 1080990363466727526) (lf 15369412773) (lf 15369412773)) (node (lf 15369576645) (lf 8855473088855513284672) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 855771894291628040) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 9328820231) (lf 1433735) (lf 1433735)) (node (lf 103915728511117) (lf 8855446047466539712540) (lf 103915728511117) (lf 103915728511117)) (node (lf 129755929673868) (lf 1117024657037197396) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507192090799) (lf 111055641034760) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 963870384875814966) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387137825643986964) (lf 8633977045384704884788) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470535) (lf 1103469879031496716) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147481) (lf 675621312663830548) (lf 8121147481) (lf 8121147481))) (node (node (lf 6375596055) (lf 1117002667811340360) (lf 6375596055) (lf 6375596055)) (node (lf 12685058205) (lf 8486529194683838267446) (lf 12685058205) (lf 12685058205)) (node (lf 123710025195727) (lf 1103500669115629636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 882806692772347936) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 8043591149838238384156) (lf 12282355879) (lf 12282355879)) (node (lf 4899528773) (lf 8855401035659521736776) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720846502) (lf 972867685371379720) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5436219409) (lf 1008892087766876188) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 900814489111822380) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 8855446081551400173658) (lf 14966972619) (lf 14966972619)) (node (lf 7583965233) (lf 6124985642184786214924) (lf 7583965233) (lf 7583965233))) (node (node (lf 118759605059732) (lf 109960491499578) (lf 118759605059732) (lf 118759605059732)) (node (lf 11437512780695877238806) (lf 8855419039062914973748) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348821) (lf 134702523662358) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248936127) (lf 747678906701889556) (lf 17248936127) (lf 17248936127))) (node (node (lf 53330676293661) (lf 136348502523988) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292335) (lf 123151745450042) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 101164465094664) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 828755801064947750) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1663115) (lf 3539301) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 1035913683047759900) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436416009) (lf 9150611991234194735176) (lf 5436416009) (lf 5436416009)) (node (lf 61030076604459) (lf 855777391849848840) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403111059) (lf 94567060373548) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 9150566939844758159404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178595529) (lf 8855491120846208843872) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023669) (lf 7231817308207136849932) (lf 2023669) (lf 2023669))) (node (node (lf 981870491076804746) (lf 131948912001035) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9076653869361651826838) (lf 100061195747382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 1103512761596231716) (lf 16711885015) (lf 16711885015)) (node (lf 17249018081) (lf 747680006213517334) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953329809) (lf 1026940570868416602) (lf 12953329809) (lf 12953329809)) (node (lf 141300197744801) (lf 1080990361923141690) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345375905) (lf 909808493555515400) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440941) (lf 101166478835754) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p30562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ee38b863a869b1c641a643538e320d4a1a5c71906951d1e38a87468e971c543a547498e2a1d220bdc07b02f505e603d817882ff01ec0bf504580c641128bdc4b50eb545e63bc875aa2ef0bdc88851238d561d6a032d12300c945d63118034a2e70ab48b8c8171003227440050fd81ae43f27adc7830de93c467888187030a3bb2788cf1103163d6a8b7c2d501b60f9c17f50538f0e0ee4829511d837201741ac911ca0eb17dc83a516d80b201928b5c5fd0a2545a635d90e78eee1dc2418d0e7082f21cc418440f882e1d4c2074859906621623e9c8b50fa5459e078812aa0b301ec0e791608fef1fdc14647bb80fa4162128c05d04a102ae3dd80aaa2cb1b7c27850d9819e4362895c05d2255458e2c18606a2c303ac8afc4db01911e5e3cb8086a2bb0c24064515b8616032242dc075220d1ed6055885b0f69456642187a0a1bf0e3c1bc47b7883e02ac86f87b6a2af01fc25e513b883e44ea86ed0dd015542e616c90b8a2ab03ac8aa4851916e21428aac07d05ca032286fc8b710a2123a423c5df09dd1ee605590df025901a605587b50f7222d445487a1108e01a422744a380fe128a8a9c06305ce03228a8c5070de9453e36e84f080d30024034514d86b21fca8a5c039010d45263d287f8a28f035c2668790a287131402c841f2285451602c914388ce11428a0c0d709a6192c3c847bf8f7e02aa89fc0ab0f6a22d43d08068a27b0164096513b8cfe124a833c5e720cd216e45a885b09e11e4623680590f2144e63da80aaa17742ec12848a19172228437e513380b244ca89bc7a5101144d606a806d80b201b2899c03d00c944c606a82d30fe544be02c90d4a25b0f9c18150c78bce13ca3f9c05921ce21cc3f9824f0022001c86350e780b21ea43e790e6a1bb437412a482f912a20ba895c0f5036e01d41d5835902d644743e587d6a19b005c05590cd0f192136419884c8f2f1e5c05551298f6e02aa867c3ab0156433c0b55067815613cc83387b4a24f0bac3755125a2360fba891d10903c1448602c80cd0106019c88fc7a50f61447607a812a851301d414448259172209287cc05901aa06c40f0812b0f961f8215ec07901c60af487c511b907222be45888ae8f7b1ef40555119864e0cf2411c3eb0f3f1e7c411511784d20de2853d0a70675445628386f0a2270c9c19d404b88320384025511189ba0322887c2f904f1441619391048fef02ac86687f6a21b0754064510b841e193c12b47ef91521fba884c7e10f4b22a43d250fd80ba43f2883c05b0156437c0985105867642641d851039176208a880c427098143fe03882a7010d438e3fb90e3060143f601d80648f5f22dc3d750b5a16a0c0287dc4a90de143e6026809aa1d701d402e820f21d60a2c3f690f7916e1fda86ed0dd0fdd43d60fe8418a1e7017487550d9835e061c3f5c0ab010a1e5e3da88b50f591e5642680ab0f2e1efa3c5c7eb0fe61e2c3ca87a110964362878c7b901551e4605587b50f721e2c3c887a1108e436686c8068a1df22a442350ed8fe621cc42550eb841e0942874c41f0a8a115a873c065000a04aa872c08305fe1ebc871c8b7100d438603f84d90191436e86d80aa8f9722a43e550df8f96437645487b8a1b71eec83e812a901b1e5440650d980121142025c079033a012a3e3c8b50f8d435e02d803d01aa4356032889b8156226c3d047d9912a1f62861d0c30fd5434e0db812aa1a322d43f547d5916e1f52421c8b51085433e3ea90cd916e1eda865c7d9112a2152864c7eb116a1f720bec07b02f91f363e688950fe1431e0958065218b1f1c861c8b50f4143063ef87c3916e1f0a828c32720a222ac45d889ea0f701fc83d50bf8f2a1fca85ec1fd0c09222645c8888a1771fcc05587950f79060603d8180a173083c127418181fe060285bc2ff216b02ac402889b916a1ed2025c04b01351e6e3cd889aa16708fc84250b180f6060284ec5010dd520863bb86c10ed91e763ce8820a13342744114b01a1322c02857c13d06f942b604884c0a12b425441150ab864e42a63a0833d214f22b4409c8b91025428e38c90a2a14b0efc3ad45478e4611342a350a3865a0d32850c7150efa1d1a3a2c7150efa1d1241ac21b00691e7e3cf8834a13f0fb41ae881b906a205645d881a8f3320541f687991071427645d8810a1370c9419e50998b522bca451c8a30df9425e394876ca12b22ec45550938e2a1d12430c8bb10c142464588814861b0c7c18680c8a11f00bc0188626a11b1c0482d508b85de0a52844c2ed052d421e3ba8746856f085c15b8294a10b1c641ca83b70695420e8418ecf08ca3b0a3a6c77f0e99420e23d84691d810006003800105a6094418087eb116a2012840c77b07721d6a83fc84920fb22543e6421b8432086c389507b89be128a83cc6eb0dea0bac83bc4e3019141d626d907383921772838c7810e9941be05780bd040d41b62fb906b89b6144a834c0e70641419e45a885a8ab3156438485528bff17fc3ad50658bea1d6a831c719047e18f211ac243046a00d2830c6af0e06417e1e0875aa0bb1c0c82dc3bb0eb541661788298a0af087414a4879917221e282ac70320a71abc3ad50518c1a1bf2827c4fd0a1e0322826d04d1952158c666504d8ace15b464a504b8e421d02824c7410df20cea823c329078e0eba822c21d05da099a821c2fd0551) (ReplayFast.packedGroup 6 0x1dc2462d211143a485c50385c1118a01bc4f848e78e121662435c3b310d6221c904459383da18121d9d20b242228742c983b30e121dac36186c50ede231403785070c0a071c10080c88767482c9088a1d0b26231403789d7243a239c2d28a070b360ecc0b9921f0ee10ece1e2921d11ce482c9088a1d0b262314037807300ea166c0b98977243e1dac37f89990765487e36286c3019207b42888604a43b16b44eb521b8d8a032288dd11b07d907b60fd81ed019128ae0ec86049333482c41488871456209441b83c50eca1d6c37683bb05f20fac4cc520ba42228742c988c500de1a1c90b89f1140d28ee17e82aa93e3127c2ce920b0b31164e03980770b5e17042e38a0713e2146c2c946878d0e28ec3848599140e485e2d289d6947728ec039807700ea1dbc3b583c50d621a14447882b242d1a1e51d86870ede1dac2708a4585ee1b52343c71b0e661ca44f88a4513ae158c3a088ad104a2224343520b8e121dbc0e6876b05ee1b34064850923b607ec302468780ee01d434386fb241625da90cc3c5242f0ecc4bb5215864e0ed2909c217052d48462d489d6a41f22bc445520d861e1042905c07300ea0ed2904c07700ea1ac435d9208945701dc03a86a50d3a28ac51d860d0d0d48263428a3aa40f138436a520580ba212c87790bf21e20034128520380ee1344427520180f2038406451ff8eb212e2880d101094546be07491aea3fb107c23691f0a2bf0724074915ea3f7016c2a288a920fe04c28fcc18d010547de01f80d708f2019a8fac61d0d2547ce01f846123e311448acd15900cd47be17586e509ba1b522e7c5cf23db14842cc51eb839603fc0bc51e98d5e12fa8f3c10502f11d36838874d040d01961f381b300c947961c78142a3c706f41ac812aa3c314842de8598a3bf050c2a68162a3bb03e40e1819102f1467634f919ca3b705e40be81070b31438e150820d21c5476604c81a6a3af00f403351758c4a45d28eac7790a25474e1748320a3a31cd43b550cf80ea0b6c86751cf877e0d2a3fbc07505b60eac3fb511d86b244743e6824ea1d743ac12851cd86b203c485c87cd025510361c783e2880b1034202875aa3971b0c3b551c9865a0d2a8e3c06103a203228e2c4010eb5470e39987790b8e1dba8e0c03908e646fe8768066a37b217c27951bb8d421a6240dc81b07d546e61fb83e2a36f185c31a51b58d3a46ce35d8696a33300e48cc46e98dd21b9c3ad51b18c1618ba8cdc0cd233546be2fb8206a35b1dec3b651ab83aa0f8a8d4c7770eb5469e17481d522c14696353875aa0ef075483b47e9841a0a2c3f4822aa34703dc0a1517783a201848bb51a183c61f7e04287af0fbd467e8908446a0ef0bdc83b519d8c2e1a623e2c7c50f61442688481e2a2631e943e287cb2262019a8cdc03922d94666876916ca32f0c9c1d75195a22642641d751938c963ce28c8c4470d5612f28c7c33b102620dc1f547c1825a1f1c3e0518d8a8a04c28c5c82b0df9462608d822f006945fe8bf83e2a30f1a6430b8625048946161aa83e2a3071e94033518187c61ccc8bfc2f70ed53d6e399876a858f14047ad42c3858e1d64161517d8a061bd2871c2d121c60a2a8b3c04d01c20b048a5c19f01354526350875aa28f10fc355908d0c69227e17b83e290cb219444f51458f8e434a8a0c3e507c544f6041913b8f6244e63d2916ca26304542b0812ca25b45240335121885610a4389510ba2da431486947f98ef21ccc2e3876a8fd31fa43fc50e581a2010c15390e4a1db1e8c3d7808486ff1ec4042437786ee1c2c1bf50eba1da1142872c07121c91e5e0388796a177017485d50dd80ba4372874c077228d435e16991408f17017c3c550c78362435a45dc4c9218d22e616a912c916f01dc89d48b589ae16ea458c05f221522a626790e8914f01c489048a58362459a451c1b1227922760d89130912f131c8a2489580e2452a446c2d921d501ae02c806a80cf0164033416b80e605aa127c05d049d021e0388086811701c4045428b80ea0a2a0b6c07302d905be039816e88a7017c229445180be1142041c0710105124603b8490889f017c227445780be115a22ac05f08a9094e02e825284af017412b425580ba0952098c05b026104b602d812c825f016c097412b80b604aa247c077091d02160388084811301c4044428d80ea0a32249c077092521ee45888a2903f22c440f4877916221ea3fec8b90ff91e3e454878e8fd322a43f447c591521f12427c8b522711e2645a8788907f22d4427483d907e20f2415c83f1055206641f8818900720fc401486590ee2192443c89d111921f644e887c8f2722ec3c948859176221a419c833110921d6419887490bf20cc42f487390e6225a441c873110521c644a887090d3225443447e3912a1f8a3c6c8b70f19210645b88408fcf22dc3f346fd914e1bf244fc8a50df91e4e44f86fc802f1e4c00b478f8f1e005a3c6c78d002d1e263c4801680cb035402c8064a173017485c50d381ea016c869508980fa4222845c07d2115421e38a90868e9b1c543a642b780fa0ada838c71520e141b6074906c8c6f1c5c31b434f8e320d3a1a8c71906a1099e0318266853b01f414e429580fa0a5214bc07d052d0a6603e8298a0af01f482b429b80fa0a6a0a1c0610285026e03c809a8c6b1c5c31a463d8e2e18f231cc7170c71)) (q (ReplayFast.packedGroup 6 0x1a0c2bfc88710510e9646388f1078e15fc46588f307491cb601480b7121e050a1d2c3a50e5920665088943103215fc1e3872d074a26324c3c07900fa01ec77c8f8d031a3d024b2c039128f13348fe493380fe01f48d9489b861e0b222a7c23705950f3e03c807b12660f3a1e6c167079a153c0a7814d02921d2c7de89468a9f00a405b83cd0286153c0a4854d0aba243c0b381271286226c3bd832912d60f143b743cd816e00a40a1890f0e96059c093898b130e250c46d832911360f341e288bf12ca25ae3908f98917f1dec1019294879b02dc0148143121e250c45f91c313fa25944b583cd131d25ae03c807d07563c8c0c58f60917f01e445f8933040625947b5818b1e6924ce4ad8f5503163c2a45fc07900f63ebc7a28efd12ca06341018f909137059c3a588db12861c841948127017202dc03c83e3131a0f1c499835d12b60ec4412881c879f25ac7c843cd80f6052c03f807900de0f341e78f670ada15c445f8e2f1f563bec7a18fa90076033403384cd1135263e03c807b131e3d327dec16900f201ec7c78efb031a3d0a7ccc35d0e821e744594f058e32482a4c7cf99031a3c124c5c0b70052050c487874b0172051c0a2898f07c61dec94a8fbd0b4e262a7dec8db12ca3f124c7c029016e050c487874b131e236c8e185ab13f9263e01480b702861d2c2d3898e9e5b144c25e498fa386262e2d188de930f1d2c2d389478b4a235240cc3c71031243e03f807b0f2923ce3bd88ca917b006c09248198ef626323a5c167024e01e403d874b121e20644a3898711e61d4c45e4987816e02e403c807b07c625b61dd81f5034d25964e4856d13f923ce47983bb03ea104a4a3c07900f61d6445ec8bd034d23ce479893d8e324292479c96511e60f0449c896d1b521d6a49cc07900f607dc0d348f392ca24e4479898b0ada15bc4c78fbd130d23ce390832900f201f403d83c712663ff4796835d03b2207440f81a3102620e408583eb067a0a8c4794939927a15b42b7894712723ef60fb8fad8a02181a4b6c96d0ada262c1e3893c92db263c1e3894692cb01f403d8fad20060eac80f49338e420ca4464c3c7213d206601480b7121e1d2c0b38143017220643ac875307820eec1df83e31191243e03c807b0296051c0d148c980fe01e400d807d0e5a255c4d1890b078e3ff47968283054a29248c38fda903301e403d8819117b05140d4481980f201ec0d34167805202dc0a1807900f6059c464874b117a051c0a2881913061cb43a981a69033059c46488bd028a01e403d81a702ce232401480b7117a047c4878933064a042c0a1896501720eec19e83e3103222cc825856d252122f60b388c912ca01e403d81a303ee16a44b6472d8e5a1d223a5c07900f605240a681a282cf00a405b814302ce15ec3a54167917a059c3bd80b70052050c45e816725264a547de896ca52b171c3014fbd9f4e260c7de8fc580f201ec7d68f33030e3f12949c8bd02ce080c3a54fc38d761bc27b3c07900f63d9a7dec56d12c93e9e396857f0f021d2245ec3a1117925ae7a2818d1df9256e0c281871dcd22f605b80b907c600a40a191c30e9716ac4b64167805202dc0a1816713060f26396857f0e95059e4ad8933005202dc0a180b907c601fc03d83c902ce1e5629085d10b410f260c180b70052050c05c83e3015a470c103416780f23e9c1e483c702ce25aa1e4cf2d030e3ef20b3cfa702ce22f429b807f00f201bc1e491c312da077c7848fc303163d4c0a48e3d1f8a3f040668571083e13343ca844e9f4f01ec7c78fa703be0f1c948d1c312d93d9e7b38fad03163cca947d0c50255087e10f82210e254a36268841f0c9e115a945c0f50f714a2603b84cf109d4a1e06880db1ba94a160908352a50707340bc528181ce49fe0e380c8a4fb039c0e480c8a4f70b941589279842e0a52203cfcb205a40742039049838e494a203c40707f2405a457c8371072204c4579048a4d349a465e52778ce219b464152758cce19ac3318c7ca4e733ac2d28cb8a4e31694677526f8b4a339a632c5a518c949b60308558a4d7183431752698b4a33b288dd11b209515e63968578a4cf00e415188a6a4cb4564227526381d203847775261898e119c8ac845482d706dc07a816a8af315e49264083a23e020a92fc6ab0c6949760668039235e060c042525b80fa0bbc06452598d421a5292bc5d12161495607880f51db1494e17483e28f73016c3dc525180aa00d2927c7790ed549363bf9092a4970c541dc86af01260b22145c2d1041a0a84145524989aa191422852478dba0c0a922c1cb01fe050a921c32d077e0d32920c1cd05de0f8a91fd091107148f604c81aaa47710648d38606a473047c1a65237846e0d2a91ac7810eb548ce290859aa46303e40bc51a58e2a1df48d2522f85e20ada916c69d0eb548ae35286f4a453206419d52278e1e18ea912c39706a5488e11f834ea44304f490fc73b0ab548763c2831b0dd948660738601039241e290bc7830eb548463c1850d0c0d482e1db875aa4130cb41a74a1d893e167a503c73b027a0dea4f8c6170d25275e0fe84129333127c2cc49778c3600d2462c78506361062436c8ad0e8121ae38b91228d0f186c30c803487670ecc3bc921114390ece9088a1d242e281c2e088c50d0e484450e9217140e17041d9886d105601cc03a886b2432) (ReplayFast.packedGroup 6 0x4a4a977c6150c6d28a6335867114514bb638687070aad4bae0aa8ea4a5d3480c3d052e790a21fb2972c077218d4b8e16f914ca5af0304057903b245e144a3f5c7eb25ae13b4236848125c605540a88fcaa5c7055406a8479090240cc81d84b31e7600e48b687a30f5e02140c1802300320e6c09247eb88da4b5c2768459210e03040578f711eea144c94c848108f23dcc7b684a509663dbc7758039019a19747bb86e51ec61fac7b4d22f25251fae335815707423d644d0876907ce3da232ec07700c23cfc0318f5f00ae1ac4170864709a2196490e8157132e3d640ef81b10fd5196632e87070cb14b5e96b846d1ec94b5e96b815325bd4b8684392c4a5bf120496f52d780c24b5c0b052df88da409a96bd2d725bb116496dd0870b114b6623c846d20414b5e276845908da4b4a96ac00f08ad4b4e29b8061204a3e147e080d525a63ea407a88a320fa1e9c8b68039007e3cc42599020a5a74b3c06080af0a26018c6d692d18dd209e2967c0bd12a913b623284ed1f2b11fc75047c5831a1f12780cf011f2a062c7874f01831a061478052cd8f8e04aa965c73724154b2624f869289db11fc84384ed258b15c42b589de89db119476292c509ce13b422c90871d8605540ab8dfd1c864b2429b8588a593018470c81b101e2018c73787b905c20b7c76392c78ed23aba962c07700e63afc719859512594b0e1059182a58311642c4522f8e6248ba95fc0770f6d4af60db928a925b02f401190b0921324244968229146d4aee1ac90daa5734adc6fa8dcf030e37ca95bd2b71baa062c71252b7831a06146e947c5810a1f1408a52b588ca3a82959c4651bf94ac61c891caa3e3005400391f0a55f01842328e18a55b119472148418d4a18d221bc43710821e8a2a3c5170a8d4aae397838d1ea54aa6356875aa31f0c948c751f3883647ca953d2a70abe15ac4d452a7935e15844f452a59daa193c76152a3a26e0c0294fc729253d4a8635086d4a53f1dd4849529d84ae1f34098529b8eb64a6606080af0d4e144a820c64b0c8e410294bca1b252716a44ea529193d216a44e1524b8032009435586af048948f61e0923ca4870be413a522f80c61b0432e50878e520e9c84352298b5224ea905c06323fb185432d51cb8e52421a432c72310ca151a8e3c06300c20f641bb51b38f4e2124233844f0012019a8c8c2d32409460e16990ba8f171e2c1284cd78e1a1c441114cc58416310e170825089df13bc8c1885c984f187434d4bcd8eee472a439c0f3031605b242bc7350ed91ad624886b510e6215a57dc58f02dd2ad60db80f5026128ae21787128de70b6412b46ef8dde1d4437949f5837a04c22e7c4970b9d25560cc923081271c74390877912aa470c3fc85c705ee024c5ff898112fa2e145f286d107c20324284860503da16b454046f78aee1804936904e812725543fc91c3078a171c3bc871d0e3e1c8437c871b0dee27d49198165076220a44128887106e024c55a8a2b07d92ad64aa871b0e9614842e391e10ab625543fc84e123860bdc28491c693eb0bdc3bc89f50b4a169c5d189dd13b632dc55383e10da207b43028509019127d617b8779176633a45058c9f141a0f8436885ad01922bec55a49558ef21c7438f87210e362eac4f989f519aa255466285c10ede1dac1ef83e10da2032464a85ad17992fa60b2848d0b39255638f8954979b2ab457dc5090b2525562d28c948127024c5d58c2713e627d466a83a507b217342e5876d0d621b4c36380c919ae1a0c13e924b15f60a0c5f44093a3861fe42e382f701260e941ee8bc512aa254436880c915bb081428486048127470c3fc82f70d62267461f899f17121b4436383e10192310c5e686810d0612341418add0a12024c35784bca2471b04852c7310ed5427e39d87129ffb04f439d8ffca03f0e1c92143a58e6a0f641d24ffd8a42156a7edc617233a48bc3494fd5893e12fa7e2c6150c693ef639d85509f5f1acc307868088870f043578099059110ee21d844300693eae3958f5290ff48a443f4fa7846e0d4a3a4c5850e913e668c884ba9f23289c2d489e29f1b0f14410c731104127f61e2876c939327f42d489c89ed701fc03d859c9ecf0e843948f529ec316a42d688de9ea71e043a34f458406106246dcf4512da236c2d689cd0b4e1d2c4e44f0780fe01f48ce8079005a006c78348db91be236c46a4f078d423c1a46dc5a50e96236a499c69d12653d46352875a9e9b1dec8914f458b5625b42d488d49e870c6c37a4f418cda238a4b6c07900f625b279ac23f0c6d3c4e2be85549e173d4c7a181871dc9206635388189e0f12fc25e8501088d3bf643e88169df308ec161498f877201e403e83171195263603c807b0351153e1dd807900f6153a4c5c77b0eb5261e848911292870a941508f2691e73c4c1518fd4903301fc03c850709791d2e03f807b0b821672396c07d130e1cb40c3818b1ea11cb64c3807900fa3b840c28f068a9f07f40d343c991e216b44f1416782ce0e841e443cd8586242a1e4c167016e1d2c1e680290286243c7d388f10b4e28421d2c77b0edd059e0b383cd0e9600a405b814301720f8c1e483a5074e23c21e4c3c911e2169c4878a10879f0ef42a743a58296051c1e7416782ce02dc0148143079a1cb440c874b0b4e0e9244dc3b900f201f444d48cb8d520b22463c283076a))) (q (q (ReplayFast.packedGroup 6 0x3a4c1378e589e7f0b4c79f4f5f88ca4bc26fdc5ff004e37cc6fd4797854a1e5a79fc2d91cf538060308dff88be385a6fdc45f02aa37ea6f9c4791be537e61ac889c9bef44248b64df588fe40c26f9c02708da40842ff81551ed937c63528fc4915321d43e840279bea17fc0aa8026868f01840da81bf1c11009e6fc8347004e11b4454440988124712454c4d300c6018402b8e011be237dc2528dff083e192c454884510a2123c2c5858f125a37ca6fcc465004f009c6fc8f7108fe37f26fccdf502aa17fa32ec283208d009e6fa85ff068e009c0aa85fd1eb237f40308f3f01aa06fc2ef85af017a12942598eeb00723f2c7a491db03064682013c4591bea17fc1a38061094a055479f8f6f037e133c0aa84b31dd612947b784b1004e006422383a71bfa033401c807100c23cfc0318f5f018202bc28980570b1214dc9658f731ec61b947bb86470cba286a6fac45925ae17fc1a380c1015e018c80e84b1094a12cc6fc8f651e6237d42899023259e4b42811d0230b5e3ea42ce858f138e16a44fd4df59d4203342fe85fb1f821d6c9678df51f5137e680e8459094a12c496b85ff068e16bc030846d1bf2384c7518545204e17ec3ad92cf0af638bc2ce858f13c9409e2528ea309664b5c06080af0a26107c0308e13037e018c73484d3017a015c011864b11522114428848f0b16163c71792cf02f61ba40c88e8d250e464280ed01d204e11b47525027a03a119c95a501d9d4211fc8124fdd8e3e1d027e5c0d51be917fe2ff854a9d3f12047c547eb890240722ffc7eb068e17fc74f4f7381ae0b4c42787b90f4200148b64e9f88da1204031806100ae40747c58ff31f2a035c0df82d3094a12cc81c8f3b251200e4701c7a122d91fae3f58e030bfe0d1c2d7926d1d3e3dcc0a8846900c2409a7b9c06300c2015c74c8ec31c3e39d426981bf08be192c75e84a509663b2c6f588a901a2464274fc3471f963b0c69a85af1c063a7c22f8f731d793f2e1a385af1c063a7c22c92e125ae3dce25891789d3f1d4c97b45ff8bfe3a7c701cdfd08d2380a74fc5ff08da12047b945ff868e17fc2a58e9f25be1d4c2d78459018202bc13781510c06144c372846d00c601847ca84a509023f747e58f8b1fe640fc81c84d705c24b9274fc7530b5e49b422c80c1015e01843f581510c06144c3728e9f1d86409e70c8e430a7617944f44e9f80c619642d7926d00c211a470f8e75254a15144f747eb9d4211a475345ff88b2030405780610fd6409c96f8ea11d4e34a422e86e91d3e144c25885ff02c1409e969902708d6119c8155027a04e11f481247eb8fd6152a806c46d21051fae1a387eb0e9e116406080af0dd247527cac479090240ca3f5c4590fd64b5c895846d1b8611dc6de47eb8b5e11643ad81510c064a642a5d08308da3dd21a3c34708da152a2fac20f2175152e7ca83471eea1fac2a58f95068e40a42fa806300c217dc97e90271f163fcc7e58dc301aa06c423c903309621d6c806901d05a6453481687690dda196481f86470db628fa806c40104de3f7401e80631fe602fc057916d0f421e8c86887e7201a0c84372903f0c8e3312806c20b053e0acc115900d0cca4bfe16c90f2a5fb12041a352fb87e20f8a97cc98905fa276a814c5f520524bde0a886028beb11b47ba85f5090240f297ac1bd22990d1e7ca834721054b4e7508ea708c63a921a3c54b1f2a4b4c03085f7068e0582975c1791c650d1e7ca834725d64bce9598ec2a5d70d1c970c46908ea3ada895cd351a5e11746964eb59a6a11a46974e498046006409243478a961fac7ca92d30bee11640118019096612c496b9065068e0e8409280bf004a0f040cc8295017e02f40318061071e0f8c97084691c3e39d47248deb1c6e3a1c8958eb4a5c3018c0308e191cde390c6f28e331d023abc895c18722554b761dc82cca5af009c00c8717088d4b4e76984691d893e562a587eb1f2a4b4c2f781551d514b4e3f58f9525a6119497552d39f2a1fac0aa8ea09f2b152c3f58f950bde055423f846d20494a4e01380190d56111a7cac46d02aa40a22a5cf950a96421c94952c588be3a7a949ca2508b24a4c2c452b388be3af27cac54b210e28944e5856f25663e5422c9083018202bc28980631cea48bc3258a1aa56711b47ca52938cd64a4a7cac54b0fd64acc2729087144a272c2b78f951eea3b0a7cac1551f294ace2a59087144a1fac22c89cb0ade4acc0aa858902a64b4c75052b388b2421c51292d70cd6286a8ccc8ad1026426a7bac47f090240ea3f5c7eb1bfa3dd423f8f709eeb152c3f58dfd1eea116406080af09023dcc2f79087144a144c3358e05a45e286a3f5c46d0fd537d60c391988fd7421c3f580631bee38142a58df5144a192c949c67114364b2c50a4df580c237d42bd815a8423084c10887929ed31e4c4554df58be617dc70184631c011fae70280611be237e42a587eb1bea055c70184630a7a38042fb89e88fd7381403081d902b64b742f792b31c01152e22c85df0fd6421c9708f691c06162470180631bee38146fe8459004e00642a5845f0c9637ec223920b25253da697085df0fd63da475081551d853da684392c51ed14bc622f8eba9ed34bc43f584ed08b20304057806302aa3b3c73a85130c963da2978c4590fd63a9c0318e69210e009c00c845f0c963a7c2c484472596) (ReplayFast.packedGroup 6 0x5e47da42c188fe022a15bc023017a05e215ad0b10b2a12f2159c4e711b9066e05f80bd07c505ae05e8023033605e2089c1130362022c013806101aa00ec23c8f8722da12cc3d18ef70f5e11ea089c08b004e035401d8459018202bc15a92990a26044c0b582b3056e0b021abc03b22710b0606a803b00ae1d6c37486e308f245b43d087a30f5e11ec7948f3d1e6e0b4c25292031e710ade085845900c21c5c96b8d611b7a352c0d580f1031a1f1421a88e08567030405784590a264a6425984a9056611e46de42b381aa00ec02b875b0dc613ac1708479205e4ba48b6416b88b2022c01380631fca05ac78d84b308f23fba0b5c06100c63dfc0788d872532035401d818d08f61ec43e5913111463fcc29b85890e861d6a089c08b08f2044c045802701aa00ec031816b1e3644ec23d416b8226022c01380d5007645b43d187af08f60acc79b84a502d50ace05f8063004a0a5415b82b304e905ae06a803b00c2015c8b687a10f461f1c86887af08f63bdc79c8f2101e2228c452848105b214cc8798357251214742128864822703040578459056a144c94c808b004e035401d80bf00c6018402b8019004a12cc254811322da1e843d187c70fa643443e1840b0582026c1df819b052a091496c8f950c6a09bc2ae860908f23e1c7f78fb1203640bc80480f111460b4c0b583ad251243cc08a851710c9102e06a80bf00ae009426883130dca0a5420584e909d6480c23c902e89d711e481a44e985c20b6480744d180c609d2205c06300c23dfc7f88fe11f9a3fd403b82dd09a2431a15ac08b004e035401d82b522721f8215ac5df0116009c06a80bd0046078c0c182b502f23c0215ac1850306042c05e8061004612cc2548113056a05ec2748dbd081513a6254847709d21c0c6e185ef0b3113a6085806108173d940ad42b59ace3ec47b284771f6d044e05781830032026c0c280d5007602f4031806100ae008c15d82c102f23ecc7ce8fa31f623e847bc841d226603c429987a28117009c05f80af00c234bc7508e1901e228dc0458ec30816390c0d8812d0f961f8408982b51d8213a406780db1bca3a4c7b284b508120afc283832089d3177c0308e19036234bc0f18a3f031a3d946f242b58bbe018470c81b101e204b43e587e10fa221d469780bd015e008c00c80dd03c628fc0c1818d030a3794719809b02f61abc2c5875b0be23b1426485b68227018470c80271d4228dc2058e43036203c409687cb0fc21f3c406907d0f9211640898ec101ba139c0f18183031a0ad46f244e78bce13b215ac0dd00c238640d880f1025a1f3c406907d00c639bc05780570032026c2738e810bf20ad427584e91d26230c16980aa89cf03740308e19036203c409687cb0fc2018c73780bd004601d416c87b909ce3db40f141139c86030405792990a261b5c08987c1008201246f284b31d6d1f063d780611c3203c40318e6f00ae11ec6f284b31d6e12a42fc8ebf1d02107429945f9815e006404d829f00c639bc15a8e9305a6036c180447b831a11ea089c7c30f5e018470c8e4301e2018c737810b017e015c00c8025030648f425b8de5096612a475b8ebf00921074089853300ee005c19c8e8104160a5c72c91b7048914ce03a820f0f1912de020847b819e0212205c08b02ae3b0a0cfc6a70c6d022e22c855d033e14cc2b78eb708f6022c030855d0216056a045d2931a5e022c3ad840b20de17e43bf926d13ed022e05e8023080637f497580611c3203c409687c90f861ebc00c80631cde02bc039808b1bca12b4259809b1d7e3b0415d82bf098a3a4c79f80df2515022e07880410316022c089829f06720f0a23dc459033e14cc75b92930ade15ac0308e1901e2042c05f8025030611ec6f280410f8212dc71981a9036e0f0409682950f923a043d78085011603447b147c19bca042c72181ab019e28fa25bc55d1a5e06543ad84b70b5e49b40fb92a6896f3b142fc929f144911ee259847b1d81067e030855d021602f40118f770f8237940cf8e3302f6064c0ad419f9eee067c46889c702d225820cfc0611c3203c40db812d0f921f0c3e08de50aba042c0c181150092011c75b8e5902b612dc697819f0eb6102c1378e930eee4be404c88fe8f83018470c80f1125a38cc0db87c11ee13dde2ae8061138615642de90871487272c2b889de946f290c7608a3708f63b0a7b8c041031604526fdc0bd004637ea6fec0611c3202f401181b71c6637ee0ca8178946f37ec750858502ae28dc3bc8dfa946f009c7508dfb14863ddc51b8604947f018470c81b101e2018c73780bf017a015c7b881e30fc21f2c45291e306aa4bec7574a3780c639bc0308e19146e19ac3398a3f071e19644a887691bf93dde7608e4301ba018470c81b10bbe1e0c35386050dd63ddc3e587e11ee2078a7bbc0611c3203c40318e6f23c64b1a7b8c0bd0046060c7b6c18525d529360c691a0948737ec013810b1eda16142838a370ce219ac3398a311ee228fa51bca4d0cd219bc5218a371ee31cc49054f6d9eda3dbe030815a9edb018470c85f70bfa3b1429d8ec29ebf0e9c2c44dfb9d420e9c6fd8ec30a6e4b026fec3591d5d37ee2b28569210e28926f9c64b05a6036c9028457001e00548c145ff9ebe3adc2388ec0804f37cc01385ff258a3a822ffcdf30bfe37ec0aa8dfc9ecb17ec8bd4f63854a)) (q (ReplayFast.packedGroup 6 0x12c470042bb80c201241608249a55e38720cdc0bf00c2009403a80711c1e374415d8294832b1c0c37f855a82f7166c251408180822932024c08b004e0ac40bd82c100920654232815700c6015c0cd80811ce6092472340818336116496b815700c602041bf86e50a0e196415f864b252d0afe031804101e20afa040c04101e2018c04082bf9c7206c40678a4d0b521f12040c0410102116402b82491c76391494382d3099a107c15f81bf036e06f47258e251c7e17bc84385890a6e103442283ac881b008c3d7808503064a0a15fc05704920104040807101e2008c86d842506b21ebc71f808503064a0c95b4249808201c407881b1019e092423d419b82ae03c406080bd00c6015c0cd84b31bce37546ec8077099a107c0d882bf1bba036c16985b7084a14dc2a288511bda123c201c5ef0b16177215fc41f099a116403184b31bb24b5c05f802506fe1b5c372864b1bde0b8435a867d0cfe0a746ed419b88b2055c07880631d9239cc7238de9099a107c0d8819b1d2e0afc09687d1109a0eb63258456857f14dc2a28ed125b6055c72381b100c639cc96b80bf017a00942f892930eb6102415f838f052a0f8c74291cd1d65066e22c81b11d92133403b80631ce603c402b80db05a616dc21a90db0a6e0d541ac8eb325b6177c0f383e5033506560bd8049094a0b041588157004e03c4045806300ae12b42018195075a39cc72381b1031a033c25b82498f621ebc3e58425025a02a42248248875b009c02082c102f60ac40ab80d3255a06c41d68a4c832b0b040ca808a880701c40cac4651bd10126160817b0562055c01380f10116018c02b840309a213b40248195036212a422f8e6d1d22378c16980db031a12dc3d784248817156c2c44049811605ec16084d109da100c1588157004e03c4031805700921474266845f1cda39047488ead05a606c406d92ba8093022c0bd82c109a213b420182b102ae009c07880bf00c6015c012840b1c8a39c475c8e950362106c02480db05a610943d7878d0a66082c7418e5b052a0a7c15c91f91bcd102e15880bf017a102c1f8840c8b6f06c406d87b88817022c158817b05821344276840302ae009c2058157083e133422f806300ae39b472082491bc5102e26680f100c6102c2f78f651a6e347c6918d27037e151406d82d30f71102e22c80c1015e4a64289840b235113b627680770952147622f8eb889db01c422f8de289d717ec3ad44e780e601c403a80bf017a008c01284e71ba6376c14a83c102f1139e039807702d612a471a44258f92109489444d1858217fa225c355248110d63f087dd0f96213c212c44b0259100e160817b0562022c01385ff08160dfc37280630cb21b9c1d3831304de0e6c31e845f1452242472b437f88b2055c06080af0a26100c2fd85850d5e0dfa205c45f1a59100e05f80af07420c821bfc0bf017a02bc01184090eb60c841e082bf02f24adc477867311d5065622f8e4082f7022c236808b201a009c0bd808b0a7a0ac40ca837f0bee07dc93688d7074e27dc2b78f770b4e27921bfd087148615ac2b78a24832b042c7b7417b804e042c030815b0116403469a82b10116009c22c80c1015e05ec28981950f0a100c94d419588b203040578027011605ec289929900c639d407882b1017a081c0c1837f1bd601040ca853708161f243e787af217e02140688e990dca3b54952826f198a397a205cd35025a06dc71b8dfb2351065604580bd015e009c0bd820708b203041bf8deb00e201040c18513253234d40318e7501e202fc02b802508163b4c83a858b0eee1d6c0ca83c11c6e0a540db88731d0e1f5c3ec820f0f96005c224812c8817009c02080f10116151415b89e90f921f0c2d4811486ff12cc959417b81e202f401185df0bee49b476981bf09a6151415b87d103ee21d446b85b70b1605ec71b818b0b1e37ac2548eca85630b0415892b51d490ac6160808b258a009c03082c11c2603c40318e691a52022c22c80c1015e015c2598ddf0082129475184cd083e0dfc28982491c7a0ac43e4840b036e38bc6fd92d0856301c40318e69017e015c01288510f5e1e342998491041639f433e8e53052e0a7c158808701a23a32205c2c1004e0184709845901160dfc078812d0a6e14f496d8ea68493010403880f1036211ec06787b10f5a1f2c3c7884f049204aa1bfc37f004e042c03085fd02bd0dfe030802702160562160c46d01150ade0df81138a8a04b2045c08b02264b640458027022600ec05e802308fe40942598f31019a45b43d187af010a060c0c581791f51044e089808b058210943f584250816044c013808b056e10d47ba84e7094a120406b80bd00c6015c7f9837f20720b4c87e83f90f421e8c3d7925d09a240f2273c4811e7513460df9288886b018474f442582ae044a205c1130116055c7ca440785fa0fba1bfc0d700c601847c58ff3205a0b4c97a435788f237d2160c2c105f207640ab838f0902018c0308f8b1e76101c7f980cd08150b060ab82b79eea12cc7ca41138116009c08982c100763c3c06682b706fe3c3c0668356856f060c15b8f00881706f497142c188fe11e47e484b31f8d044e1608112875b177c2734113875a044c0458027204a01847c481b101e2035401d84590a9645b46fb87a10bbe1f1c45185371ebd0eb60898027017a008c0c181850582) (ReplayFast.packedGroup 6 0x1c5c35291a8a04707e420a4e258e72098c30a8656957b1aac7124aa5957a16a42d58aa4957b329c2d68abc9e9f1dd47a74d0b9a1619b43398c7a9a17342c3388c86a0430bf4114918ea0371ff4456500f8d621bb2806c30b04e12d5e3858bcc94c31ce4310871284cb1c34384826494bf297c53085a716ad297e2d185ab14bd197e19290a884cb099432f4f438c3608c431b4341868249aa64cc7851e852a7e5cd85a317392a7654e85a30b4e2a7a54ecc990b562a727b8c2f91ee1397e72f8c16a01332842d18caa9feb326c2d18ca29fe716946164ff18a32145c6634aaf8b5a16942d48aae9fdf01542234fe1864a22844364fdb8b5216946704fcd8b4a16a45ab4fcb81c2026a7e3c55d09113f1637f87010ca93ede28b87929f6b09bc37a4a6f8b5229ba7d9c3250e4a1e4a7d8c5ab195525de31e8637088a25da77ec31b08210d0677e83409f5316ac5a34fa3a24e1bd27d0c6151e371ce478d4f9d8b5230da680c5a91a012b062d48ac09f2b08a4756cead20952a1e2d48a8690f31d044568879102649ac29a83409ef316a45304f778efa3d727bac5070c093dc60ec83ee9edf141c3004f6d8a0e1baa7b1c31d22b53d7e28186ea9ebb1cbc1c887469e9f1ca43b54f3f9e7a2be23a2c5810e893cf61148a2b864a0cea216c42d14553cee977865904d21bba79cc5630ada332279bc74704da1bb2794c6b124393b561928ed49e37098c32d4eb986263ae2217c42f0c4d3c3e1e283ea9dab089419d4ed39e9e3d740c38ef49da3136427086f09d970c4c37a4cd399ee157c6694ec98e6e195275cc23b05893ace01389ae9d5b0c948534ea58cda19c45a04e9f8cda19c454c4e99894613642604e978cda19bc6444e9587120dda749c3c722353a463ba8dd09d0f009c4df4985804e2612742c8251cdf059490a4e5f8b46306272dc5050191395e29180349ca744943a04e4b83d20322723c42f094539163bc90a49c871dec3b54e418e62197a373c6b10dcd17c638e85f11f5d38fe29280349c7715b42b78c729c6f15b42b78c749c4b10fc7e24e238a0218026f1c30f1bc5311e2b38571188d388629287129c3f149409f921e9c3b48fc1f747b581be1ed270dc5a519b5385e3c186049c271bfc3ad44d189a20582708c025017e0a72705c715246938262d4891e9c0f485484c91129c03183c8c54dff887e18ea6fec505088213026fdd199209537de281843f090937d63358cf09227009c4894df3847618f26f5ca9b0cda2a626f4c23b0c6d378e11d82cc919b009c46649a5804e26926eac21d05da0a726e8c7290edd359e2b5856d0abe31826b0c1c3040d33162b5856d168513be06c84ee98f3074c8ef4c43847a462257dc1b9219d1fde0dc87f68103033c0404a4d81b246ca479c94311e5290e06f9246947f03540f14a3781b24982514c1bf23f527c616f911c925b010c87f491d88da3e5248cc7591fb524260dd8afa91d7198c93b48e585d24a0245fc57b117d23863bc929491bb1a9c8be48bb81a6470245cc0dd1175036e06d88b8916f133445b48b5838222d2458c2dd1161229e01c88a691af0efc91c48c381ae4a1a452c1c9235d225606688948dd31dec37448738d3e27c2432c11f203d1fae3bb91228fa71dd484b47c585da415a3e1c04d04891f0632784488f1f01cc03a92148f17138c17880c88e87170430246f3923a169448c46e987b2215a373c3c510ad01a60348003001e499235ac733235917ee00e8031088d17e6070914a8be3483c3a045438e720df4299c70f0cb5147630b869f0c6d13b606b844889cf106c22944d1a346058a25bc2a122dd11ee27082f10d1e1b52224d1f10f1510d610786f2884b1744919440d8ef21dba204c05102490eb6336866717f10e7e33786690ce634221bfc6610cde19b4642436598fe49d463c42bb80720aea1a3c1cf24610cae310803485831e1437842bf843a422215dc0cd22790ace0e6836501fe050c0a790b10a42495c3998550856347441f142498efa084e1cf874683cb1a84311849d0d25066e10a826682d7013c04d40f380e603d40db90cc8117022c4e585671385022e2b6856313d101263278c428083030405f86a72541009e0458049004e11b403084691c3d009e03080490562022c013846d02ae3822013c08b08da009c024806102d637440c681d9008203cc045810b08b2030405781ab0566387494c851300c2018c7068d1d0eb61b8c32c864b11c905ae02480610116092403084b31bfd0106045845f0562055c03080490116009c05f806300ae00942368e0d1c12066c70b816b1c3a12cc2528dd11c360104266841f08f61eb441f848f0922162c33e892d1c0e436416c829d1c1d05ae02492ae81e7022c23682bb0bde17f403080490116009c68e8e091c420d1c15f84eb01e6139c0f28dd081e7134c03084b302d6385c2548e070836386c07981850b1e123c865816c83cb018402482bb1a3a022c15f84eb0bfa17bc71083471c12177c01380bd00460104067818d08be385c0f2829f078247e40bc87ad1c0e1f4c25288730b1e386a0f2c04900c2018c706808b0c96134c68e82b1017e02bc0f28e0b04164b0c85d8e1105c2102419086e51c450796024806100c63834045864b09a60ac402b826f1c2237cc16991830a8614fc05590dd0656084c37e87e30f3a07941f3835c857f)))) (q (q (q (ReplayFast.packedGroup 6 0x247e2d485438a8627a44e5891f0ab71ccc03085210ab5247e2d289fa8ab717442ad4543a10e28940318543123e0e6c13b823f142a25143368a20928b26bc7024543935e286c91085431289488603189af1436421c51287310cb61824910930f0a5d4c4630b869f207126be84389af14494c3e28b89caa61b0c9c3c949af804e26bc3318667142a37dc510454380c601841c78542a617151445152ed8eee215a932c329078e0d6a910c0610aba4bb404551e98a6e022c4ef855f144942f6178821f0539378e1dc8de294870b5c5214fd5813247a26e8c3bf244123161db88c4955f1e1c85e4a9d955e2a72496c0d112591d263508fd48e5f1dd46e842338d5a08ca1c9c72f0efe0e4c3a450db80b6436a879c72b21e52936239803f00cd228e526846720fa228c009800524c9387670e9118a61315f42444307862a0c1c06447438ef21d0a6e8c7290ed60bdc6e8524d8e52493291bc3bd246d4c1e39886d30ed94c163bc8602a60747bc3b853018d4a4bf643c8820a5f718d47a1843aa5f30ef43ad52f782860cc41a652f58e3e21b2979c5cd0c094bc60749110a5d71034974c1c722fd486e361921aa5cb125c2cc52df85d649f296dc3dd07b6032279ac6151e6940a609e857d02bd38ee19a83330e72482c30a915b087640a49404ca79c7631442b88ca6a5b301e403f84bea5af01ec03f859ea5a72474979438186f609ac1c04e21a5023882968c13506f94b3e1e383eaa58f1c243858108a58b1a942229056a5870a0c8cb52c186ee09a431b92bd8e1e1c1c1bd461b8c3608c4111c25b04454a863298712a1970eec0fe81aa986f04ec0b04235846a30da119c61b046618da7fcc1c70345090e39d90ca8237090c08d4fd98d7e4aec37842a985060aa27ebc5bd24653f4e15083ea9fa31f1432c4b058b522c127e7c75303553c5678a8fd705463f42479c8f31fee3c7c1538fce9e5701fc9504f238ea61bb278bcf171ff23cac1528fd89e2f3c5c15082a71e453c5e78b82a31fa5491e384865aa13f05d49234fbd8a42427a662ccc51f794aee17282eb0d294ade1728294a56b0a0c1d752b3842e0a6a957c1cd21614a8621380349acf359c5e9856f17bd359e2b692a0846b359c2b882348f331e6419d411b877e046a956c54525794a9e85881a4a54b05cc2cd423597162e442b68b98823708d4949811b06993e767ce8c22910b22143414c7998f20562950c571179d4a6e08187129c431cec71052998c6e1c3c30c861b06a24a5e08d8034a52b2b942b68adea5270cbc1988034a5030ccc940528ba50e056409d90b0a50f04dc0ac5281866a00d27b9c05d1ee505c60b8811703d2068a93bc73b0a4a0cd438950af8e7642ba93ac099097949b609e8376a443047c1a94f2d8e220de2662d2210b1130de7968ba48ad733146098c230ad630da662ccc50ade15b4605406980be01a2930c1730b3d05060a0921ea4bb16945f7525781f603f43894e4b866a0de20f9c1f31c9537a630b86a31bd11fde10787f6a48f14a42cd4b6b96a216a45b5523984760b2a8d4d1a9097948d62d28c6aa46348c42b7856318ad48c664685691891483e253875aa40749140d251fb8cc619b45ba51f9961e08a45bb51f1844a09c28f1c6010c0e172c0f64b4396fa19bc5a151df8cca3452462c395118947562d28b4ca3a316945af51cda2f60d2a8e2c583242147062d28b60a36705540d551af962208a45be51ad8a02160c24551a989be4402849c77f0b02424a8d1c581253d46660fb91918a02458a28cc5190a36325a8c5c5010911462628484f90191429e2b38c908657187c19546218c42429a1a0c2290681460e2d48c9c99331a9c2818c989dfb1e1477e487f90fe49aa8bec71f0e422e9a8bdc22f047a00d28adc73904c6452e30f865aa27b0e8446250978e76425a7f0c6a7098133de67b85a9196521e63bb86c10fd61bb48d386ea8a5f1c847f0434190f214bc2988340a0471b141869023019133e67d58cf8a277337c2d28ca895fb2bf42d28af0a27302540d551319e7a2bda7a9c3991ea53eae1d18faaa25710cc3174aef8b4616a457751278c1a1a0a892cce50b4a32c27e6c5a91f9944262d49108995716a465551238b522d320a3c1470296069288ec5d5092e1672884c5a3193543fe270842d0945396e27b8e5aa1fb0e748e54fb58d4a210431b84831f6943ce30a8654a1b31cc43b650cf8736235a866c39711ad432e2918712a1830e9c3a344ff8d8613fc37550a784ba196a84bc38f215d422630a8638a1071ce432d50758d4a18f2837c3a102c5415e120863ca07f15c465250098b4a16a45d64fdb9fb6402281cc43f0c693f362d18c489e5b2ef42b58b989c130c94390835a998b382460c4b47968e2d0c5b5856b16a12d1e5a38cc50ae22cca5a3cb390ade2d1a704c5711809359e5ce856f172130a62d485a51851333e3279182991f01e403f80ad01763cb25a2d0391f9a168c5a24c479c12245a2b2cc8f1ace311c2b24cab8b46327a647cc8f207e333a647cc8f195615a4625503f8ac615bc62c503d81d242b281ccfcd168d40d62d189c6999f31dc2b08cce8acb325c2b28c549d673acc2d489a4a05f137c2708f4ea05b183c3598682967b19cc59e4b3f96f219cc59f502b967219cc5b44e999d3212fa814c2410c71409e3a8876c822b045486081e2a04b) (ReplayFast.packedGroup 6 0xf1c1928757024e051c1ae8165103a0846412821091931c5438b8bc30e4a1c645b8832502be058c09381d903ea30f44648bfca0530e3c81452dd8216157491492190dfe1c0c331866725fa15b42a885c7016602e438b874f0eaa4b7297ec74f0eaa4a4496fc5031f454b7667a92a38616486c3765221a4424842948c7172522199c3368caca5231c5c921ccb10cc632da914c6ff0e0604ec2aa81c902b548862ae92190dfe1c0c2ab8489027a04ec0b38e5aa4331bfc38180610aad485638a8719242a198465f810f16f9485638a87191972043c5bb51578eaa455a908c715242214c464b52118a621c5c3aa8c91138a270c3368663192a4bf464942c78e9e1d54163520d9f161baa163c50d058e486490851e98e9e471e287918d8402181a8a7c32705060ed289fc6a30c3a1a5289bc61d0d8e1a52894c1d50bb944361939194a1d7098c872c6c70c3a3902820c77b07720f6490643478b3e0d1c2cc49fd8d6227f2764c61d0d8e3b227e4c6c70ca93ed636386e89f2708ec35692dc9f1f08ec35686369c43388401a4f8b89c64b7a7c4c7330bb61dba7c3c6a50dd53c261f382d521c930be3ac81a685ff0bfc89941158cda2b0a078c0f10362045251fcf09147e30ba7c2c4cb0bc13e06355863c9eff03e407e859a9ef70e148e44f498a0e12e2796c6b923e93c5603e82f125e13c363ab81a49e1306346174eff85be095277dc49b08613bde3848f2c8f831a3c14b443789aa1f0220ec03f083a10dc762c0cd00cd3aa636a84e30edd3866178829c9c23411c1e388229ac71dec96d876e9a7f180407486029a7b34fc6b1818d1a7934fe0c581851a7d3816702818b030a3c32702ceff031a3e4a623ceeb1eb2061c7a44c2f9e12061477d4a3f83163e3a517c0f50259289607a816c94430eec0d3421f843e0a5250dc1cd23b528562c78ea894173b142c78ebe85ff44dc17f49fb883e133422843b186520ec24fbc1cf02f127ce6788cad0ada34224f7d20508a227b60078015217527a6352921c8a7f1a7c29f44d789ae1ada4e5c7590de9271e2e0859a931304f40b0497d81ae4a8c033497b85ea066a4bac6c10ca925be0fa83bb227925ae8a59281215d254602a8244928b0e6c4a24949a52600d408c834c91830e1c39a832d076e23043bd83d906f6051420949458d4a08fc7a190630c6e0d3c2158053023200d24a0c6a11c1524c630e86568d7b3b4435e869291ff142c88648f787ae103a430c3b710c123661db823f10c12346113911291830e0c851486187064722417c0551e551e5e2e891ec8d3709f41528f1489db0b4c276464d985e17c62d48c1a8bcb457c2a845e3838605e2144c41f099a017c03b81b70f7e44a442c90f70f5e123c14481690111178606f914e8b6b016489f45b381be0c04278885f101d0a66266841f089d088614c829504421a4a2d8c5e5036a28fa1ffc3ff07ea1d6a2a4c1bf231914fe30b869487170e2c8e3451f8d761bb2274c057106d12be35d86948957091413a44a781ae019a211c71f21551086112827680831ca402084210e66022a210c0410e6647a44fb40418e5201044e543d18e522682108c3c7042102f605e83ec80831cd42a189450a8648a42a185a90e3601043a088ad102628ac11288b3107a018c05e924307d502f61e389608083150c02085a91311015e4128210808301042a189fb188e1ccc04580bd0182177402b835b8b52092e2d588d080af1cc439a877b0dfe0eec3ad8057129a1a9c35589510cc2252202bc6ff07761dec3ad87630e361cc43a088ad10261c2402b859f02ca092c35788f71f2a1aac4b7424b904a1c1c90a827d0b521a6c35786ab11fe3e541418a2e80af0eec24685950d4e015c88c810b095e06a202bc24b12e9010638d89fb0a86311c39887350e66022c3a088ad104a1dec02b86ff0e1201042cc859b13d2123435381650f2e1dc41e2821112ea24c4125c97d0be225ec351869f11ee3e544b7404180820eec2d185ab11b1010638d87310e6a1d04455881500820f143b2871b0b462504502832520820d6a020c77b0e621bfc3b880410eb5015e2a1873300ae092c948424d821e426a125c5450b621dec2f185a90b5617842d786ff0e12271c2cc859b11a227a40fa84a71f91084619383b080af311c4fd87330422022c39a893f064a1cc44f7877b07ca1c6c3a0896b115a22ac409881506be093412580570c9a108a02bc1c1004e230402b842309a610842278845109220bc43883d10b764464889851f008e1e32211c02713521c1c0308f8b1f0a198c33389ed1f6a27ca108c7350e6216bc623854313f61c6c2b385b50b6216cc274894d140a0c947ee896b115620541af82110a7e12aa108c2df10c2009c2a482110f26108c87549ab8cfa1b52274c54313f6159c623871b09d21d04455881510c215244d5832506be1936326852e93571c6c2b38741115621842a489ab0c821e4a4d5c735064e24c23cbc0c1017e1a2436a44e98a8616cc2d885b513f616bc29f84ab00c2150c2b38f8b0ef61c1c0138f851356198c33389ff1f6a282a255c0611c32018c7bf877b0e621bfc38480c1017e015c2cc859b13d21a9c24f86d51c2212ac25384af24963e042748f871f123bdc7bd803f01b21e5a4fdc729139527a605e80230eb60eec0bc49cb8a8616a44ef49af874205824a2c5a9122d)) (q (ReplayFast.packedGroup 6 0x3b743168ee886db1e1478240f58a06111a069ca110b4a278a021c0d30086282c016807d00560e74324864b0c8a19049588a391306199433089c1149e1ddc4998627149215041b683a91cca0d5403f807d1d0639fc74584cd06de1da47078e8901ea06dc2a2858f0b7622a42a4436d86da123a2a0c07d00f638ac1d4c2831072242a1b6c73500fe01f41d583a91a4a3a0c893888b10f614542c8871314220db44878e0f0a8227e2247c07d00f639941d58e28873b4ac452340d38086282c05c802b04ce01fc03e80d3073a399473886811cf2133420f864505ba1adc5168a3d112246d48778a410cde1142069c0d3073b192c8438a4681a702e4015826701a6059c70640d3817200ac133807f1ce2107c26680791bb201ec714807d1cca017c05d80b700de03d40db839d1cee1da473582db0756123c29b853d1cea1a6c2ee858b02de1f6c3ec88590156124c06880d30cfa399c8f78e728d3717bc2f98e731c72034c0c38afa891f01f4732807b1c5239ac1d581b701ea01fc738848f0d36116414c884920fa04b234dc02d00361a6c22f84471cd91a6e2d289a6891f01fc738841f099a01ec714816f0fb62164247439d80f638a40db807f1ce2107c26685450b1e16ec1ce886e8d03399433f8e78879b061c0f1439d90a2123a1c8c07d1cf9010e31f8a0b0e623afc1c88821073a421c51c8a49149e19bc1e6858711b628e402189a28b0f098c32d870f06f10f3675f8a49147218fc1d089a3071e010e4c1805f00fe01e4037807d00f6255c1928167078e37847588e311c2a39fc266841f01ea0a1c22888450f1a0114021887e873b20841e6929f23960e74490892b0cde161c48a43cd9472292449788db149e19bc31f89a30d020e141e6468180f6260c02f807f00f201bc03e895702ce0f1c6f08eb11c62385473f84cd083e03d4141828708a2242c42282370f1a010c72a43cd865a02e40568263246e0c8413c43919d7e0e448e58a4900fe01f473e8ea3079a19fc75543cd872201fc751807b1c5e472c3b48f6b142a28421c8c3cd074202e405b839107c50f3675f863f141601fc03c806f00fa01ec51c8a490c1a37bc35887690d82293c3378dd31c6a379c74186811d9a22240dd84d311320f3473882d9041e42ec06880d30dc10f3603f807900fa09ac136869b0799374e75f8a491bde1da47b58a110c7e01e4266841f08a2211442587af217e393c97f8dd30b1e37b473b826b04da39844968e9a9ba701e403d8e291ba609ac1368e27125a38b2727c07f00fa01ec7158e890b1e48826f7c07900fa1964135826d0586242c7638def0cfe376e6ed8e4f054e39ea6f7cdef1d3a0a9c7314ec780fe01e403e8de70d363a0a75fc7310c3a3f22505d211210e282c3988ebf0ed23b1a757c3ab1d5d282e03d8e3300fe282a910c59d14213b1e03d8e3300fa3a0475783ab13053afe03e8e8100fe3afc76386550cfe187452452198a0212f2908d211210e485651c86650cc22704527807f00f2140c35384bc941716745058a10a423291c1d38ea092ef1aac4bb4ecb8ea61d647654a7d846e374253cd21114fa16a453c52118b5616b45ef49f78062149c2cf89f70b31306660c85ab15052b065608aa8a40316ac2d48aa094f729ec2d385a514f129ee53d85ad17b9455e24b85bf0b3144f603e807f233941be1de8237058940a62bd86069dab15f40b14895a23e22526a7c4990d2534f63a787550de92db68fd8b6d0cce2dba526c59520e5232606c80d71b450fa691f83e884a7082c1294839862623722e9c1fd0c0517264968d4e8b8b1d5421984be8ae703645264551840644f2234c5d91799049e2ae9211024e15cc23485c50b9234f428585730aba3b542a8810b24321bfc3819029018604ec2aa85d310722a722a8d2190dfe1c0c4648550a053157490c874f0eaa4a8c0644ed58e2e1c043aa807d003600b403c807f121e1a642238e989a7b042c3ab874f0eaa1bd418e831b24523b5403d8079131a233c1038d3c9dab1d3c3aa92190dfe1c0c83c85508b931c5c2b786710ae2328a2e2d211024e15cc2ae92190e9e1d5428386011f46181c76a85c50b9248048ab4f0d8b5a2a5a76ad2190e9e1d543008fa30c0e1bd42e2927c88d33b5423484811a5d3b5638a853118a92326062874f0eaa136c83c483983e603240e78f0c8ae720e429887170e2a15ca41cc7170a6220e43388673196120e638b8793989a19b46294573996632fc3378c548a571c5c38a8147996632fc3308cb8824f1c0437f9221024e098432d4127a4421c5409381470a6232e20a3c1470a624a420a3c74f0eaa4b7a093c10b242240a4910871525ba051c29581270a622e92295c74f0eaa4b7c90a41278e2a049c2988aa8824f1c5438c81270a622d42093c10b0aba0d7c3929221242240a40a386610c161c5419288c9024e348c3238d3905ee20e469588110f2614ac61183c717cd049e22c803b00d61e9c43485730a56049a464c74f0e2a1d5417a82e70dda14c465f435f83ea41ba093c3250e4a488408592112052051c305855d0dfe1c0c3c988a110222074464835f024e155a464c2470c96191c6e2883985d63b5413a430b86161b1437641478216157438b87150e3232cc5b88bc30a56043c1928725158e23241d08c3d17fa0f1c0a3815b03b20fb441b88391142207c3219264828f) (ReplayFast.packedGroup 6 0x10c05d80b90cce0f2436a88e9147a2764491872d095619fc0878ed28793010c333867300f201ec0d1841d0b5a0f2235bc2830d370bf470846818d563cd233dc04313ba19b44e941df8086077c51a86671459077e0ef80428b23412c84a9046879f01e403e83ce8a6714cc2d685ab0b0f20644e6453391aa16a440c88de895701fc03c807b1e2212ac7cb818d1e0512ae03f807900f63c447a5441d919e2af447443e98b5a238a1e4cabd134d0d5e0d185ad11d90aee021892b0cda19cc3338921122a2af449142ad808628343368a028557010c4ca866d133d0a06355917884ff010c4b9866d130108462d289dc83bf198c3368a408317010c483866d120103ce3bb86a71ebd034e357905e8087034c0c582110086034c0c580f3148e268c46c8a390cc219945278c991381010e069818b01e6084452392150086034c079818b07ca084413f8a2713060e1419692371216291c05b80ad00fa18a489e823f149209ec8e7828305f21adc478820705561b5c0ef82bb08da3eea13fc0d301e6062c1f28211070a09fc11f827b10321ada13fc0f3148e28e43308819149d08461c291ca8317034c46d818b21fa268a0c5c0d321fa0e6c05c80d307ca03cc0158267015a09dc13c8237064220647c840f381a643f431f80d3008601e403e89830316255c079865902ce084446d890b091e268c1e3828114920a0c13f8f1e850301fc03e8c2684ff00e4066807f00fa401c4a39004842301e403e8237246e09b416141678e161c3c32a40f38086034c0c5807900fa03cc1de82370b2103ce0b389571306016405c80ad00fe01e403e807b11b6242c24789a3078e1b04527832105fa3e947fb90171e4e40647c1828104fe133420f80cd007203ca0c5c983070a0cb413192370cb2420c13c827712161ac4304861d05f2089452482a9050622143fd40d3a10e084406989a30712062c39c83d90b0d062e8438357121624bc10880d31346260c1938389003600ac52383c9063609ec1128245227a27a452486b10c1e0a0c1ec88c70d063bf4445888f0776424440188f1067e062c15643c98086421c5238357121601f44c180bb017201fc03c8a4f0cc219a451c89c1227a292436a86b305064044792841d087e402a1abc211210e034c4d1838900f20c3c4c78f9304f2293c51c82630cc2291a069c0d31032421c7c842bb807219ec76288330f550aae307807900fa0aac79087fb0c8a2212069c3e50422421c05d80b9015a01f452780d312160c8417e82bb148e198451c913d14921b54359886f1ff50aee00d802b0e72098c8fe84aa81a7421c52783e504220aec51c8661148e098c069908285771ab411d853325de1ada108d08706ae268c1e48a4f125e255c05c80b713060f8c1e382bb0d020be41f583e9042220da340c3c7125e0c9403d868107d23e92340c07900fa0bf448582c3044a44140c487988577010c84383571346255c4c183c7017202dc1f183c9149e24bc03e88f10d020aec17e844312150aee03c807d1fee463c793894305751a064d183c7125e02e4056807900fa0be4190918f078208942c8c6af05950f26843835713460f244c189570626242c2c88283126629222c8c2f91c21146e1418e1087d30f1c49780790052006c0c189e3024a043c4ad83e921350f2684383c906ae1d643a986f50eb224bc4ab89a3017202dc03f80790052006c03e807b13060f8c1e3851b05860f0411288f1220a05a4508859d13c60494452810f12b63d5228dc3c7125e01fc00d807d1216164411291871456292440882832206411a1e4d08706ae268c4ab892f017202dc00d802b0722242c4c183e3078e16441128245145644f44088a4922064b0a1c8c07900fa232a1abd08712da0f22144c51b1f650a16236835681a31aac144404381a2010c1428f5d1eee1d443bf8289991e10fc96c428580861a6c299828901a244f403e8a49148e242c142898305060e3c340428580861a6c299890b227a29244c18283050a09ac1c8469b85120344021913d017602e403e869b25560c6c1878a49148e260c36a8a4f12160a0c3598e8a8d371e3402180d10d360a2435b83131216291c89e8a4900fa09a43ed886f8506260a3c6c04301a21a6c14486b70d4a18dc069c70d25ae034a35bc69b148e02e40568321149e1ab411d86690c7a10fc4e0469b817202b403c807d1eba3ddc3a8875324720c82340cfdf0c963ffa144c0d11f42010a068c04301a20a2446d8615017202dc1f18f8f017202b4410832085130344021913d017201e403e802b04ce1a6c46d848f0d6e09bc3c682890fb621bc15288f511f61a0447e486f9cb2192c72647db9d02192c732478d891e01f44bc894f133628f44818283078e39fa35bc0b90056099c8e58a471cd2192c750469b80861ab4068913d017602e405b807900fa378c7c7823b06261c1c16586d50ea60f8c3b646398e1e18e2324cf01188d0a266f2864b1bb1034624780d0850f1aac31b428580f201f46ed82851bae0a846ee428585460a9472840d1808644f403f807900fa01ec46d908712ae29244d18167130619241e38e311cfe37847588e8f1c2a0a14141828701a20a22340c649078e192c735464980fa01ec7408eaf1c65190635592ee8b2301e403e88f28a831854398865a8a6701e403e8ef8891f02e405b88db07c50ea63858532873b))) (q (q (ReplayFast.packedGroup 6 0x3baa0eac2ff1dbe06b40e981d51dae4b8c77349d99dda2716347829c85ff26c417f87c181ae373a17fc9eb035a030c772826b1b9e3b7402c89d9138a1ea4779880d13f23b9c16a92891dda0bfc76b81c51db60f9c25b916f133e3b8414f8ef5043a1f0217fc9f9138a3bcc4f587c705fe3b6c0e19255056e3baa4fcc9eb0f8e3bac089c1ad03a207340ea8ed724aa044c77949eb8f4227646e7499f85ae267a4ecc9b101ae276403649dd80d627662368eea906307140e188311dad274e4768ee6938b074c0ea81c9138a3b5a273c4e71dd1273643888489393151422a49c585fe3b6a4d8c9a31dc50bfe4d182fe9063434c76c42ff93623bd46e78ee7035a030c77182d5052e0d5441842979b9e3b9c1f382d501aa22f476e803d05fe0a7c1508ee1043a411414b8eeb0c7e1a3c4a38eec9363373c06a8ee713463b8c36d80db101222f43d289ada2663b724d1c26d1dc920c606a83e710620f4a4cfc6db0605266e85d8995909e001c70148a385a2228c771497988da02a404f82cf00c6010c20f89790c7e4114133819b1dc200bc76e82d1007a3b8c03387a11086113c29b89811dae151445190771de526060e8814292f3027c4a3803d129d0b8e16a82e31dc63bd407584dd22a5237e29e812b1de206c40ab8eda84af0eac0b74011837a016c1ac88df21e2441c3f7801104ad237e005800d25391f9e17988df1dbd1ed616782e705d23b7c773820f06b2194e12b87cd15690e7636e87b485bb3b5c1b78ee6841b373c10682251dd618fc065803d08da019c4a387a10f461ea477682dd0fce203477182d1054208ac180839d0dbe129477742dd81d63bbc4b980e71db603ac77780cb016200f431f80751a763bac51b853712f20b6c16e8ee71dea194432989811dae263e2a289838ed23bca4c0c36f0286040494d497980b2431c4278ed7035e06cc76c8ee706de49124bad0c300cd228e0758eef12e63bac0738edb1b9e06c403a805901d63bbc0658467114615148eb8ef30f421e94427892305ba22447734973898e3baa4b6c2d10542450417f490b836a3b6c4858dce92b7210c47690451dd618fc2368454899313248334957a3723b924a7cee504d63b72096c67d0539004e0098015025a1f341284885a51a22144a1c8cb1dd924e6424884b20fa42fc096801104a124c60c18178924701d416d90f08273248c09c892f82963b92491c14f1dc9069e16982d91dc645547704139827a04d409c81a69243448492849159dca0d9c76b490b91fa3b8c06f803d00ce1e8442188a91dea138c2708ef31dda0a642a285391dae05347784907807a2402481c03d128d240606c806691fb119c6e748fb85420c0247ac3671dc9214e20f88b710a643bc92488f388da373a478c13906f523b61b18ee491d301743df90bb10b2005424945f580ea17d2471cee124823b6246fc8cf1b9d236632784d521de1fbc22888d5802a0122467c0df05c2119c21b48cb894a3ba242ed14d1dad17863228465098e217422890ef0bc1217623284c71196178642e85e09197002406f84650f4a019c6e748a99dc60b5c06f8467086e3b7c45488bd84d63b92454cee308ce131c06f8edd007a019c3d5885f0bc122967728899829e373c2358ef085670acc0a58eda856706bc0d98ed905663b9a448c7691de9223e0248eea910b193c20d84d508ad023e1e0808f035521be18e827a88b7116c75e8467206d116e22d84611d9d200e354831320dd1fee51f8f0a8fb7066c13d41e181aa07823cacd2707ce34aa3c6c7771f111dfe20d92488e5b172c5e6467b80a604922c3c5870c8e192c6e245879b2219146c344ab88ca11fc697441d884e111a1f4c72b07931ae449843578026113a15dc1f10c050ab67e68c4a8557313c2d28c6684ff1694108cfcd18c5077e18d827a80f707dc8e2404380f6010c2d285a30b0d069e0b191e502b5010e021807b0b4a19ea0d1c26304f1010e021821100f5010e03d80430ce601fc03c85a501a21aac90c89a68317047c4c640b7870e482203dc07b07d20f2203dc0b7008601e4016807b055a283489e86ab0ce63a6421f89ac80f7010c03d87590d5619ec2d685a9031624e47a088ec831712ac021407b80f601fc2cf870d0e12167438c8079097a062c3ad90650eba034432a81de83170efc3a580d11ec219ea05bc043017602e4056807f00f200a400d807d005601ec05b81a3024a30bc1ab81a714421e541e083e9064212f496c874b0e5a034428982450316120c78b41a3816e00a400d8125034602dc0a8815303b2042c021807f00f6060c0fb81f513921e5439682bb01a201e403e841d055609fc70e8f331d4e499c80141a3834607dc1f489c8834702dc01488bc816f068c05b83568e5b1cb42b1856d13d51cb64e285671399107602186710ce628d205bc04300fe01e41f4841d016e12f496c8501087e19ec2d484ab944619b450c40b78eb226343a580b7015a236c103441d80f601fc2ce8079005a006c8368f9887d301ec03f859f008601e440c86a7097a140c20e83e90cd6269c2d489b0883b1c34384897487d327642d48a1e86af0d5c1e4c81913910d5e02182ad141a19cc33389ad157a28220d1c07900f6068c299807900f6068c02183c90cf60d5c33683e886af01e403d8356879301e403d81a3079223b42d689dc879344f403c807b0346) (ReplayFast.packedGroup 6 0x6ee2c584a31dd905ee775817b1dbe373c02c80ff1db2040c1798ee70f8204b4039820d09aa1ef440681bb07ce095e4978eda83771f044cf417b905a1f04096805d01fe3b64039820d21e23bac45288d8825b040c05980ff1db208340118029013a06ec0dc8ef31dce41dc1798ef51b9e3b7c775846d086d040e77581031dea00a40118113025a032406582cf1dbe03fc76c820d0c9e135412b8edb035e05ea12bc0cb24c6077647e84371b9d05ee45289ee820700a40118113025a032406581dd1dce0b3c76f805d01fe3b64039810302020834018802f1a761d943b487131de606ec0bd8eed099e4a242c787bd0f7e201485f885910aa0a7477085f5217218fc1aa86d507c61b5c1f2830d06063b8a0bdc68b02f504b6775858d1dde0b3c76f8257025a3b84261805d01fe3b64039820d09263bd427184e11de63bb40dd858f0f6d124e10784c301fe3b6410680490c9e1fd42fa884d0376124c779841f09be3bb22c6c257025a3b8426180b503ba3b9c1678edf01fe3b64106802922ee136c7758ef51de6193c0dd85f484af0b3c76f80ff1db2040c41882ff1dde3bd426d84d91dd63bcc2d08eed0c9e163c6e780d51db605347788539141a04dc661412d825a0acc772412d89860b3c76f805d01fe3b64039820d0f7a43c43df90bf21de21640968ef504ae13647758eef0c9e2354249c8971b9d095e07f8ed9059e3b7c017829d1dda130c039820d00ba1efc42c867d1dd6107c248412d898600bc27184e11dd63bcc776858f083e04b20eec2cf1dbe017407f8ed900e60834077802f0372077417f880b0fb2095c26184e309c21efc7758ef31dda21642c78909083e0eac2dc849284af202c3ec81dd05fe03fc76c81b9059e3b7c0398103020208340178d3b04ae18fc775868d1dc20a742c6867d0d1e3bcc77684d30b1e23a2346c1b9041a03bc018820f075617d497f816f099a1fb42c58eed21ee128c33e828c8b1b0a74346831484af00a401181130192202c3ec81dd05fe03fc76c81b9059e3b7c081810101de00c4017884510a616347768851053a41ec770858b04ad16360ee885305fe03fc76c81b9059e3b7c08081030052008c08980c9108a202c3ec80ef005e1fdc14e8ee1075616340b747f780ba34ec33e87630e261a343fb485383ba0bfc07f8ed900e608340dc82cf1dbe01740188101020600a40118113019221143df885910161f64077802f1de6214c776858f12120eac770829d10ab19f4249841f1dd5214e76c817b10a3017433e868f0fef1fdc770484593f234ec77584c71dde21142668eec908b142c422480b83ba0bfc07f8ed903720b3c76f805d00e6083405589730202040c0ee80ff1db206e4039820d059e3b7c02e82ff015600a40118113098603244f58ef310161fc40178d3b1dde498c8b08edb1dc60f9c18186d71dd6133477688450c7e4bfc4e28ee0908b1b5426bc68b062b1d8c38942ff804600a408980cb1062032426e8eee83bb03fc76c81b9059e3b7c10680ef004600a401781131dea0bfc065883101923bbc26d84d91dd63bcc776864f0b1e0c5429c8ef103ba224c42a84d7116e16e633e829d1dc107764188eef09b63bcc26c8eed0b1e02843ec887102da16e40ee814d1db50c5694689cd11690bfe77a882d1dd63b941678edf0c9e017407f8ed900e608340dc90f10f4a43bc44c82ff1b9d0b3e47a8eeb1a76040c080802f04ce194477a863f01fe3b6410682cf1b9e211418a81bb1de6137c26d8eed1dde240c454484589aa00bc4188eef09b2136c7768ef3083e163c236845110a621147708851025b04b424943159a7619446e78ef509aa18fc0398790859f373c0148023022603240658d3b0206040401782670ca23bd426a863f01fe3b64039820d0f2200a40118113019206ec0d78ef31db6498c93e88a8841b0b3c106894f1dea00bc18a89ad0d8e099a516cdcf13a711b403649ad862a268c77182d513a5240e775826704d218fc76e89031b9d253e4a78314841b0c541068ef5129f0b5c4d84375935a04c2106c315059e03bc017820d09ba138c2708eef1dd63bcc776894f04ce0d5423283751dae15142a489ada0fe0a621bac02f062a0b3c4a782671a76040c1ba836f1dce42f4516494f8da2083618a82cf004600a4017811301920a7477082d11dc626b4106894e935b0c7436a46518ca24a8218acedf05a63b8c0898029059e28d46e782df1dce008c4728edb0192069c77782d91dc20b8477a80a9013e00bc69d829d21160c541f183350ed226b477981031dae4c2c7754a359dbe0b8477a82d91dc20b3c01786cd0539069e1708ef5022613740d349ad8eca1a3438944c9836a1322132c33304ca2982329c2e10a8a193c329482d89aa3baa171cedb03620d5406580ad1dc6044c0768ee506c63b9c17183e707a620b43d2826b135928b616d8ee0944f06f402d88310f42002c42782df05aa26c476f4a238c7e225c7754a1f807a28661348edc942b0bac8884a0d8d621962505c075054242d24f8c7691dcd277685f8434906303646e742ff80ce002422841c38c963b7a089cdcf05fe3b7c08980d51db607140e181c71dae3b647738359106227c483e80070f4e27720eac6e50a25044e0ea82ff1dbe06b4775864b08da27bc16f8ee7022643140364a09a4f63b820eac0a103aa27e677989eb89a6)) (q (ReplayFast.packedGroup 6 0x441c0de89f080d301a46e78eeb134622a2167cdcf1dd603fc76b853d1de214dc03481bb1de6093c0558ed9041a03bc01782ff059e06c40de8edb1dce17cc1818eed0ed23bd4775806903763bcc127802f11da17844818ee28607137c52642ff9dd6119c0dd8ef301563b64089807700063bb403384df0b2a1eac2ee885f108d0b3e02d90db0f7e44bc1aa884d0012099c31f889680d306ec779824f01563b6477580ff1dae016c10680230052044c777915f09b63b6c0d88dcf00d214dc29e8ef10bde17742c58595257e3bb2034ceeb01fe3b5c10680ef0f7201a403b84611285093e01180290226032c41880c909b63bba0ddc1bb1dbe093c3e089b0849f02ac76c85af049e0b3c1aa802f03763b7c17982671a76041c082865105fe3b8403a84ce85ff49043bd90a4859f06ec76f824f05e603fc76b81bf1dd615140558ed9020e041410680ef005e34ec2a487d1109a0b3c883807500ee003c7708eed08ae18fc6ea82670d220dc438942cf9dd60bfc181424f83763b7c77580230052044c12782cf019620c43e08eef1dc6285417383039dea19141e942cf9dce0b3c77580ef01fe3b5c12785490fa221343e581bb1dbe06fc2a280ab1db2041402d820d005e441c491800f1dc2115c176863f04ce1cd41bd42cf849e3bac07780ff1dae15243e8884d03763b7c0df8545041a09b44798ee3089e1f040079106849f06ec76f80ff1dae06fc7758545041a0d544d18ee31dca1f0413588f31b9e3b7401e80670f56093c2da884d0c7e4b520ddc3031dc63bac2c68ef50c9e06ec07f8ed702260b3c1e983550b4106ee77580ff1dae03bc17282e91dc23b9c1ac81bb0a9116361818ee305d616342ddc02f00ea01dc4ec8ee08b1b0c0c77182eb05fe133e07f8ed7037e3bac2a28493841a03bc3dc44178d1e3862201c64f02590c0e3e082cf81fe3b5c0df8eeb0a8a08340b7c64b025b48144f68456815704b41818ef501563b7c07f8ed7036e01cc775820d01de008c014811305d60bfc0b780c901d63bbc26392ad21b60b3c779416f86063bd407f8ed7036e01cc775805b041a130c27084e309ba1efc7768ef31dde21340b7412d86063bd407f8ed7036e01cc775805b041a3b8c3e084030f7e213409684e109c613747768ef31dde05be20f854508ca113a096cee30f8203fc76b81b7041a01cc02d84030f7e21d40558edf02de3b941ac8ee706aa04b41818ef50ed23bcc77580ff1dae15141818ef5036e00c40898d3b0ebe16ec2c5858f1dda128c34483e307e21d6a201c0ff1dae02ac76f816f06b23b9c1818ef50d1a3baa0b7cee3025a02ac76f8eeb01fe3b5c0118029022605bc26184c70192498c6e7889d1db505be771816f1dce1f041818ef501fe3b5c0db80731dd60834077898f220d05be09687c101563b7c2c68eeb01fe3b5c01180290226130c26380c924c6373c6fc8eda825b1f041818ef501563b7c07f8ed7036e3bac10680ef0062031c17b82f11dce3b841ac83ab025a16340b784cd0b163bb436784a2860702ac76f80ff1dae06dc775820d0c9e135420b84031dc61f04249835906063b9a201c417018e3bac0558edf0c9e03fc76b81b701de044c17282e91dc23b9c10787b507560d6432985370a7a22c42498ef31de21fb441887d51dde100c0b744179dd602ac76f864f01fe3b5c0898417099e1f041e98ee30b430d644ab8ee6899f3bac26a80ab1dbe03fc76b81b700e6016c10687bd217e01244ca8dce89273bac26a80ff1dae06dc106807301563b7c32790dc882f3bac26a80ab1dbe193c07f8ed7036e01cc106835521ba0f4e77580ff1dae03bc01180290226032c41880c91dde136c26c8ef314523bb2055ceeb01fe3b5c0778023005200bc08984930156032c41887c11dde3b8c1739153142a458413384d91dea3bcc1aa8eed0c8a28a2055c493099e03fc76b81b700e63bac10680ab1dea373c3228790815701cc07f8ed7036e083402d81650926133c055907d0f7a105c9638eeb01de00bc08982f504ce0d5419a91070a92042429b853d1de614a477884e30bba1da42f98ee706f63b6c1e9826d07ce3b8a267ceeb01fe3b5c0118029005e044c26184d509a6131c77a8ef31dde0bd4978916104ce03241718dce8927059407f849302ca133c17985a101fe3b5c0db80731dd6016c1068a2d0f42213c346c4d3130516e64e489828b4303fc17f84928b1b03fc76b8073036e03bc10690da899f059477580ff1dae008c014811309260bd417f84cf0986131c0648eef24c628b40758edb0f423b8c3e390d306aa0a5a267c0ff02ca124c17a82ff0c7e03fc76b81b700e63bac10687911b9d124e96381670caa1c34084430385d20bbc7718ee10f8217d2167c35913e10a3607f8ed7004600a408991a701d63b9c8a983591dbd093e10690451dc201d42da41bb8f9a10d20bdc9a31dbd04b63eb87ef041e040e1ac824e81ff3bac081817b1dea0bd476f82f11dc2083c10680ff0c96094207fc10302f63bd417a8edf00ba03fc76c82f71dce0bc477083ab041e0bac77187c1025a031c039820d01de00c43f687ef21ee1f54878828d02de133433e81ba82f70b3c3f6810302f63b8c1738edf05ca3b84107888e859f03fc76c810302f63b8c1748ee705ca3b841d582e71dbe083c09680c7041a03bc01890f70faa0a340b7867d0cfe) (ReplayFast.packedGroup 6 0x11ec4db86e311b9028600980491dbe0b4c6e787c108ce131c32584488093004c17c8dcf00920bd477a80a11dde22a477540a180920bb477082f51dea004c3e08dcf0db622f476e90e3017e19fc4048eed0f4a017e25291f71dd10126031811300923bbc8708eed1dd6012477780630226017c77984db0086032202fc0491dde018c0098dcf0226010c06484dd1dea191416b90e901423b92024c0630026373c089804308fe03240838eeb0bc23bd402f84e309c2099c7798eed06aa03fc48a854506ea0a64002884d0f560122083ceeb0c7e373c23f80130f82178477a84e11dda450c42687ab00d902fe16888fa81430acc0df8ed68027004c771406ba0a6144a024c4671201004e0bd80130c963baa009cdcf00d601840318ed700263b7c775846d014202fc4a683591dce3b941378edd041600f403387a11086434402482511dea02a42dc40bf80d6373c775846d00c63b7c030801306aa02fc76e826f1dc902866e7806b1dd611b40318edf00c2004c1d480a106aa1ce41be826f1dba02fe129803d12e90286772806b014202fc08991b88143373c0318edf00c2004c77382df014101ae0bd812f1dea010c6e7811305c201ac06481071dd61354098406b85c2373c261806b1dd604c6236844880d7373c0358012825f010c6e7811300d20bac77780c9106213847758eed2286212c85f8947007a3b741348edf25fe2822096c1b51db5017e17c8ef509c63bcc02f88310986085410e8edd1dc20b4448586df141503fe0df81c105b903be1358edd0f52203407f8ee7025a3b5c1b3814b01de06cc76d412d8f4203fc773826b1dba1ea440687c7037a03bc1aa812f0a7a3baa077c0cb016603bc82289731dc2498c25b8eda81ff02cc1358edd0196044c1b1904512da3b82024d0d11086012400a924881433b5c0de885c813f185c31d409d8c7e1294273406b81aa095a009ceeb01aa3b6c76b80130a7a3bc40ab8ee480273b5c02187c11dc620c47778113020e3bac23680a1013a027c0358ef322c2018c76f864b002624e4228406b9dae041c775846d014201ac07f89c900c6070a035c46d1092213483e87ab056e001403541079b9e1f0477188311dde0bac17382e51dea3b7c770864725fe1fd44268eeb0156107c20d894281ff044c06588311dde010c3e08ee3142a3bd40648eeb09b202ac20f8eec81df0164822819b1dc23b7403a82db007a4352055c46d249101a60758a148053373c01489f10142029c031805ba5c63b7a014c043022600a4175916080533b6c6e78ee30052130c08980c900b63b7c3b482e31b9e00a414b405b9bf227c2014c2f505ee3b7c6fc8ee6802334ec0188eeb01563b6408281070022130c26a84d3099a3bd47798eed0b2a135c251401181563b6407f8ed7041a03bc0118029022606ec779805b002204b477a85bb09c603240348eef24c6416476d85b71dc501a600881bb1de6093c02d80691dbe3bac07f8ed7041a04c476d81b102dd04c677580691dbe23f40148023025a3bd40dd8ef31f163b8c6e7864b09d904b600881bb1de6008c0558ed9025a3b8c82c8eef1dd601a476f824f041a0772096ceeb00d23b7c32781bb1de60044127805b01fe3b5c1068023005204b40d88edb22be373c4678eee8023016c0348edf1dd603fc76b820d0262083c77a864f00223b9c17482ef1dc63b843f392ff1dde1fd442688848263031c02d80691dbe06ec7798eeb01fe3b5c077809d10621f047778ee3051a0bac17281311dea3b843e7864f13b9083e02d80691dbe03fc76b820d01de0bdc1788ee71dc206f41ac885a80b701a476f81bb1de63bac07f8ed7022614dc29e8ef100b620c43e0824f1dde3b8c06385ef051a0bac17285dd1dea3b84327843525ce0bfa02dceeb01fe3b5c29e8ef10a6e01a476f81bb1de602ac76c80ef004600a402d81b1037a04a476d8ee70be61da46e783031dea3bb4327841f041e457c7778897109241f446f8ee4841f17cc05980c720e60f6c0ba8d6080b701a476f8eeb06e23b9c02d82e905de0bdc7718ee11dea01d41078cce80b7016c2dd82cf1de9016e0348edf04aa0d541b88ee71dd6192c0348edf01563b6407f8ed700b6083401785f521763b84105908b24823b7493d829f07ca42dc77142559dd601a412a8ede86e33bac07f8ed700d23b7c1ac825584aa0dc477a85bb0c96083403490dd1dbd0dc60348edf1dd6083432790dd059f3bac0348edf0c9e1ac40dd8ef301563b64018807500ee0ecc7708eed09be165425186911c8109560348edf03763bcc0558ed91dd600c4063825500ea01dc7708eed05e216542518ef50d22193c72083b284ab01a476f80ff1dae016c10690f10fde095477a82f121723b8212aceeb041a193c12a406983763bcc03482ed1dc20bd477a8075041a0b9c77187c101fe3b5c02d82f31dce06f43df885905fe213c3ee80c701de044c1678edb07ce1ee40de85370bba177c0f342ff81563b64775858b0b2a22dc77642cf80d20bb47708075041a0b9c77187c101fe3b5c02d82f31dce06f43df885905ea3bd406381bb1de602ac76c8eeb059e14dc29e8ef10be60c0c8398eed0b1622da167c06905ce3b8c3e080ff1dae0bcc77381bd05da3b8403a849280d306ec77980ab1db2041c08280ff1dae0834077802f1a76093c16780691dea19442dd826706aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x312407fc5ad152103be0218bb119ba330c63385c70ef2470c17b83e10ded03b62d6860503f62aca073c09319bd03962ed8140817f1d443ac84108153140426040a7877606aa052c7870776275a051c45b08e63b0a050cb730cce2de204ed1710675023e38c92f880cb480c0ac405f893e46ea02dcac10b5a3ec202cc751009312e425f802981ca026a00ac6af24e9004e387870706f10046356823b25dd003e17b927e801b0634784400b87761052004c1cd1ff1001e17586e5064100161b288eb06fe322a001c003000e3b7c0028ee705aa26c2002c0071dbe268c0058355000e3b7c6e78005000602a400480cb1dc603b416b82d11dea3b84775904512f218fc77691f31195002e0038edf002a3b5c6e78005000600240658011001a3b8c16882d51dc23b9c775821d08da01b400587a1228a3b62006c0071dbe000c00a8ed70012003477088a3143100360068ee7000e3b7c00a8ed71b9e001400480cb002208740058ed9143e442a006c00901d63bbc0038edf002a3b5c6e78003015202940658a1f22da1e8451392cc80174a0c047908a800f3b9400182df1dce0b8477a8009015e069c7778dcf000a3b6c05480071dba00f423f87691de6179c277400780060b4c1378ee2800b000c00480e71dc60b5477382d11dc20b5c77a82d31dbe02a400a8ed71b9e3bac00287a1131e256a002c05f0011000e0018eeb002a3b5c00484c709aa134c77792631dea00a47794003802a3b5c0028013000a005476b81bf1de600340038edf0006003c775800924c6373c4548890800b00340038edf0006003c77180151dae00240658dcf00b2435401b8005007e00f486d8ee91dba0d540504003802a3b5c00480cb0166373c00881131a7601d403980a30006002c7708ed922da087494187a1211637543e386a30256023c1ff9184800f003400a8ed70012032c6e7804907ca001c3d3805b0fc63b6c0d881e10b56079a003c0090196373c8b680650006001a02dc3f91dc901260248ee3001a005476b80091b9e016c00381bf03623bcc76d92631dd6233c44840658012005476b81b11db6017e04e9262800f012477180151dae00240658dcf00b2213c87890d51ee61e843f7800700da09442268eea80b7005476b80090196373c03a807301463b8476c844b0fe5012600680151dae00240658dcf01ce3b6c0d887f31dca0d541fb800f00ea01cc471400f802a3b5c00480e71db606c40758eef0196373c02c884f0f42017a006c0151dae00240658dcf1dce06f402d89b10012032c6e780151dae3b9c0de805b0092005476b8ee7037a373c02c80090196003442787a1001e3ba40328037007a3b74050c215001202cc0578dcf0022099c31f8f2b1dda43a47754065802a3b5c77381bd1b9e016400480cb001a4352007cdcf007e0192006cee7002a3b5c001800d001e3b7403287a121a2040c45e8ede80cb0024065916d1b9d003e17c822504ea0024773804900ca3b6c9318dcf00ea3b8400780030196411423f80670f42210c51140659b9e01cc76c80030022044c49880648093005476b8ee7037a002406580af1b9e00441aa80491dbe028403a807700163b84776821d014e3ba44178edd0256431489940a78142002c0018355002a3b5c0de80090196373c0538ee301d63bbc239928f00cd029e05080731db2002c1aa80151dae00246e780110226029c9318edb07ce24c487c40a78012032c6e78473014e1eac42f9164814f15cc6e740a186aa005476b81bd0012032c6e78059109e43c43d087dd0f96029c05085731dd1029e00a8ed7037a00246e7801102263bbc93180eb1db63b8c86983e71db224c40f040a1802a3b5c0de8dcf0012032c05780ad002234ec772836106d2028476e803d08fe16d2050c2151241012600a8ed71dce06f400480cb25c6373a00ac01502f63bac0508843001200540758eef009214dc6e78467098e192c22a40a18f42002400a80eb1dde02760658dcf00bf3bac233806c802b3bac771809d1dbe0b4c024853701421e8442190d100be192c128801508a5017e05087a11dc6027476f82d3009214dc6e7846b1de2192c2a6805f1de502866e7800901962294036409d9dd600240658dcf013a1e844e9409d80923b8c29b80090196373c4218ee5029622640a7826b01da0a647788edd1dda44cc04e80ee80bf134c42180090196373c02c845508ae119c0079263025a213a024c01102260122004c0091dd5004e0d88eda801300440898013014e017c0048537009304e40a1401380923b7c3258dcf00260b4c3e081308013017c03080a1099a002477640a18026012476f82d30f8205ba004c0a11dde373c08990e10012118446540098026012476f82d31b9e1f0421b8ef505e2192c77092ff0fea434442687a108a60024253405f81423bbc00980491dbe0b4c6e787c11dae3b9402f863f017e3bd4236813109a63bcc01480ff13e20d6477f87f121a241f43d089f5000a129a07fc53d02ae3bc205fc05f0c7e373c00980491dbe3b5c0508eef05a61f04089843709aa100c22c846b004e17d42a28ef11dc23bcc2f784db20d6496c410405f8026012476f82d31b9e1f0402c805f1dea193c26a83b31335017e76b80a11dde004c0248edf05a6373c17c81130c9611b41d984ed21d2435c7768ef3005202fc77092ff21a21e8402f40bf9e2a) (ReplayFast.packedGroup 6 0xa0c5f8482d9a16343474b8d169017390c1f1480999ba16946524243848638823f8c7f10bb920163bc93068fef1c4c3fac5290fe9079e0f385231c7d1fd629380348fe72f2462283c7180502a635780a88fe31de43b646dd872e103a279c4cb0dba13ca3f7c779081a180c07486008fdb102433d863a8abf41346818cd90abe32fa3f3c5ad197d1896351862505221a523eec0670b7600ec00147d7877a3e9a3c5c529021114ee03e878a88d714ec23545138162031428945558a4215521cec4cb07391f465878b110cc22c2a3e7c5bf0b391f363b68f8b0edd1f2e075851281c71e0c28386f5097a038c0b5451f8eee147a3dcc70b0e1e195a0b5c4bd02d612e2229c3c108a6016c2838ecb08a70f04567845315361ee43e0c66f158d1ee61e0845315362b3c33487b888a70f04554805b0b4a2adc3a985c108a51efe11291128f7b1cd42e0840c8f73004456544e982ca13a2161c7530eb20c4c11d851d0dda1d4c3ac823b1be648ac11982c28f6f426c84c83b08f6b1b1c8fa417f82fe05f40e68a0689d313a41f6479184760c4c83a86ed0466147491582c389660b0a3bfc7330b8e1dbc97488e08ecb1d4c4e5475f8b4a2ada076c5a501d91bf62d38c168df3171c8c046f7845a08e401a46e3838e3e2236bc5a719410ec61e383b08d7b3a945a146918b5a3de2346cfa914b91a265b285ab14c519fe60c85ad150d154e290923323d6154a329c1cd23cd113e74f8ac4820304044c0417f820a05fa067c1af019d03a6074844e83cf1cdc0f34139847e04e2107c3a1041d194624d89f68c9f035c03646478d3a1af231cc70d248d15662ac88208beb11fc48341d581d607522e9c7870ba5115e357845681cf177c073417b8eee05ea003c0eb000d17ce1cd8a7c8bcf1a9c7a445e187124102295d2910a5516ee01c8ec48b73160c8f445b78e6e452a257c69d095d0b3e3bc82ce8b431a7c8db44698e6611a20e5c69d1e5906060e581808b1b1e14811458b877e4a622acd22f10f1152606b89468a131a747ec44ff8eee13fa277c6ad1d7113b63528f3a88fb1e1c56e408d811a37f2237c7db04f10f360288834819f033c1e6446b836e28ba231cfdd064e3da222ec2f10d1e484a22dc45f0efd028e051845b08d6118c22e8eba8147028c23e847708de3b0223ed03108fa3ada051c0a32065139e355850109af10fc25c44cf8f063dba263c7eb052e2082261c38905331dec14c44938e2e3d42239c5d517990286050912316cd10d63c383bb24760292050c4350ef2028222bc43f1be511561318e9488a7160c71144518b0a4932226c1f70c0910ee38b92a88143028421d858516f510ee050843b0b062cfa0c2c3c70762061488d40a18876113430086031a7e2494493844f01423d3c5bd40a1924e249469f86030c02113c852843b0141113e26e800e889b3a4412980a116f510ee21d8435124a249c225c4370a0e1a9c3c181f10402486c3b590e70de21cd4929443b887610d40fe8436889349944469046887729942d68b4c886f1e0c7ba44358b8247545ae441b81c646a2051c0a32075100e2e08f4e87ff111c02784bc83ab13740ea43f9a3b616721fbc3f70192175c6b143f78baa1b3472143e782020cda161ce1905850f4e21f8840873f1e1c7824387a41a1bd2029c053088d0cfe193833e87070bcc133437f876e0e641a5870b1ea503be1ec80ee85330a643b743758b5629421b8c11f1da90da60ff82ec813f1a7c04f4365865222821b0c5d11ff90cf602f870d14390c2e89389871115004e00986568607159c7ee42ff861a1e1400542ed86321062171cbe70b522fda170ccbf05bf16a468142dd8362078a16dc60b0e461bf2168d2db0f1a486a167c7310b961b443b542b3887e3e0214cc77b082610447c5876c852f0bcc8d5428d805e00cc4bb844684af014c8cf4255809e467a129c7310edd093e8bf876e843b456414c40fd81fa395a107c1ff02c108361c7825f07aa49b2105c6830afe0eba0fdc635236e186474c41e78afa155a0f0c7330eee1db2002c005073e0704338866b1a0d07061cf81c11a1d07762e192a483871a8496441c18c520e7c8ef41bf80660a5414d82f103c906ee24f91b4836b0e6c6e841a78afa121a0c6c6a7242d05ee35d876c82df1ddc185414ba5f63d0c343843b20ad05061de929306a104e631c90b282630edc912412f865a0e1c090834e81cf1c7c07387f9025e2d4c3908ba710ca2aac2d68c8c825f039c3fc871f0e422e9c38d87790eda1c746618e2519821dac2e689e713ca172c1ef80c904020e3c097810b02c6160c3388c56825f1c8438f80e70ff22e9c1c7871b0ef21db41ec8c250e3a330c13183c50df20cf44098837221e0faa096c2630cb104ae31b87592391044e18986a922a1023e357808e820f0ef411b8f7a81df0edc19688610706445c20840ed8b5a2a12073c71f0e3a1c8402180ef01ce1b0436287770d862ec466e8a051986171c8e18c9d07c2032428880ec81df1c7c38e87210e3619b433980ef020e2eb466d826323f9041e38d866d022619cc39081070b9a10341f081d122fa2e3c2bb85588227482c4ff41078da21b4c339866d00861c7c38d8113020e171c3b48cc118ae38ec13190de8227010c390917d171e15dc8278488820f032428487790b26041c6608abd18ad041e3bc86f70207)) (q (ReplayFast.packedGroup 6 0x39c4278871055a21d62e08203086d21c65e782ad0032257c2e0844a909f213c5ed486d80321bfc38185c122ae11f496d840c8f3316b453b45f9803211f455780a509f24b6a156c5a917a509fe1dd91a481cf421c3cc80e70bf209fc6248bcf189a315456f82ad0d4e1ddc1608f05151a2ccc0b482290cc644147c68c4e90bb359c5ed430d8e161c3c19782ff82f6422c257427f81fe1e64073827f0583206400c87770d4e0eec3ad86ff0a0e1cb40fe8aaf0b9a0c3417f8769058117e63cc83410bf2191a073c7990d4e039c6268c5510b7269c3318559189d191e54685a71891039e073827e8bf31e6407f83418eee034c37f831307de110c10b834107230a7470c82ef0ed90d0600c83c10eee034c189839108861c0437f86a70d7605ec323828f0de223fc3b540e78f32216c42e85f918ca16946368b3715c6039c1a08c688bf31a9c3bb893d01fd038628386a7099e181c8d480e10bf205ac010907a90bb006440c85070d4e1ddc35d86f110ba17342e58f6290bb1aec3bb860522d21dac39a904890b71e6407f85070d4e1ddc04c801506263b447e1910090b30eec4a048538b5a2a623ccd0870f3121461e3918e8f6b1a843da40ff8b4a03fa261c01907b2130a427cbd50cda2f62425c329075e082c41386b110f61fe4427404f809e17e2077c73501dd1e663cc8c53189a19b462a47cb8d5e0264165479998ca1694635866d18d91d1e1bb86eb0df7006439a8857234e1daa345c49f143616722adc5c10e1a1c1c2cc868b0841150e00c91748a8300642e0874b0fde108228fc2010e8510862e0924e86fb00648e643778d3a147a1adc6c7214905e61d0840e8183127c35089990b3a41742948178815f1704982408ba54a093a031c73104a61dac1e286b1075e1bec34140618c3a1b1c34a87512149009e00c8123252d00963c1909c804703ac8a94019804e00641d191cb0033008c01383a100c609dc00c823f0e2e00944ef85a90a861e1c925905a804b008c3a340198046216c013830f0742018c13b8019004a091401383a106ee1d1a011c027015e008c1cb837706fa0d6a011c02310b6009c0318019004a0c3c1d0824504ed008e057808b004e01840118019074226bc42581f50249022e0138063072e022a057c0af0182009c1cb837708420d6a060c0af004e0e5c42d806304ee08fc06086730ab50e2e1cb83b70f0e080c20940c1804e0c6c4dd8671004e0c6c11f8a30815f157401380af01821f2c3c382030af6181442985410216009c1c585c110a2269443688130b4a1e623e5c0c11d651e6648d911912cd030605780270b0615f41c588510f3222b440983a10a86009c030835b03ea056408585a9122e44644b040af818202bc2c1835a815f216c0138859063602ba060c85b004e018c00c80250776217442980c1061e09dc122924b0e2e13aa060c02710b6030418d87ca90bb009c42d8063003200943bd8853061e09dc8a3824490b7009c03183a104f1216642980611c920562429c3a1004d1086013839708410e7e350839e86b70d6c2a1479b8f0a48aa3cccfc70e81155e3508f048a83009c030820302b113963c383bb21e9135e353836c87a31aac26b4377804e01840fa8376874f089428e424b8b82093a020c3c71fa6411a013c041071e0104013824b07a20e9c4df43d18082092c27285410496009c49b87990d4a0f442ab851f1371155e3cc806304ea089451588111d5a157401380610f364b2c4db860f1f6614542ab479b804e26a42b385430f06141c91543d18082092c013893707a20be4137879b106e0fac1e3895c8f37092c01389370a821e640cf8609064a1c8440988a1213614b44d24799804e26cc331922f136d1506013824b137615042adc66d1365150612580271376018c3338541136d13961cd89128497092c02083a709ca156c4e789df0cda276a370c32510fd156e020824b09ca0e9c91789cf13be198c4ea44e580820e9c6fb806313b6277c333854113a9108e17c83ef8782026435782cc86471e6c27286e08497215448f40bd8ef24362045c23f04ed01063cc83d110a6108c2a1855b0496270c38f808b00c201040ac810b023e245c85589608083150c4e18303116620f40ec8041122e219405e893a8083150c4e18303116620f4045806306720fbc02082f9064624ec8f88eac8ab7108c2a187990ab640d242ac5832315214e42987998b52150c211c4230843160c1bed18b08450dde08f81588647018c030837706fa0f1419184210f31214e8e589de8847215421189a510b6214a211c85510a6042c8e58e87004e018448989a502c215742d485430af626a4211895c90ab269442a88591349216e08f885490b307dc48f48558b5a2332429c06102b11d1e4ef85ad11dd02be06080af22d50f4642a83d1239626821e8c3d110a626721e8c3d1245e265a1e8c98507a2198c6fb899087a326843be885507a21d1a42ac859133a48bc4cb885510b6198c4c8485b90b226746fb898490b32154429c667132e1cc44294855874e2682429c0630cda47f44c848518e3e1c8449f484f8e4e3182426d2db05310da61d08368909701840af421f8d261a64178821e9093207c9324847887e497a2abc7330aad078636281e08f1b0f843c642d185a24b6c0f04845864e204c88988a1044a18240cf483583561d64260483199e6) (ReplayFast.packedGroup 6 0x68c8ad84550e72010c72590df1dee1bdc38283330f720f343e18951000e1b4c0f9883488ab1b44096408da2b6098c39c80430ef60f641d286e909864c1c22a837909c61d640e98897011a0322097c23d025d24ee637867319e924be4978cac9273480449bcab90b5a328a498d2010b5a2ae2497c5ad1585249e63a89258b52314a491cb330b4a2cda176c20505d921c6425887092430e8421a491f8b5a314a48dc6b92439245e18d89158d4e45420bcc20302f115562de8554922729a42d68b8a92172e2c2d48b9092130f048ec49078d4e24f2323c78703fa002a2e9c7871e8910d60fe854f086a174a07fc0ff0c8d240e5c585a5171d1b2e2d68c54899f133c54646c98d921b2c064408b878e022a15dc5cd05752406353855881c303840c648ff8d761baa47ec283224d23ee754876c91eb463406447ef8fde1daa479c30506220322158c771038e0ac2477c5d901911f363bd83fb0f9923b61ec848f116923ae2e686d50ee123a695790b10b9a1032473c3bb098523968588a2091c3238463a44239d5a1c8411284231ca5238e112810b107a237a402c3df100923862d18c6a8f6b127c3da45f9916620f4456882517a631d460585f91721237e91e8f7107dd07a60b1815f03d2050a3e5c3c10f9500267e7824f00121dba466c8990b2514ee18c88cc899f2a6c2b18a8e870f1a9c28384cf070e181a00cc0190a75213600c884c8fef00643fb47f580321fd23f7c0190fdd090e00c824283cf00640f343cd80320f323e6c0190f991bde00c86f681d300640744435803210d21fbc01907ed0a6600c8298870f00641c348d980323d8a0a0c01902810a3600c828c81fb006407e45938032164a195c0190655235600c896a919f0064490482f803220ba034c01900d1003e00c800e8d0f006434348cd80324572465c0191ac522f600c9300916f006478a42c780320b1a183c019060d22d600c92da916300644a245e580321792454c0191291229600c921a829700640a541f3803207ca2c5c0190b15228e00c8f2a8237006408d489d80324a4a44cc0192311225e00c92808b1b00642c648938032396a448c01922f5223e00c8976911b006447241ed803207b2442c01922bd21d600c8c4290b7006483b483b8032469a201c01922c10b4600c90788193006406442ad8032413a01ac019006906ae2e0899881cf00643bc91e280d7421c0738c4d00d63154353885a81cf039c03581ab107621d442541ab803220ec03586a701ce1ddc1dd905d0eb64b5c37f8473055a1e5c168849b0a1607e404890ad00a606aa156c0e700d61ddc41d86a707761d6c18f834106da21d415685650b12100c2d48c7315ca2ce414182291b364acc6bd483b81ce01ac41d844b109520ee07382ad00d61ddc3538341127a112c0dd8403110a223441d48858eee148439985d1254a2212446c5650b5231646398b39111a145c38f9050911b3f7462c41bb8d4e1aec24f81bb0386088438382ef02f5112e00c85c10e96112a18fc01907761ddc35d869d126648b437f870108e605ec721869325b6165418f81f921f62882445c8e708412216662824e90f30e648e5487190e2312a191c729064521b60b28424909716b42d48a9280d7421c0354365893e1672191c5850a81022e141820a80d70ab4073832306ca3154045806b0b8220ea035cc5500d620ea25ac6af210101ae00c83a517320ca43bd89c108fa21b43e78c85096a182c27c92db1ac601ac3b8870915da1ac44e3899902ca231c644408b98aa022c41dc5a918ed022e62a808b0b5a2a6a045c0190ef2170462a89c11076304c5cc8329078e022c576887919121834141884b0416145c35887f918c121e62e0849f0ab626642ce805f0e124904206484b8c1a0a0c425408b8ef2170406990610dfe022a1b2c0e710f2314c442836510f2314c19182ad01ce21ec00c83a5172e0ca43bd89bd08fa21b43e78c83096a182c27c8d6325b601ac384877115d6271c4cc86b102ca231c643436590f2314c0738365110b170443d4365855a21e462980e706460d9443dc5a918e914561f5827d05f2110a1b2c3650aba158c2a0873318bd0d9600c8779182226f41b28b970e6a108420682f707c2462400282cf0b26214a1b2c093209622b441283b1208e059413e89c7067a1454643860d06c921e6336832289871cd426148718b562a322fcc3c7208e0fac13e82f905fa110c57244b584061d0a191c0e7189a0c8c2018c4d136a170443685ad152a0eec0fe8aaf0bf2174c8bc84b523651f3e00c8731059e358a191cc4d0806006415683231676039c62689b50b821de42d68a950f9e20ee39a840d07be0f848c4844c8f9f00643bc85c1064e31fc4da8b930e42001439882cf1c8a094c2a0824f0da615740e685932152167408584a900110c8e6268323080716a463743238e32303463e8c4d055a1de40478ae705fa16b454a83bf229231ec1418e1110ca2e4a156c32310e2039c5e782ad00321ca4239877512be1704283872f0b261e62191c871179e257c0738323055a006439485c10e5e3a4423e83dd1ac6462481787cf155e476a191cbd517b221c45e780e7055a00645e587150eea1ca44af85c108061cbc74886b1078a16b453b80d315b20bf419183e12312164c167866117ad0c8e00c8bcb12be093c06283eb0b260c8c41d4871979e))) (q (q (ReplayFast.packedGroup 6 0x4c38b861524ee098c2db86ab12c125e64bc8667167925e65a0866b16e904ae0b2914e816f04bc1c78043047e02dc09581190d0d1a16141914f17d21a124bbc893090925d621f91ac92e704d44b6c1170be125ae3c3905a91c308fc7bd482f8566004a214c967105e10a410f42ab91c2199c33982aa91c32384335863892cf0904118803492c3010c9778f43048200d241dc1530c01180e20986031076181a4afc4f90c091016202860492bb04d492b815e908315bc81f479b808600d4343843d1081142e021863d087a223a102c50b09f60322096c31b0f35004e0218013025a1e0c39a872d129e08124adcc910b4a33024abcc930b4a330a4a7c73507c217343b741138f06044a49bc5a518551efe28687478b061222231c55d070d0f3661c866b181904b63df83cd126e004c3a3812d19e233cc651871d0c1e253c66488651e72145c5f8846316c504b63df83cd126e198c652894f1996219438f8bf3025a2d924a7c303002525363388df4879b0f340098043129a1cd43bb910908e6237446c83e10bae1dba4a6c0130f7e0f3433187350eee010c07988dd0d8623641f0876f0bae25262d19182879b1efc03586710cd60f3249fc6b125d91d1e3bb80430d3a1d1a49bc93f126e24fc90047478d761d1a181c6a702de1ddc021878d08d2236418180c89287423c93b45678ace250a4a2c5ab1545250e66585631949159e2b3856d192525065b285a9169524fe33187bf127e2aec2d68ca4927f198c3df85ab0b522a8a492cc310b52307220dc7830835247e64d85a7154124061e68cf091eb1e1405f86ec8443088434b48d5a14e328a457c3df019122863ac8f22911b024406442558972095425e487598b6158c626484f8b4a16a45f5441b8d4e106c48a438780861e0c1c347bf80261e4e02189008deb1e0c3538f6c86671e0c48a43038a161bd2102c8d91229015e1998b6280271cf40098303000a081402b83030def198c33686f68d7b16a467d444f8cda113c315cca90b562a9a272c5ad14cd113e33683d78b5216b455f430384c6004c1d49096814b2b24049c5ad196d004e02b866d014a198c65b80a500ae19b43318bff00ae198c33680a519aa004c049812d23f621942d68ac8825b145c2b18fdd0c5622b2052c0a50026015c338812d00d5029602b866d0ce2004c05281830f7e247a052c44f0026015c338873d025a02946f5412d87aa010c16782ac814b004c1ea838904c6015c3368671008604b405284e507ae0c643c980c9060648d2227c01300ae19b4338844f155a21d462f462b90260c9c889862b1141113e00980570ce21cf422788750f2621942b1884f0d79113e00980570cda1efc227484f802621d47ee88ad102622ac02b86710e7a1c7c3c98517109e444c315930c90eb010c40280e68c7318e467d401380ae198c33680130def1bdc67d473b874a138c37446f78cda198c31cc5a9196d17ae2d18ce88027015c3368671002631d43368671124903962d68b4e8027004c02b866d0b5616b4654408d969e16a45b4401380ae19b40728abf155a1c7c2b3873904c60e3c3dc804322b609dc37b8a59157e068c00982f921d6023456692b315022a2c19082831ca603ac2f5900081cb115402b873904c60e3c3dc804322b609dc37b81a300260be419080eb0cda039409ecc210b5230d2072c73d0cda157c0728fdd192a16a466640e5871e010c13b88b3107a04f40728896827b3c3c86f40e580aa1212007c201001d015e02b80e50e7a04f400282058aee1cec021850e827b081443a805701ca0e3c0fb813c8a1f171c3f74205840a18e202bc50f00ae21d656285ad1961143e333820500ae143c56143d587aa0c240bc450f8cce16b4656420581ca010c16788050a1e0f641d285cd0192081442dc3890632103a287c67300d6039440287790a1d0ab62c1877905760ab447a450f8b061ce4021826322b60e3c3dc81a304ee1bdc19090690a1e181a2e1c6070c06170c15648358b5a169455840138e72004a3dfd15b04c61ce4021838f0b06068c13b87b911221bdc204816320d2004e17482eb00251ee619a92d080af039439e8057000a1efc3dc91248fdf1de43f747bf80ae18e633380e50e7a00143dc8ce30cce18e23dcc7350b06150231cc5a51959015e3dc8cd104c621945b7912501ca1ce42e08541081a157431c83c517f63f744e388ad02ca015a3dcc67301ca010c40280e700d51e2e2e682ac8da316945ac432b8b4a2fb2073c7790b06039c15d82ac825b0eec0fe83890f0e104c1eb83d508320c641568aaf10b604b2181c63922ad0396021830319ea24ec3338cf10da23c6c096870d19461b4c07285a519b617444498e1f090a110419546d18606328c181893919ea199c678886516c6332479c8fdd115a204c131838f04ee1efc5f845f182ea1e2a181c3030b5232c2261c6d30da20322181c93906060efc3338043203e3dec43a915b07990c0e181893908ab0eec02184c2827b098c39c8043027a235408e815886070c0c33383cd8b5232b2181c30312710cce2d48b48860711541318043071e068c2f883030aba15b42b38333111a26246484333a4da3242181c38f04c619cc0358277044a068c17c845521d6010c19983c507c20f7c064831101d64c241e68b2301422d54569830320360aa21e6c8af07d50cce1c7826304ee) (ReplayFast.packedGroup 6 0x37ea319c013121517c62aa88708b6f004c489455580c619ac420866b00c615542f889410cd619cc03186390026018c3bb866b0bf237ec7568225033e18242ff85b7048117fe0cf86a5211917e65d085a9177117c63358671195a16f62d4894c8aab19ac031868900c60d8433586730026133c31c84e50482154e3908dfb1d5a1d0408788ad1166295c53f8a89104a20f4020424180c632d460e82410d222f8a272c6a51e860c6c7568225074209cc0b78266899f2e842d68a7286c319ac338892e850b170414242ab81422b5c5988691164d04ae8558741021622b40d2882502550a16329840c85030a142ff424b8f06010c1b040ff8f0a245a031c0630022018c34085f101fe092c6298adf18a2004c5c58b330f720894515881710020a0460282fd05522f3a140c24b01fe2ccc0098b8b0f720894515881122063ab40318043050221bc56f873d18961594417886d1f990a0654688710b4e0aaa125c0630d0203fc2f8867300262e8c0318043169e092c3dc82251d5a15742b48c950e6e143a125cca90ae218ca10dc717050105764748173049503fe07f8063047e1ee207fc0ff00c617c432084e50026010c2d2815d04360aae2ae87310a1e1504918421b8e7a08d4653856b252a0bf428d885c82bb16942b1855d0c2a1c5c71b8c5f18d61cdc355925f088a155429091e125de04dc10d88a281ff018c2f884e501fe1854021815d0b52248c155902a82bb018c2f8864109ca03fc00985a902ba18cc30a801300860aac481415d972217e482540ff8e7a004c0ae855d109616b407f84cf0b7a154a0aec15d0b5a18cc53444e58c8217c403180130ce61394416801300c617c433984e50c2a010c2d485a516d20aac5af482d8ade19cc2f88063002616a42d287ef0c6618540218bb305571aac15585c125de427c4b347ef99fe30d45dd8b030d222fd2319c88d1d591396272856f0c651906031877b0c821fbc1dd886a8fdf15bc467464191c617c403187170c821fbc416464191c62284031871700261fbc32082251d5a242a471c8a1119f010c42580ff0b8211f43e748a191420eec3bd886b00c5228633985f100c6004c45048bda386171c23e88b491431394319c633111b0894320486f8e2e1fba417c73d194e453c42e482d8b5240aa3f7c6ab12d51ee632080628c673ab42d68a748c632e742d58a6a8c330be435888a08be3018c02188bc877316b453740e38d4a10f425180e280c7004c39e861900d619c433987b90f2620b46588bc100c630ec1dc86310d5e2dbc38c83bd22f218ca1dccb090d222fea031c06b0ce619c43c98cb10c32334439e882d0f721dec1d0806307720c3c20c820303ea17c2031c6730ce22fec584877b0ce619c40098bc10e4e0a0c2d48cf50e8222b42d28825111233942e080628f7319c43b0c5690ade3242348c2830b2118ce2d4893a8c630c94390904b0b5a3ab485488b311c62b1230cc06b0ce619c439b80430f2632c42d48cf50af6143a2f8d201127516de296852e885332c42d48cf486f719c4035415d8b5a296a09fc5a5175d04d65ff866b17b102de30c82aa802704fc009873d008602dc30b869f0a3a16847c78f430c2e1c5c39a815d066a495c1c7813506f6422c0af81590a7e1b34007843f0b11057634f86170e2e10a205bc013016e0572285c66b0cce2baa25cc3c1087511361e0917886df010c46c85b684832b7c3358af4840f2bbc57e415d80260574103824104760e3c39a871700861aac8bc836f0c6610f444b8967026a495c1bd815907b207dc1e1436f8e2e1aac8bc8779129e0e3c39a80430c6a1c3c30c8687026a1ee41bd825f07b222641e184b9089a045c2f8907a86c30d840644207802621bc0ae8779129e0e3c348873500860a1c386870f040e097c47d83d906de142c3188761119e03242e5876b09ba13843bc844d008605fc3f7860523b6054c08447618ef2253c38b804322f222640bf83c303ee181408b85f10b9622348d4463d8b9603220aec01302ba10fc31e83350e6a0e3c09a837b07c21ee412f815d008625da31ec0130ec20904021863c8ec320bc0aec76102b918f6343863c8ec3004c120873d027e16242b2838f00861d84319868725a604d40af811710e11d86009873d027e16241c787350e2e010c4ae863d92ce0aae21e925e840f0e3c13b415d80261a4439e813f0b1218f4143870f071e1cd438b86ab02fe04d43dc92bd04be0f641f082ab12da05743ad87611efe057a0aec0430786233c0648207223a25540ae48cf862209ea31ec38f0e6a010c35287770c7a21bc12088cf0d0e04d43dc92bd04d248ac0748160919f21bc12086a51e860e3c39a871712ba1e6a437c6a50c7a1b0c4b0838f0e6a010c0cf886f0e1e032437dc3e111e11a467d080128d1b185492f42ad855a172c3f7463d8eee010c37586fb0dd916de102922a86071a44346413f8606004c21f813e8a4709ec1b182748a173e04009430380261cd438b8043027e0c0c8e185c71c3e142c1188967119e148c1b5921e8a17387c0bf436191b214449154303860616dc1b082aa82ff1aac285413f827e1aac009413f8026010c31a863d0c32259c09f85c71c3d04fe009863d0c6a1c3c38686190086259c1c78735027e0e041f083df06c2387c2ec80c913064a1c084903d02fd260e08b8a9c92c30f7c36292ec8b6f)) (q (ReplayFast.packedGroup 6 0x4c03183d702120e6c08b81370086009c867870f0e2217cc3f78cab08723bea09bc1b5219e0e6c1d48269023e07d40d3840f0202056208bc4cf0b52490a084c06307ae15c409f804305561574826843f0d56497c0a5870d0e1e045c09b815b12da04240c981fa855704fc2aa856700c60acc22b82251d5a0aaa2b3c0630ace0f5a1bec8a9005e0df22bec779232115c642a80628ad7170416787791c8a1b4c2c945678ef6451a2aac063047e0aca2a9cc3b0cc630fa231ccd10cc633520b0c16101ee26020e8c39b04060e2c26881d1135d04c611e8121026103960728a66822b118c33381148a172af403143d783ce0f5c3a3806289df1e1c101919089cb1cc42a044cf99ea198c67d44639592198c56243d780c614040f3c13f00c60f5c1b88abd03cd11360098bc10cc62f121ebc371079b199c078c0f10b5216b455d43b9a60610520d3c737034d0e1e26d84dd1015079e3368938834f010c0d386210872110401a813703cd0dc61eb862a86df470c52287f886c32da42b68b4e85e71c7c3908baa81ef058c07b816085870c945c2427380262e8c3368b9e846b4134336836c83c3176c7ad413f80f6018c3bb883881fb183c463407b80f637dc031407b80c60bcc03d80fc826b04fc5cf40fd8f2604d407e8360826b03f409a80130f2608d4179877700c6010c35380f311ba13fc49e86b105f223643a088ad1166209441e82730c9a0fac0f085a905f509ce00982350e8222cc41e88ad11122094331892507d607842d4894916962f8c65a8af50bae1a120f0c273078e0b0a07ec79305e6018c009813503c215f423487330eee010c353850301e623740b7848b0f762364137826d03e611042ed813b02b63c4c66b80fc85e7018c3df82f285f70bec5f0436186da198c2b341e18eee010c399846906c223641278279052e07843ed43618afa1b8c61b42f380c60bcc2ae836086db3ce446a43618a061222179c1350eee018c00980a511ba412c17c82f285f72e7c6578af30cba306a179c8b3107a029433f92cf14f10b0e5f8866317e508d638e823484e7004c5dc8663176d066e18d827b04f2066c17a82f311e9009e071823d045e009a09acc9900c503fe1cd837081c70efc8e7835302462272013c3bf004e22741a640a5877218c2049c2010191018e03180e3014a1cf4002823f026a038c049806301fd05fe38683468127018c07180a50e7a001411f8093026b010c3558f81088a162a049c67301c619ac0318ac90ce619ac04940e3814a04d407183bf06c1038e16186a500c6029413982fb0f061bd436286c3047e418c1b7819f02fe038c0bb870d138d0bee09a8870858701ac09ac0a500c609cc09a83bf0cd619c400986a7204a2efc1b682fb0aba15c41c3894c84e7004c4018237062641141cd8272846b1c7c3908ba8826b19ac33880a500c6010c353812b026a4b147a1879b066222c209ac931195904ae02187830dea245436188d90b9a07c421b40a580c6029409a823500d6190438b86ad0b5a04ac1e082c30cce45e443d42c380c601ac35685ad02560f0438b9179058508d609a80a5046a0f041b0d02500d50b0e2d48c70846b0294089823484831aa43c8423590e204d605280630ce219cc33581351a0e32dc38b86ad0c7216b42268ac8826b029408980a500c604d411a866b0ce20904656424b84760fba11ac23504831c5c3bb80d2846b018c2de4135814a018c009836105860c4c11d84ef208a09d207fc4cf0c8103c64a28ca4814b018c11a80a501fe1574078838712f103c639f855d00c6118c12581350c8216b409589210482199c2858c8701e23042120cc8115d203c4607412b952e199c54c40ff814a004c11a806301fe02844bc8ad116262c743488783122e2ca207fc0a5046a018c12083cd0c82018c1258721026a04ac07f865f0a5a199c297860f190d04ae031824b0e4207f41dd84e50cce142c0958c8689cb32040958ae8879b08d412080a500d61a940b783cc8483029403182410c82018c267cf0d0cce214a09ac1350cce2f5a125c013172a199c5cb4241814a08d43c185b704822b7c5e78c510d22245c6024241814a16dc390806b0f32197c3a088ad0a5a211207fcc8115d22f5c3488c0e814b08d403186730cd602942ae856f070e32da052c0a50cd608d40318013014225e456a8b2516321e0c3488917165d02963358673046a018c05282410e4203fc09a8b0d1a221a4461f81fd077604aa07fc24101fe092c17d43cd8f06010c37a8507122a1b0c2c985cd11b1092e352816f0f06004c0218dfb1d5a042c1129075033e1c1c39681ed0496173430284b300110bee335867100c62c1c6828bf90d220f32120c66b0ce619c4031801300862e845df8bc50d4a1e0c0b785a517621bd428385c10d86164a052c66b0ce6018c052806305f619ac3388013099e32b42728240899f37ec2a9810f09ca2b0a17dc66b0026133a11ac06300261cf42aa85f10e7e4a545a3823510ba329c438818301e215ac4b786411c6e15b43338c7081e30a0c1929047078e3844413882505f6424440f8837223223441ae83ed0a6217a407845f18aaa17c459985a9167117c62aa85f10c6601ac0318dfb1d5a08942ff86ab0c6e1824297852d0c83313c3338c528bff3ab4112806b033e1ddc304852f0bfe190456f8bcf18a21a4460246418a5a) (ReplayFast.packedGroup 6 0xe541db85d311b607441fd83b703f60e543c3807b0af6180a0e8c38b03f504e6969891d25c1038e3fc84dd06dd000e32492b908c2381400180e3030e3d1a071cf5708c23d6203dc87901c601ec2c487870201038e1cc84d700f604e41ca843503a210f406880e283a304e403d806b0a9612c43bd893c827304e40ea87870aca0742134c11f06bd095e5d285a917790756080807a83a34b4c035410183ea047c08041a3916a0ee20b0c2491cd1012e15e804a80f705841ca827b0262058443088db210a227419783310e1e01ec18792b704ae068c1bf806b072e07440ea80a284af027c451919c8347228c8dd416180f60edc38c81610f0a48b20b0c22f02620e5403d83b702c209e412b81a30c66236c0ff81ef026e00c413480bf05da11bc82282f502bd0bb6364826123ea1284064426985da0e0a0d1c3b7072a08bc12b823f0346001212bc78125563eac3084161847e0e4c3188161040601ac315800482c318c41c98269047e0e540b1834502c21e1c1fe825709a2144c2a5806a84af08fc30f800482c301ec1cf83950c62058c1a28719047e26bc1db841302c20dcc12b83930aca4b4c4384631872601ec1cbc39f0b110e4e1c9839710e1154606c806c872f01ec1c983b70262236c09b81d5072a40720eac1d503c90bb636481e484933f942338fe883bf0bc414a415f8d2a1a5c03f854280f70e5c17681df05da057c1cb8785076e0d1491b8551118a0da40f781530e9a01ec02d415f872e1e141db834d0e16092408081ef040616240af4101872e0edc080841282bf428c0af4585a02a404c2308e8c85db16141db83950716080c2e9830905da1e1c46d83dd11da226431845858b0a2a921ccc39920e1057e97b815e8c670e5c1db85d30dba16240b046318b9618122c2c0170b0918ae134865903aa152a30fc73921bd04061a6810102b1184613c838308210bb63c382ec8b0b18441db8585043601aa2c2c3b707160e5c46085850726174c10d8005059e0f741e2861f0d6218ac2d687c08c5732cc4f18be7174a18341838329041618861418af88c3f1cc421086138c2616b43af46138dae2aa22c2c3930fce2b3a1c9c3930b0a0742308c87900b5182617586d48bff33fc2d48cba84271cac10945f98e6a15022f8c735084117a637e8a828bcb20d448f451f86d60b3c40288990a3e03222edc797084a126c0ba80348bb30bd43b645bda2262e022dbc23f244e15f22d1c57b07ad16362d68a54815310cc054458b9852397a2bec39b2445059e30a81668aef1c3c198832f0c7610f422280348ae33fd48848e1a8ad332542b48c528adb1d8443a43cb8a0e1d0a1aecb1f0b522c82094c3cb02520d722b5c8d90de1159e2e08e448aab22c411f870f033d106e20d82d08a5f16a4595452d8e121032211c7830a0e470c2e384230dc64602293c777120d143e8e187790b8e0dbc06291808a1715dc1eb80bb06dd13ce2ed88ee85cf0b9c13344c78e9615aa211c77920510aee3bc82ba87af1ccc28743a981be13ca08dc02b02350e7605b888e850b1c2c14243858a0e3f821b5c779129d04061b5810086fb0eec2c6428d85ae0e7208dc01f0519038e08d80e2863730cc2d48c1e859709841828270853b0b34165830505390bee0e6859c850b1c4414289c68557236c18d88c507360edc77e86c10fd60f6c44286ee84e71b04263865884572ecc2d18bba83f72a741db88db0262194409b41b9913218120dac32d070a098c8574193832616b42d28a6c83272e6c2d38a6a82db2f742d18bde82b7402454f413f8ef217049758742826f0e6c44e837c82131ad42ec88b480cb07f486580f91441018e5ff866317f5005e031806512ea04243338017002617e42858064821b2edc2d48b9e80cb004c03181090cda005c3338bbf027e010c03282730b5a29c40da813480cb004c084866d002e04fc5db85a904e5005e0ad81090cce19b409f80630e7a005c2b8819313e5005e09b83d70306056c39081090cce19b403180130ae2005c5a48cad1d5a37ec3a082250216069c45688b3104a20f4023864d11be0bea023c3bb074207d403240178e4216942d48b631426285c6798ead1bf61d04023852d021a22b429788250c26184400b87890fb21f941158bf11062453c8cb81b902d9079e0fb857c836b14042b5413782b604fc03181fb036a064c0da81fb02b61c84084866d00c6004c02181e70736433c09b80270c9a412c1d488ab048e20549328be1109e08d630f84390a4e3bea0dac0630b0606d41eb41fb82b60424333866d195a07ec2d48cf083f7056c09f80630b5a04542c181b5873607dc08f816282cf1cc43fb415b80c62af403181090cce056c2aa8167087e1574243416785660894756894082b725d40314109827e004c084857102972eec2d48ba2822f08d40d384cf0ada490a084c063027e15c40848117032604fc0a581b500c615c41eb8109022e1c843a08167115a22ac0ec81a71026056c2d48b4f184232c42119130836b0f5c0fa8063027e15c4084811702ce064e0d3823482cf018c09f857107ae04240a581170e421d0445688ab034e204c0ad85a9169e32c432f8f3d021648f457b415b99fe33d46548b69199a18341928fb6829704241eb8571027e018c08f839b219e1c44385811702ce0ea417a814b0086157411a81630bca12220a5c571027e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c387832f0722079416640498d4e1ddc35d8933040a15aa014c0290736013c196873501361a9c3bb871908c61944239875b0692028c08c8121009202b446c803504b609c2051c463013600a40bf807f0aa9012639a86fa80530e6c027832d06f21cd404d86a70e32428c9048321045e08f405180290f1a031c4a180ad0091031e35387770d7624cc0af40a38d4e06ec3288627015a1fda014c04f0736482411e822f01360c8439a832d0d4e1ddc38c80c701c200a407990ff02d500a62c4919f00d6028c0148e99085a12fa070c32d0e3203842c183ac818f1a9c3bb86bb018d013e02580ed0136108c076804f00b504be1c18c22818f0bfc375404f81361a9c3bb839b0e321efc2838819031a155402785c1050a1d0c0f0834f040208f48b38344809f20642aa8719031a141c3538777009e07841a185cd0b96236437886bb0ec643fc12a404f8a0e1ddc025830d009e179c1c280c7006200847e582bc818f1ddc83d84a3086e031c36182b0809f20642aa8719031a141c3538777025e00c421384bd009e0af2097c44707fe08f483d84a316ae0d3a05ccc3d17fa34246598bc3073234347f887250652380204dc09b0e3210d2024c759048600d40df842f0856012204dc09b025e118c0c984308137026c07681d5017206262d683e3159d02e66598661197d026e1cd80ed047e026c231805b023204843558779031217043a581530d0e181431d84a5068e0fe42ce8709039a103204dc23f06a61d4c355823f0e3215f42db87110e161c3c1978331087a111404d80b888c703b4309419b8336474c3b64435877a1abc8bc843181da016a211c42300b5107639786d487931ddc35d83c902f50aae6868d0f1a120aac81642ad8b060ab2155c2ab1a190e665e18d0d17fa1974585430d8fae0c341cc834e87fb1a6434986cf24f105fe11f817f033d0e0e5d28ca1192e32e46598be707061464194882b05b50e0e5d28cbd15f219745f3417d8b82427c388870b02f9099e13383830bb10f8e5658661158d02e601a80b9091e23ea1e7c5cd07c50d2e0e3876e83cb1aec3bb86f109521a4a0bec77902ba271a0a0c2952116030c06386cf0fe21dca083c17d039a073c3b740ed81da08dc1de80170d460f3c08386c702820d2c3eb81e5024222720a0c0ed002e041c36386250c3a1cc435183cf077a08dc38c81e521ca09b416680970282495c01a410781da041c1de823707360d2c19780fe87f7175c95243c9a3561daa076c0ed047e0ee628e8016876f1ce413183c882d71a9c28188dd063a05aa070c7830e32149c2fc80e0875b206428386a70e6a25848bc836b0e5a467c8ff80c9085a08043a184a281eb13841fc40ad805a01fc05692d901ea05aa0dfc543037d078641d8e1682bf081437540ed82be03b400b89330eee1aec23481e111b20dda0afc15f01da005c1ccc6bb0d3a1ddc375822f03760bfe3bb86bb0a0e13ec17f84af0e0e05ec894876a85ff49e484580c30bba45a20afc0ed002e0e6c34e86bb05fe007c017815f0f8a09da17fc69d0d760bfc1a781210232057c3e2900d05290bfe385870f05fd0e5e2b485630ade317a1bcc73507be097c1bc42979f7a10bc3cb4223921e176a0c9c193044503b600980ec84471ef41b585c10be20f7c90383f883271cd4196871906d617042f8874b0ab60fe43fb847b045e088a076c297002e1c6407683bf070d03b614b83990096005c14b806101da15743bc877f0cda118c2b1924283130a140578541069e1c248ee89c680c31cc4363861d00c2195a076c04b052e005c1ca85e514f6064c07683c720963a4c45688b3104a20f41d883eb03120e5c17e866315910a5e1cd8017075a07ee1df818b03f5018630e86c70e621f140308695052e409a19ec3b1067a411a1d6c44f12710e7e2a9866d0cce30e2031c3ad00c50d7e39886c706bd0e663bc80170d4224f41ca85e4872f29442d28a52872b17040d5868b0a590e4e2d48bf087172fd42d48be4870f1a848bc437f929220221b9ccab22750cf613e816506790dbe0ba854286d30774064435f8c3a49643e28656868b141c260841d02d50c8611f819f0e1e0d3a176c5830ea6471a0bbc1770b350b9e95d8320837f06fc01a42bd98f21812155cbfd05062c2a134cf6b0fea166a026ce3d009a3efa10fccbd0c422f9a0fdc0270393188c0dfc1bf03f5066e1758320826f1ae401240ed81da17a2098d243197d040611e928481ff09ec173827681df1a848dd81df0d25026e04f869f1146087a03dc5010d421302026c4611f81012e3bd80ef0ef6013402581f501fe0402025c19b02620edc46d8137009a1dec1b48269072a01ec11b809b08720aac3858731069a0724063804a83931dec45a841106120722155c299109a0f6c1ee8387092a12ea03dc3b7009a0e5484287110e161c3c03d404b818a125402541c98ef622d40648609082607243b842698ef6155a025c4390095066e1ca82ab033507ee24e91ba80b3339c2d28cb280970164449804b0975075656585ad1971074600b805a827749c465f407b909a10e424a8430809b0744866813b11b607441ca807b076e07d408f8dd104d2056420c8fcf0a9a01340d2889d2516126c8f6413b827643340e8413b91b607541a2833103a20e5403d83b706120c640fa8159027603242e792a683ab0e546e881d183f6) (ReplayFast.packedGroup 6 0x377c2308f2e84970c3c1254297883a3d3a148c7350a8202b43a1409f8d56185c04f849f07f90a1634183c5127d09de3528f43258a02dc01a41d38e760e941ec823d20e6074c96088f684e7185c0e142718b160bf4103425b887a111444b42559a0232f2090c1210b1a2bc211ac6e907b208d442d8100847b1cec2ee83a4846b175c1d240ef8b4a33aa04ac5bf092e0fe2029c441012a1d2200fc1c907761a8424f801f012a03bc3a484bd0e1a0954029906d133108368cc861283e72df43308b7683df0f6439d836b034f14ec0bc418b80a209120b8c20d07b21cec3bd8f890a7607bc06441218b520dd208bc5110d4e02448d440ad86d61cd4090409b807225f2016c01b005a026a053c1f722c5005600a80a70a0618a41bd4053888e014c89c40a7802e005435080978eee23fa011c245042e461a00ac62906f600540f38024802b18a4338806b0cda045c012823501320a7c31480170ce201ac02181830046127c04b8749002a10e4241825b01a602b41b7818a804718a40128017004e19c403582350cda010c13881a705e61d044568813011a029c1f7802304da4392053c2250479008e04c87cb07de0b2c13b8291014e00547ea84f7004610e42208170814f02641e08499093a07cc47980a702e305c401a42718cc619b431485eb099d08d6314867100d619b408b8017004e18a41af8234847b08f419d41f5a23e16ea0a5c027008f19c4314804709de01aa023c02512de198c338866d0c5201ac023904d034e1af492140478742009433686290ce201ac0fa80470216052c6fd808c808f3b5402342658baa4b920e7c6af11360eec3bd908d20c2026491e8a2101f209940e7841484cb4abc0e1876913310636221818d07dd073e709876f0eda073c17584030569096e69a88a71aa1095635387852119029e08e9138809f127c3508091009e029a0b9c49f02e616720d5c3bb0742104a0d1c1ab0346170412d41a38a9e07f43c383bb155e11f43e784f9034506ae3c383bb0d42452482e86ff0356095412dc5cb0b9a088c32388ed0122019212ac54f155e11f427c88ca82c70eec1d08162831b085c1c841698d4204046a74115844605e2012c0270049038e121806a804b06340718025002e095475f86630cda1cf4314839f022a2ffc12d8ce902d21edc087813084b70e5437b42558ce218a4035822b8486005a071c6710c5201ac3368025002e090c22686c70c3a01840e180e304550636338862900d6198c3368025002e095412d8721048647ec5988b27031a439441382471091096e00b8b1b16321ae430e81370386297a12ac0170486299a0c6cb31164e0cf40c683b0804b19c4012862904aa01ac277844e84ab1e1418b88dd00d5009601286290cda005c338806b06e2090e35d80f2804b18a4338806b002e198c3368395004a0d7c67485a7159108fe23e88ca812f025c2208748804b1a74012423d864e0b0a11bc77906d61cd4080876b10ae172c45740258d76009211ac6630cda2db42268f95161908be34e891a84470c6418488db0191084e3bc92f2840b1e1c20241fb81ba13220f7c1ff081d02f636380bc83d3153c8ab836883cb145c986416383ea1062092c12502c5078692b87ec837f0a6c3dd826480cb07f403288e4836b0f6439a8298834b1aec29f41938742080c2c188bf05761342091c1ef03fe048a0c6c16916bd062e24f81c300be0a4401a87f50b3e2664082831482ff17340f8860482fb22548cd416b85b21fa20afc14f081504de34e813682bb08143b241419126122209fc1410535047e243811e82731cd406183e111f504be363853e824744f408041218bde22641ef840c823f04e4035411989ba136c3b841018d9e1b3406440ed8ef60f6c98340e38172005a063ccd3196502b624f8a1d0b3a1c343ae81c2811f17043bc874302ae1802025c49f123100c62d0801680531dec06180c507ba23aa013c029015a00a401881b50062023c2e8890f0a420e6c02585990936009a025c0ed0062023c025805b23861de47eb81cd0df1023e04780ed1fb500c60148031015b1dd4109403180620cb486780e280630e6c07180ad077e031c0c580270052047c11a80310b1207a2071c0ad0861031e0768fdb015b00a405680c701c31d2c28f40c7815a219423140ad8096031c047817d219d023e0148779011e0d7c025827301da02b2063c0290ef2023c076804b0e620e6c309813f0e9610842e08651000e094c12781cd138e14a4448827a81731de4363913f06b602f414783ce814703c43598aa4805343f4014409b888e4b62014c0ed0136028c0148527077e1c6405c832d203e23847bd8123045e0a5c7ed873301c6142c035919f050102e607680290a4e026c02580a3077e143c1cd88d702020cbc1118fda814700a42f9802910ca00a408f80a2815b02b47f980ad027649742d28bb515fe1adc67640ad97ce2e946118af9197e087c34d40a381da00a4293809b00960efc4c680ad07360d3419880a3028e02e416f85a90cc233f205ccc3d073215fc15540a38e161de40be815d025e02e40d281d9014502b611f86ab0aee0d42051c0a30b4a2ed41948bee81473fcc05185a5176a0f1c5f740a39fe20fb42d2883d19d60b6c663409b805217cc014839b03f5013e3a484bd0a0a014a014c39b01361ddc3538029046e0ef491b88030626)) (q (ReplayFast.packedGroup 6 0x3d9c67b401f808e00741dd80bf0ef61d6c82e92d7003a0eec05f8e0b00a20b8c00f825501e205bc1e286ff07420a6200fc01d008e014414f80bf03920294027801f0086150c01a805f0526058c37f83f682c70074029c3bb1315007e029801e809f07e402740f1803a0eec05f8e0b05c60c9c023801d0776382c02882e301e20f1418f82550c1a0a0c794820a81e3011c00e83bb0f0a417496b8e130f0a11cc3b683fb06f902fe0b1805104521a8435381a9064e05b414180bf078a465205fc0510506063417c80bf01e2205c44391270d621f4a0b6c5ff0cc205b20d4c38b0cc23eac0cfcbe30b522fca0c6c32700a208a404e82a882c7014411486a105c609540b181778552261c3ff4163803a1d4417c816282df183414183270452465c10588271052424443b8801067e49ac15485350db632fa0b6c16d0b5233e20b6cfab196903c60288229071a444c79e8b7f0b522e0a023c0470d421a9c35583730ae2005c7ed8fab0cc20dfa023c01d0776011c7058fda808f009c07885710026011a078c2db003901460b780f1003a01440b681770d5e073c25a889b03f207ac3808101038505b6028801d01e2092c0b68fdb029615c20bbc0f10d5e014400e84b50ef6226c38186ff04ca0fec183818c82eb0e4c5f0416f80a2115400e416d9ece0142090c1a904fa39ba028d08700a203c2031c02706b901460318f9d0242009c00e80991fb6010c1e08b6b05c601443e5815d04fa042c46f81a91d0a20da028c32701320f04112822d0472444c3fa881107f6099488188f3088609f41da816503520144085873502f60f141e091d903b2051470e82f90886085c3fa83810b3e126c44b415da2322044881832707821f2c1f7827d05f20ed470e816503b24762090c06304ae00747ce82e301e604160138b6a81e70f1c0bd4063803a005c35180630b16070404c849f0c9a12f43368671027a140c03540638026007403181c1002a15c2031c017003a07040098341004e1ed40318b6d002a05ec1e3810c81e3421c10380f101e62c0435583b9002e127c30b83fc81fb1cd4812847312c2067c38692d707f60572079c2bd01e100b635385590d8203cc01640f1960a2be2052c1750a522872051c25904cd016e427816c809708941dc401d82de0dc454e801d05e624e438b86ab0eb61dd402d801704e61b1c1e6401d853a00741608938803b05bc0688a9d016e14a414e80a5004e0c0c192875303a204843ac8f4302de034405b8177003a05bc068875706e22a740b2810514f2059c051804b0a39028e0788aa5014603f20bbca9d02de1d64013830306e2109450e859f154a12340bb822504ee205c4438faf01e21cc430a8abd0cb618d4438826b094a472c2c4854a84ef0a7451580a482ef0dc415992ef10e219a407840b7816e259c1ce416f953a1a9c299877705e624e4249827702de14a4132815d0bae05da0aec8d902b90bce14e82c1804a421c02d429da562004c02d4241804e0f0a11ac43b1f1e1c1c12090c10476147422b80110469072e2b1856f039508d600b80ef08a6075433487e683a308ec7c787070a3a070486081d0846715842a342218e2e12d20eac6cb08a507066f4809907821ab411d8233053903be60080ef03aa07046208221178e0f1c013817b16ed08860ea82f3078a03bc0138b77038231040bdc17b021644644088813220620dc28a919682f702641e0923d0352076427440ef804e2ddc0e08c41161e03bc68491f92226204c41b817b1a2a0bf442883eb178e0f14179417b804e2ddc0778d0923f2444c4089103161e1ddc160817b1a260a0c11a86e7232d05ee16089610e6a1ddc35d869d02f608843b583e109be0122160c02716ee03bc68491f9222620448818b0f038231045e390470cba09f468984af0d3a1c1c0b783c881df0b0401381c101de345481283c324e6291c2e0909f04ed03be0e08c41161e0bf407783c5078e2f1c179ccb90b52169467e87bd19d503be0138b77038231041f58837104a465c13e82831a2632e430b805f01dd07060ea81c1058333f42d48cb8846b2c3c1418b7723f20c2a0e0c23507761e1c4358c850582070211ac78703fa46420f9c1f316e1074e2978b2c82e31b64278412382e21a7c89e82df07121ba40e98123046905c689e838902e10b7e02181ee840b1ccc72141198f0e04642e5820485b70eec38b8f4c85b3421c64589bd124e0b642ae83d7072d0b668438c8b002601ac00b851d044a2e5c3908741115a204c51580271681072e0e5908705bd072e16c8c5f03963174843866718c10b6635d82db18b614fc30b87771f1e0b6c62d8295852a1472157c4a50b41072e0358fa1039618a431f867700222b8416c8c5f039631847d58c07171a185431f828710661eac44090d105fa009c59a82251456205c40091cb20860abc135826f25fe16ec73341cb83961b1c00b42d98d82072e17982ff18be072c16c84ed094a37c216cc2d918c2316c00a82ff18be0edc17942ff85b2318417f866d18b50bfe179853f1fa2004403542f385b20b7e00b8c6085b718a403542d9a1e601aa165cb170b522c5210cc21907cd0b0e93d86ec857b004c00a4295842e0a5493d92b30d7e1a7437642b7842e009c122409f893e3f5404f42b58d5637fa158c229236103060b980c085571f1c421854509a60d5c15b429b9e62) (ReplayFast.packedGroup 6 0x3ae2c184a524be001204ac09f015e160c2e08f4f012a10dc0024095813e170421087090b321c1c04a874281cb170426c84dd1115037602386d5084103560e68898813f027c3de85f10b820dac3a581f701ea003a041c0cd01061f72060c013028d027e02f844b013e17040608e9101aa140400240d58b823a4400287790b82160c30040c1838e017c44f84210e12271c2e08599013e07dc2f180c10bfa129408f40c18ef218042c1806b0bf60a0204fc05f03ee009c3bc809f04350256252925e80bf080c04a85c10ef2017c060877080bf170423e805e81a3199c33582d880bf017c04a88ed02f1033e2e08395086e1b5202fc05f0e8617043a586e501d601a43e783950051017e3a185c10ef2033c323840d0ee20bac075805e819f02542e080c188fa23b204ac09509f21d0a04ac0c503fa025205fc1830ef2170422986af20c2384c8ab81dd008e2332052c8fd19d9028694f85810031027e11a83c2812f01fc00c408d85be0062045c5ad1941021628888a480ff02142838743042610dc40c807f0d4a1e0c20d40858a0e07c410087831f0e2064452407f8a0e1a9404b407d8d3a0b0c29f40638a0e006202fc70903d100ce076803280b72d3c8e8801900b6005c139861700be0bc4495807d1662018c58d839505221b340f6407d80b61aac38b896b01c9018e00b849f00c6016c30b805f04fa1644593406380b62d3c2b7836109ce0b6202dc2bd16dd00ce30a869f025e49e431b402b8782026409087ca803700ac03e801b00fe09143518698804300cc010824480af2db40f9405181ae0a2c01e912c809f07b4023c5c108420bdc20640458212081201ac501003100b62c18018803b00b47f180351fd2007478c819d1f72065c7cf81af0032177c0c180dd03c61f843d285731cd100d60168fe3003a3c640ce8fb9032e3e7c0d781a10032060c2ef8d811cd200fc06a81e30fc21e9403384771eca3faa016c01d1e3212cc734801d1e3206747dc81971f3e06bc00c85df03063fa406e81e30fc21e941249134803b060c734801d1f7200d47f48161005900d601a8f9f033200747dc8e69008a3f8c00c8d81008e3fac25884ea808f060c01c80cd1b0212c404290650f663fb43f185b0806b00747dc8e690072033400c81830bbe1f7c067401d808a3f8c0c1801903223e7c00e81451ef900760db80350bee17f47f68feb08d61f243ea8a250b1e007201ace691fd200e423f8034808b01140668e68808b00640278feb00a23df402281830bbe39a445d8fe90bfa011a028c04f02923faa027c1831cd2011423b8034808f3ee43ef82dc806b16ec06690ec805b037401c91be803f132c0b8401d894a3f9a00cc0630032015c01a80a5003e014401680190506384402780470d560be4194801d0efa1bb4358808b0c1e24f43608940803f006400f40478032018c027804700af009c046404f809e005c0824047804e1df435380a5006a014401682831c220be432e8829110e006402b900f224d00b600c8063009e005c00e85ff01420954353877d12790066027801700b6006404f80a500c601440278035002e197441390911e7a10a467b802d234a02fc4804019813e00d405280630032013c00b8051027a011c7ce864d050646941148f3d102e200444382a90c32449a04fc063009e005c04f908705c1027e00c804f002e027c81286ab006a0d540609087014a00d4027801700a2095405f80ee818320842478558817f0ca4141860f1c22186404540a5809e0292031c04f00c6029600b908705c5018e00c804f002e018c04fd0871f39018e028804f006a005c17e8e110506016e8438254803f009c00f404f80a20a7c350801d00b6127c027861707fa027c21f919d04e6046c0ef404f80b61ed401a801900a2029405f8063009e198432640bf814a016c3da819f0cc205d2052c051053e007402d81bb0d4200d41aa8019071604f4214833d002a209c17090910eea3cf449e808c80b71a8401a83550032014400e858b00b60f1c0528571002a3f6c3ba893d168a08a4810885106e60be41bb40a5806a00642c5805b078e014414f80a5034a0dcc13883eb106e009c4098b45074e444a052c05b0032162c01a8051053e09f470882fd06e61ddc14a406385fa0f1c411833c806b00d4031815b003a421c12b8017002a029408680d1016d018e01a8051053e056c0dd8017210e095a027c0191249011e00c831a806b004c0238777006a3d747ed4035808e1a9c02185590eee004c7ae801d0a4e01445b582e301de00d48898225045203f467b40478026010c00e8047009e4ac417080ef0cc233dc05b833512e5013e009804e808f004c023804fa5623f6a023c04300a20a7c3da80470e2e1aac30a81bf0c6a111412d861b02cd011e0098063009e011a031d2b105c1013e02780510452004c00c92b11f3a0b8c12a82fd02ed013e009804e806b20448818817110e3f6c1718051053e06ec12a860f050600d2027d2b10209011e9588cf6806b0a148cb401f83a6006600e804700a20a7c00c8017003d00663bd82db03921a8424f804f0182423482e86930d32498400c401f803e04141d192ab006a236c00e827f10b2007c01380a1011a0b2c1948063006a014414183af1052221c00f902d1f562502031c781003a0eec1e2841308221ca43e6403580c6007e00e82db003e))) (q (q (ReplayFast.packedGroup 6 0x141c56d80770452014a04fc71703c1027607d9286801f003c0fd4099801e0a3204ac00f0b69022e00790b480ef09bc850405390fe11e42388e5c809f013c029807719de0b648d18cdf0b52327a03bc077012e038a03bc6a7009e014c04b806b0142284427f8777003214347d1861303da164c08b821305a1014e03b806b0456014a03bc07700620b6203bc6ab00ee0f4c28183d109fe090c723407780fe0842029c2bd19c9013e029804f08ae07040378c630b562a42038ca2b0b7901be3bc8234809f014c0378071009e19b45f68c2b193616b455880f300262eba038c221002e19b43338ebf19c501be037908718da13bc00c406fa10e014c027806f185a01dc1128bef00e205743094071812a30b403b822517de042c045827d013a1a8c166809900e22ada04eca1105f20c447088bb5046e33842d58ab7005700ac3cf88de812b01c4229408b9bd2339c35191370cc203ba03bc0951bd2339c33e8c2d053e204440a91030cc203bc8758ec9176a331c5f78727089101be8438c6d00a6013c676806f19ce01dc3068ca10b5a2adc04c808b012b444c5f7408b902e21f431780a9003101de8438c6d1422089403b861307de0b94073801880ef421c11287cb0c2501be0e0861280a7014c0374075813a410a039c81b1c1101be843804f00de01d40398aff19ce2fbc616822905fa21440bb8661176a33b487580ee80eb421c027806f00e619b400980170cce01846714073856608940188aff17de30b417e8177262233b2037d087009e31b45718c0917a20bf4037822510a2004c5c7406fa10e31b41dc806a80a7013c843805302060b6c035405380a60b6c037808b156d01c60878ca080df00c4029c05300de280c4738ab103de16ac66d406f8326442466d405380a6052c5da832515fe1dec79e8661102e2044077888722061cc41af8ced000e2fba029c6e90d6219b457f8bef0452444c330881701de221c7da80a4809f009c8438b61166e009c336866716b22af45ad4031887e00c2019c033054a0a9c6c940339ade0a8c6b84011838a22da007c09500260254019806f009e20dc029807107d60f14008897f0eee1aec410800f0766198c4b84011812a00cc037805307ca19b4333897107660044030407180a600cc04a82f906ee25fc17e866d11f237a44b8406f809e20740298095006601d4037872124ca384412382f900e2009c1bb90e51252199c1d9407180ea0254019806f00e6381c112804f0e42384417c881d24ca091c13a406f80a602540398075004e24347038225002a14744a5404f809a027a019c03300de014c34e804f0ab20eca029c0170129013e0298095006619ac07140338066089402740338066009c03b404f8066025402780531466052c01389290e6a1dec026806f00e60e242f088e7120a041c1148f9a80a700cc029807080ef24a403980751c0e25fa038c0271252025400983b912a6089411d80711209014e0278095025a27a40298017002600c411784a509660ecc4bd807680a70ee404a4033812a013c009814b009a005c0198053140101c60388075015d00ce04a8667076600440278095002e199c01983b2813f009c41286f3015a1e3c04f40ad904a258c3c786f2813f16944b440538b4a169c35089d10e2e014c469404f812a004c04f8339126a025405a8993009e209c05640b5802a0252057d173145502b6488878f12b102568438019012a000c5074095a10e025204fc027122102562d289e080ef01dc03891931e39016e3539114808b016c39988cb008a1b3c279400b83d6002a047cd590eb502160608131028e00543338cac80fb1de42e6834b0425017e45280c90eda0ba4378405b816a02ec3668044809f42440258a2a809b000c00c40098d720022023c05b16f900763938128801f01f428e40098e561df41f4869d1e6d001e47e89fd2569000e2e08779008e0d6c00b80470ace1b4c2e0877904a60b3c3a58003138e073444c808480070c8c02f8007008e159c2e0877904a60b3c398874b0006002482a8453001e03843a1824f039a167425487fa80131c0c004802700be17043bc804704a6159c16787310e960f0c00780e10e86093c90782fa80071c0c00480070646009c02385670da617043bc825309ca017c3a581570b06023c44c81cd0b3a12a4252920f0786075400184528013001c02387310e960b3c02784c709ca017c2e0801d015a12a4004401d808e1d2c26385c10ace1b4c3bc801d04a5001e01380470ace1b4c2e0877904a61d2c7bf8007009a16740e680951132131a04ac67b08124222026c04709ca054c3a184a50d1a001e2e080470ace1b4c3bc825309ca1d2c0a98743000e007606a859c800f011c27281530e86160c03581550e96017c2e0877906b6005c19180270ace1b4c31f85df0952129404a87030b2e226490781ad013e060c05f811d000e09a4104825d009a161400e88c305a6078c8648250813f005c1e1829f08a6013414d818702fa38ba04ac0470ace1b4c2e0877904a61d2c06a89c6810b003c3a14047813e0f2c02385c1013e1d0c07282970e961cbc7488899039a0d92023c095013e1d0c07285c1008e030c04286d502e6033a042c09f0795011e04a809f0e861d2c042809f0e8602bc2e080dd008e1c240758598808f1d2c04f8743008e226206ec09f0e860394383855b01b9) (ReplayFast.packedGroup 6 0x2c02484b30097012c22f846d1a5901266a5846d1a310116022801d001634cc2368dc0808b0074255800a805f00bc14f8049003a002c022804b9b7a11e46974049803a002c236801d0016117c6968045803a046c95b402f803a002c017846d1a4a0a94690402f9aea0a946cb401d80860072015c36d018d00a61568018803b007400c84fd0e8d007600e87010eaa00642dc8583058e00a401582e7002d00ae00c874f11e607c48c840298032160c16385b9003a1d3c38a8029060a23cc0f885c3041900a637f874f0335007e38b871517fa0f1c61e401d80520e843ab81b5018a0c641878309003a1bfc3a7802b003e01a4201876a803f34a422c8db10aa21eac42f87a101b203146d68485008a00bc0a18d5f003e0aac6db84e31b69011638b871912a203fa015c0c509863f12014c3a106321bfc3ab884c803b010c2d180188027042c015400ba10e002400c8c550b4a000c63640098032004c00e802900121de400b800b017212e439e81e70009002601480130012000c0278459002e002c33980d100c233a2004c013002e00a400585a50012185c03080448013004c00b80290016009c00482bd173e2bcc6588b4905fa1cf4014808521ca02f412383c500e500a600a872d002e24cc014404192c20dac0018049022d00760098025000600742f240298d421de435d850700b601f418e805e803b1de4435800b0482004c012800300de179200ac01d0052006400a8003004e1ca48e040158032007401480030e6a009c02080150da1010601387290e620064014801d00fe011c00185a50cce2d6a00ec065005200643bc80030e6a1cc439987070dfe00741c3804100fe01ac03b804b01a2014c97a88130b4a01c2035c55d03963eb421f82b522ce01ea020c019003a000c39a8733002a256c00e87350032000c00a8135003a00a42b187350032019438d8003002a01ac7ee88b3107a22ac40a88ad104a19f475680a906561644020816b24c901ae0058003126d007600c806500d644f43bc801d0ec61b34367808d01221812046c06500d60234157919c811b0064032801d00d61de411a869f0e0e1a3c1fe851c803b01ac0328873055e006401480030e661ca4046806b00ca1c1c92c827d00321de411a869f00fe1ca401480030e6a007495d82ef02f216945da8cef15fe30b434d8bee803b01940358873093244f400c801d012307c4049401d80ca01ac43984990e0e496413e80190ef208d489e807f0e52000c39880ef0052177c39a82130c0a03242d787670196024400e8233012d007643188670ffa204c41e879d0b4a2ed46778aff185a0c941269043003a101c51d8227234101ae03280190ef21c1c03586bb0d3a1a4c28384990a1205fc024406b8e521cc404e800480cb1ca439880190052000c00b806501de0274035866524dd027600c80030052116404bc5a5009d019600c807f00061ca4032813a811b169466340658e521cc4077801900060194334804e80cb1694014c0190e521cc4014807f00ca03bc65f866912ea3152032c019005201fc3988707008b211c32080d10ce632da014c0190ef2000c39486ff005201140698612808b1ca4398802901de00640018ca10e6a2e943998c97004e2d44659860b0512204479f402980161cd400b80190ef21ccc38386ff004e3c1c00a8387005215742b682bb23220bb40b481f70202032492c828f078500a639a800b002a009c5a48b9f00121c6c3a08ead1bf622b44598825107a2f840c283c700822a840bd8af28017002c3bd82350052002c46d80190ef621ac45e85c723860fd44af40298032002c04b809f0c2a1dec435802907b60fcc1f8846e8053002c03f8097013e1854022802911b602343bd8065034d025e022808d00161dec1ec80971f4202741ea88fa813f002c143800b05b61aac0468019004e027c46d87170742080c05b8159004e086494d409d808a002c026877b012e04e411e40458016048c005851d001608c400586ab0c2e0ff424c913d011a011400c823f0016185c35580af07f901160058045039244f42928966808b002c89e8617011a1c5c0138713066e02b402283a103fe0272056c00b0c2e1aac1fe80ad015f002c026808d027e14fc3b48499227a00642e681a6815b023400587170c2e009c38986ab207208641fe8499227a1cf4465847d0b12083a052c0f70249023600c820300161aac38386350032236c046817900160064056877b10d6236c04686ab0e2e0464200843d12ce088c2e680a4815b002c383828681231dec30285cb022902363bd83db07ba1d9c0dc40658ede138c3b6400b803202340fe854f07761dec03280b1018a0f7400585cd04261f3c465877123de1bfc1c34065811a07f4026877b0356153c1ed889900ca2abc048863c811b0134046814b0bc902a60888dfa814b04cc0eb80f902b1028639181e480a700640018956806300240188013184500c69588009a10e308c0048c21006219cc60240318062308c0298019212601de3838846806300c4029c0a11846005460d40098032044c03f8c1b15b6009c59580531846002460e860b1eee2e1c2bc8f3d182a20441448003182d014e60d80090cc63072004c009184600640298137002d014e0048c23003201fc60d86711809002600c872b0012009c60f8b2b1eee2e1c1928745180a01fc60d81130666)) (q (ReplayFast.packedGroup 6 0x349c23f8011001a00743a78d9d02aa05443038018802300746ab802b001a002c3a78037001200740068da31a4e232400887a710d21c5455485ab0016007400c8575005100ae005801d003214c4014c5831b490046036801d08ce367a002c011001a007438b87150e3200146d18057001200a4016802b04520a846878d9905fa41141c48c3c80570074008802904d61d5c3aa803d008a0b12014c00d1b620016008802b005e010c14f87c50e2e1bfc3a78715006601e4002838f014600a2021c02f0022010c022c38f2089010e015801d00221d5c3aa82c5007b1c5c38a80090fa100be015801d04f500ae0158011001a0074135802f1b3a09ac004847f042a1b7c022829f007a010c15c8da91a920b5404d40458e2e1d5438c89510f861302021c27d0e321c5438b8057044a0f148868c02807b09ac36f8715001203bc29587190e2e015c12f8225007a0f1438a87171a1e182c6019113220a20440b280a119b2109404b403d9b2a1c0437f87050e9e1c543aa83811b52300c1d58d6511f61dbc0c085950d3100be10a8011005d00ae015826b1a5100ae00880090e2a1c5c00e8d27001a34cc36f8d0f14961c6402b80df0eae1d5413d8d2100b646bc11482cd058a12b48228d310a460d9c2628d2b1a3a0b540de808a802300ac00e801104d63672015c02b003a0044693800d1b4611fc005863f1ae217d43d482631106010a015c01d0022349c0068da308fe002c06c863f0eae1d5436c8da71b3e1214015826b1ae217d401e87a3128e1ebc6d084ad1a8e0b340228033010d011634782be805700746ce80118c7e004401586df001a3704236800b090a0074464802d007a475c4a387a31b8e1ebc25685c8805718fc008800d0056098c01ac459006a010e33c8675004b1d3c0128037814e006201ac8330f56193a016cd7904d636c2015c00b004311b423f8dc08023003469980110016006e2328d2e802318fc0048459001a34cc36f801d0e2e1d5c38a87550e3219e46878881108634a41358d2100b646bc1668d2f095a27ec698400d801a00b4243802d08b200340218011003a014402480211af634d46d28dc3007a129c3d08843094a372420f8549005602ac31f88851b9a1da400d402b805a116400680211a6a00746d280111af600f425387a11086370c028841f0a9202ac31f80351b99008601b8045002200b4028804908b20034021801d0e2e1c5428084f70966050401081ad0096367c6b8803d043a251c29b855f0cc200aa025c021009635d46a084cd0072025410e82d705aa14e46bf8d730ed235f2025c03d094e1e843d1883f0f5e24b46a58549099a107c31f8645092226ac6a94037808a00b422c8011003a12942598d771b4200dc6a64045808a129469840498e021bfc17a865500a501160168d2f083e133427b80111a420074693805108b212cc68c892d0f621eb4877883f249227ec2488d390c7e19f417a86d4805b0034008800b008a00b4259804900d23ad2022c47508f234d2016cd2d090236fa006c02d0016012c008801d005a09ec022800b096601940aa801d009201840348d271a5634840068d1e80d30074236817d1b3e0a9c6ba40658e2e00b425980450022007438a827b04ea0014130800b00861bfc38181551f8a01243b4815f0bbe22640d680610102347c2368d6a80c3356c2368d1a80b734843168d2c806700740198d471a820a846a2403585ea1374008801d0e2e1c0437f87570e9e1c543aa86d504f619f4004876f06c6411416286990fa212a40198d47006a3502029c25904be00ba028c011003d01160a6871520da17f40ca8588806f07d449640359a3201446a24021803a035c0668d46803f007413a401b9af634d46dd8dc31ada035c16a81b300ce02543d484d5099a20346e68dc9096e11ec6cd40118e2e1c0437f87150eaa1c64008802100aa1294135865b001203bc2c3801f0036008c34c828f0e2a1c5c295803701d201140e68034808b1c5c38a8893000900de38b8715000a1bfc3a7876f0f16006201ac9090311007e008826b0e2a1bfc380865b001203bc2c384dd0daa0bdc01a864b003e36e201ac01104d61bfc380865b0e2a0024077858709ba1b5417b8d83003f0e841c787170e2a1fcc330801f1785008601a804b00150046010801d0e2e1d5c3aa87191a5236ac02a8037042a25446d6846d0016120c022863f0c8a36dc26e82f50daa0044256847b059100466d9829f1a5200746ce80d70e021d5438c8daf0d320ae46a48039043a14f46af88a70022060c05240459b5a00746ce80d71b56129402289651b5d00de00e8278805f1bfc3a782668043008400e8d9d1a5236dc8fb87a11086116c6d64021803a09e426e87170e021d5438c821505ea00bc3e182b909521a6401086d4805f0854219801d0e2e1d5c3a787550e321714017824508ba062c01b8d9d1a5235246ca808f00960a8c0c78082805f00743ab8755082e0b22010c63f003a36746948dad1b5e00fc2a4401d80a600bc38086ff0cb634bc010801d0e2e1c5400286e5005e002c2328d3280a700bc0294021805e0084029c26d1a5100867e28021003a002c38b8715000a161c18980ef0ce22c1a022cdab09663522017c01d0016012c00e8021001611fc2368dc1096605f46a54021803a002c38b8719053e00bc0108fef009500be0178045003a) (q (ReplayFast.packedGroup 5 0x8c00d40218046008400dc0110035008600e8013002200c401083c701e6007c17e869b204200a40128008803b004400e4013804e003600c8013001900961d3918e800700640018024800f08a488988171022221c8818327000d008e09580188027169401140098012004a014c009043d00960048612804700245a8402180122e9200fc00915f100760048be68037002465f40178032002400192688027013402c40118032000c008400d80060032000c00101a500462d2800da10e0032005c66900150036004800c801f004c0ae400d8032000400a801114221de40fb800d19de1a9c283872d086e25ac03e805f0166045c02083c8801b013c0078bb50cde339c7d0800c801f00043bc8bef0022034c57f802716c2013c0078c2d05b619bc673400f85fa0f1c28d8851204208940078ce6802300248438612801f0ee428e8cec801b19a433980ee800b002407740018002018c000801d1a79000600c800900220014006801b0002003c00b815102ae177c36f801d119201b43d388691aba372c2988574802f003400d800b00321d3c8b14005803a001413c800d00360e3c005801f002e10cc242401f8e2a1c5c5e480251781005e00e800d0002232400880050036005c00f82d300da1ea44068301071e1c5438c804700161c5c0048d0f1e7a205c01a887d0561007e00e88c91b1635a400f803b007e00e46aa8d851a860554256806d1b1a36243d585ed098a46f200fc0670f521eac406885f01b622e46c18d8f0ed2364416b84cb0752290c0ed8094802f00740028275002e00340028d8b001e007400088c900361c540a8815700da35546c687ab024e217c29b855f0bbe13d200bc00f0e2a002400b87170e2a0034008801b0016000400780091a1e1c64023822506aa28ac01a881702ae190c43e912b0915005e1c78bc8801f007400282788003000400b800e8003000400d800b001a122a00bc1571a51003e00d8017001a34cc0028d2300ba00441698d1f001e34dc000800b003a09e4245838f0742053c68e81b1013234e43b48d2b0f2a0d645c440178022003436f8d328003003469980110dbe1d5c00e8755002e006c0068d330022037c00f8d1900aa00840028d2305a60c0440387af101e217c01182c90b66021c7c284c5000234e4698863f08f5008e57b85ad0111008638b829f05460adc6924017802e003469984ad1a62131400880051a460b4c00d86df0b65005e256801f00aa1c5c3aa8719053e008c00f8225086600346998011000a007438b87150e3209e436f8017071e011c68b8d0f0dc22f2200dc021001a006c6994021801a008200fc005003d0046006801d1b46) (ReplayFast.packedGroup 2 0x6422880030002068c00c40018006007400a80010ea21a8435786ab002e004c00480070022007a000c027001a002c193801b003200443bc81f7232200c4000801f00ea09f401491370009002e00d8021044a0044018800f003e08a40048fa10566001600580048037)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30562 : (runProg 6 (evenMask 217) (s30562,get4 s30562 0) p30562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h68 h76 h84 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z7647 u28 28),(R u1 Z3 1)⟩,⟨(R u76 Z802 76),Z4627,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1643,(R Z5579 u93 93),Z1643,Z1643⟩,⟨(R Z2501 u110 110),(R Z6743 u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨Z247,Z3793,Z247,Z247⟩,⟨Z1028,(R Z4976 u93 93),Z1028,Z1028⟩,⟨(R u52 Z1838 52),Z5698,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6822 u68 68) u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4232,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5292,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2067 102),Z5848,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2951 121),(R Z6925 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4412 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1393,(R Z5423 u93 93),Z1393,Z1393⟩,⟨Z2285,(R Z6410 u28 28),Z2285,Z2285⟩,⟨(R u126 Z3303 126),(R Z7231 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3579,(R (R Z7741 u28 28) u99 99),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4662,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1674 1),(R Z5614 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),(R Z6761 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3835,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R Z5015 u106 106),Z1077,Z1077⟩,⟨Z1909,(R Z5766 u106 106),Z1909,Z1909⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4292,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1232,(R Z5333 u93 93),Z1232,Z1232⟩,⟨(R u121 Z2121 121),(R Z5974 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),(R Z6975 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z695,Z4462,Z695,Z695⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5468 u106 106),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2347 u125 125),Z6510,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,(R Z7325 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7831 u99 99),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),Z4700,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1751 102),Z5645,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2616 52),(R Z6785 u68 68),(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3939,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,Z5040,Z1119,Z1119⟩,⟨(R (R u102 Z1976 102) u110 110),Z5790,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u127 Z2856 127),(R (R Z6864 u68 68) u99 99),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z538,Z4338,Z538,Z538⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5360,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6046,Z2204,Z2204⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7056,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4508,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1546 126),Z5496,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2430 127),(R Z6634 u99 99),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3412,(R (R Z7446 u28 28) u99 99),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),Z4945,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1822,Z5678,Z1822,Z1822⟩,⟨(R u52 Z2667 52),(R Z6803 u68 68),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4098,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5249,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6889,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z4382 u93 93) u106 106),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1369,Z5395,Z1369,Z1369⟩,⟨Z2244,(R Z6206 u99 99),Z2244,Z2244⟩,⟨(R u127 Z3247 127),Z7114,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4583 u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1598 127),(R (R Z5545 u93 93) u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u46 Z2456 46),(R Z6722 u68 68),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3471,(R Z7571 u99 99),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R Z7660 u99 99),(R u1 Z7 1)⟩,⟨Z811,Z4632,Z811,Z811⟩,⟨Z1650,Z5590,Z1650,Z1650⟩,⟨Z2507,(R Z6749 u68 68),Z2507,Z2507⟩⟩,⟨⟨(R Z271 u38 38),Z3803,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1044,Z4986,Z1044,Z1044⟩,⟨(R (R (R Z1869 u68 68) u99 99) u116 116),Z5703,(R (R (R Z1869 u68 68) u99 99) u116 116),(R (R (R Z1869 u68 68) u99 99) u116 116)⟩,⟨Z2748,(R Z6826 u68 68),Z2748,Z2748⟩⟩,⟨⟨Z436,Z4246,Z436,Z436⟩,⟨(R u84 Z1213 84),Z5300,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2071 102),Z5855,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2956 121),(R Z6936 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4430 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u84 Z1425 84),Z5440,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2289 u106 106),Z6426,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3317,(R Z7273 u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,(R (R Z7751 u28 28) u99 99),(R u65 Z28 65)⟩,⟨Z882,Z4674,Z882,Z882⟩,⟨(R u65 Z1694 65),Z5625,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6766 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z316 7),Z3854,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5019 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1954 102),(R Z5771 u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2813 126),(R (R Z6845 u28 28) u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z512,Z4303,Z512,Z512⟩,⟨(R u57 Z1248 57),Z5340,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R (R Z5990 u28 28) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6985 u99 99),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z703 u110 110),Z4478,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1459,Z5476,Z1459,Z1459⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6534 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3357,(R (R Z7355 u28 28) u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,Z4716,Z928,Z928⟩,⟨Z1767,(R Z5664 u106 106),Z1767,Z1767⟩,⟨(R u52 Z2621 52),(R Z6789 u68 68),(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4068 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,Z5048,Z1126,Z1126⟩,⟨(R u7 Z1986 7),Z5796,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2863,(R Z6869 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z576 76),Z4346,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1331,(R Z5376 u106 106),Z1331,Z1331⟩,⟨Z2213,(R Z6062 u28 28),Z2213,Z2213⟩,⟨Z3120,(R Z7061 u99 99),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z740 71),(R Z4560 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1558,Z5506,Z1558,Z1558⟩,⟨Z2434,Z6658,Z2434,Z2434⟩,⟨Z3424,(R Z7469 u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3729,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),Z4954,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1826 52),Z5683,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2672 52),(R (R Z6808 u28 28) u68 68),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z369 71),Z4104,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z5253,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,Z5829,Z2036,Z2036⟩,⟨Z2924,Z6893,Z2924,Z2924⟩⟩,⟨⟨Z609,(R Z4391 u93 93),Z609,Z609⟩,⟨Z1376,Z5400,Z1376,Z1376⟩,⟨Z2250,Z6298,Z2250,Z2250⟩,⟨(R u127 Z3257 127),(R Z7138 u99 99),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z785 76),Z4594,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5556 u93 93),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u46 Z2467 46),(R Z6726 u68 68),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3491,(R Z7592 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,Z7677,(R u1 Z15 1)⟩,⟨(R u1 Z825 1),Z4644,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1654,Z5595,Z1654,Z1654⟩,⟨(R u57 Z2524 57),(R Z6753 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u102 Z288 102),Z3821,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1056,Z4994,Z1056,Z1056⟩,⟨(R Z1894 u38 38),(R Z5755 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,(R Z6831 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z460,Z4263,Z460,Z460⟩,⟨(R u84 Z1220 84),Z5310,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2076,Z5863,Z2076,Z2076⟩,⟨(R u121 Z2963 121),Z6940,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z679,Z4446,Z679,Z679⟩,⟨(R u84 Z1429 84),Z5447,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2313,Z6446,Z2313,Z2313⟩,⟨Z3322,Z7298,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R Z7798 u99 99),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z4682,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1706 u99 99),Z5633,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2592,(R Z6770 u68 68),Z2592,Z2592⟩⟩,⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,Z5030,Z1103,Z1103⟩,⟨(R u102 Z1962 102),(R Z5776 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2825,(R Z6850 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z519,(R Z4314 u93 93),Z519,Z519⟩,⟨(R u121 Z1271 121),Z5349,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2149 46),(R Z6006 u68 68),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6994 u28 28) u99 99),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4488,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5483,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,(R Z6550 u28 28),Z2402,Z2402⟩,⟨Z3375,(R Z7370 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z4927 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,(R Z5668 u106 106),Z1788,Z1788⟩,⟨Z2652,(R Z6795 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z337 7),(R Z4082 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5196,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5804,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2868 127),(R Z6875 u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 Z584 76),Z4358,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1339,(R Z5380 u106 106),Z1339,Z1339⟩,⟨(R Z2236 u99 99),Z6086,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 Z3201 126),Z7070,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4567 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1577 u63 63),(R Z5524 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2439 127),(R Z6714 u68 68),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3430,Z7506,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4960,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u52 Z1830 52),Z5688,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2680 52),(R Z6812 u68 68),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u1 Z389 1),Z4116,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z5270 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u38 38),Z5838,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2928,Z6897,Z2928,Z2928⟩⟩,⟨⟨Z626,(R Z4399 u93 93),Z626,Z626⟩,⟨Z1385,Z5406,Z1385,Z1385⟩,⟨Z2259,Z6358,Z2259,Z2259⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7153 u99 99),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u76 Z791 76),Z4603,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1633,(R Z5566 u93 93),Z1633,Z1633⟩,⟨Z2486,(R Z6731 u68 68),Z2486,Z2486⟩,⟨Z3503,(R Z7612 u99 99),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z7699,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4652,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1658,(R Z5610 u106 106),Z1658,Z1658⟩,⟨(R u121 Z2541 121),(R (R Z6757 u68 68) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u102 Z293 102),Z3827,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1073 u93 93),Z4999,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1900 102),(R Z5761 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2770 u125 125),(R Z6835 u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4275 u106 106),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1225 84),Z5322,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2089 57),(R Z5954 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z684,Z4451,Z684,Z684⟩,⟨Z1433,Z5452,Z1433,Z1433⟩,⟨(R (R Z2342 u110 110) u125 125),Z6474,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3333,Z7303,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z7819 u99 99),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),Z4688,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1739 102),Z5638,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2610 u116 116),(R Z6780 u68 68),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3875,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,Z5036,Z1108,Z1108⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5781 u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2852,(R Z6857 u68 68),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z525 76),Z4324,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1288,Z5356,Z1288,Z1288⟩,⟨Z2194,(R Z6026 u68 68),Z2194,Z2194⟩,⟨(R u121 Z3059 121),(R Z7016 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4498,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1541 126),Z5489,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2425 u63 63),(R Z6574 u99 99),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3385,(R Z7413 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),Z4934,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1818,Z5673,Z1818,Z1818⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6799 u68 68) u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4090,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5223 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z5814,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u52 Z2884 52),Z6885,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4371 u93 93),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1358,Z5391,Z1358,Z1358⟩,⟨(R Z2240 u99 99),(R Z6130 u28 28),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3208 126),(R Z7075 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z758,(R Z4572 u106 106),Z758,Z758⟩,⟨(R u127 Z1586 127),(R Z5529 u93 93),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2444 127),(R Z6718 u68 68),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3446,Z7518,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R Z4969 u93 93) u106 106),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u52 Z1834 52),Z5693,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z6817 u68 68),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4199 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5275 u106 106),Z1182,Z1182⟩,⟨(R u102 Z2058 102),Z5843,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2941 57),Z6920,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4404 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1389,Z5412,Z1389,Z1389⟩,⟨Z2274,Z6382,Z2274,Z2274⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7181 u99 99),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z798,Z4616,Z798,Z798⟩,⟨Z1638,(R Z5572 u93 93),Z1638,Z1638⟩,⟨Z2490,(R (R Z6738 u28 28) u68 68),Z2490,Z2490⟩,⟨Z3521,Z7639,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R Z7648 u28 28),(R u1 Z4 1)⟩,⟨(R u76 Z803 76),Z4628,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1644,(R Z5584 u93 93),Z1644,Z1644⟩,⟨(R Z2503 u110 110),(R Z6744 u68 68),(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨Z268,Z3799,Z268,Z268⟩,⟨Z1032,(R Z4981 u106 106),Z1032,Z1032⟩,⟨Z1855,Z5699,Z1855,Z1855⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6823 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4236,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),Z5295,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u102 Z2068 102),Z5850,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2952 121),Z6926,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z652,(R Z4416 u93 93),Z652,Z652⟩,⟨Z1421,(R Z5424 u93 93),Z1421,Z1421⟩,⟨(R u76 Z2286 76),Z6414,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3304 126),Z7239,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7748 u28 28) u99 99),(R u65 Z25 65)⟩,⟨Z859,Z4664,Z859,Z859⟩,⟨(R u1 Z1675 1),(R Z5615 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2550 121),(R Z6763 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3837,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R Z5016 u106 106),Z1079,Z1079⟩,⟨Z1923,(R Z5768 u106 106),Z1923,Z1923⟩,⟨(R u126 Z2807 126),(R (R Z6842 u28 28) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z483,Z4296,Z483,Z483⟩,⟨Z1235,(R Z5334 u93 93),Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z5978 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z6978,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z700 u110 110),Z4464,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1438 84),(R Z5470 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6514,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3352,(R Z7336 u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,Z4702,Z910,Z910⟩,⟨Z1754,Z5647,Z1754,Z1754⟩,⟨(R u52 Z2617 52),(R (R Z6786 u68 68) u99 99),(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3947,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,Z5042,Z1123,Z1123⟩,⟨Z1977,Z5791,Z1977,Z1977⟩,⟨(R u127 Z2859 127),(R (R Z6865 u68 68) u99 99),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z545,Z4340,Z545,Z545⟩,⟨Z1320,Z5361,Z1320,Z1320⟩,⟨Z2206,Z6050,Z2206,Z2206⟩,⟨Z3116,(R Z7058 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z733 71),(R Z4554 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1547 u93 93),Z5497,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2431,(R Z6638 u99 99),Z2431,Z2431⟩,⟨Z3413,(R Z7447 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3718,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),Z4947,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1823,Z5680,Z1823,Z1823⟩,⟨(R u52 Z2668 52),(R Z6805 u68 68),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z363 71),Z4100,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5250,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5823,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2912,Z6890,Z2912,Z2912⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z4383 u93 93) u106 106),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1372,Z5397,Z1372,Z1372⟩,⟨Z2245,Z6234,Z2245,Z2245⟩,⟨(R u127 Z3254 127),(R Z7121 u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4584 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1600 u93 93),(R (R Z5546 u93 93) u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u46 Z2458 46),(R Z6723 u68 68),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3472,(R Z7589 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,Z7666,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z4638,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1651,Z5591,Z1651,Z1651⟩,⟨(R u57 Z2509 57),(R Z6750 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z272 u38 38),Z3805,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1046,Z4988,Z1046,Z1046⟩,⟨(R (R Z1870 u68 68) u116 116),Z5705,(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨Z2757,(R Z6828 u68 68),Z2757,Z2757⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨(R u84 Z1215 84),Z5301,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2072 102),Z5857,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2957 121),Z6937,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,(R Z4432 u106 106),Z657,Z657⟩,⟨(R u76 Z1426 76),(R Z5444 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,Z6430,Z2295,Z2295⟩,⟨Z3318,(R Z7274 u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z7759 u28 28),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),Z4675,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),Z5626,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2564 52),(R Z6767 u68 68),(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3858,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5021,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1956 102),(R Z5772 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6847 u28 28) u68 68),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4304,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1250 57),(R Z5342 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,(R Z5994 u68 68),Z2140,Z2140⟩,⟨(R u121 Z3046 121),Z6988,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z704 u110 110),Z4482,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1461,Z5478,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6538 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3359,(R Z7356 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,Z4721,Z932,Z932⟩,⟨Z1770,(R Z5665 u106 106),Z1770,Z1770⟩,⟨(R u52 Z2623 52),(R Z6790 u68 68),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z334,Z4072,Z334,Z334⟩,⟨Z1127,Z5049,Z1127,Z1127⟩,⟨(R u7 Z1987 7),Z5797,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2864,(R Z6870 u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z578 76),Z4347,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1336,(R Z5377 u106 106),Z1336,Z1336⟩,⟨Z2221,(R Z6074 u99 99),Z2221,Z2221⟩,⟨(R Z3121 u116 116),Z7062,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4562 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1559,(R Z5509 u93 93),Z1559,Z1559⟩,⟨(R u127 Z2435 127),Z6674,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3425,(R Z7470 u99 99),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3738,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z998 84),(R Z4956 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1827,Z5684,Z1827,Z1827⟩,⟨(R u52 Z2674 52),(R Z6809 u68 68),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z370 71),Z4110,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5255,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,Z5830,Z2047,Z2047⟩,⟨(R Z2925 u116 116),(R Z6894 u99 99),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z620,(R Z4392 u93 93),Z620,Z620⟩,⟨Z1379,Z5401,Z1379,Z1379⟩,⟨Z2253,(R Z6322 u99 99),Z2253,Z2253⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7141,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z787,Z4596,Z787,Z787⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5559 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2469 46),(R Z6727 u68 68),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3498,(R Z7593 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R Z7689 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),Z4649,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1655,Z5596,Z1655,Z1655⟩,⟨(R u57 Z2525 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u102 Z289 102),Z3822,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1062,Z4995,Z1062,Z1062⟩,⟨Z1897,(R Z5756 u106 106),Z1897,Z1897⟩,⟨(R Z2766 u125 125),(R (R Z6832 u68 68) u99 99),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z461 u12 12),Z4266,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1221 84),Z5315,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2081,Z5864,Z2081,Z2081⟩,⟨(R (R u121 Z2964 121) u125 125),Z6950,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z680,Z4447,Z680,Z680⟩,⟨(R u76 Z1430 76),Z5448,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2321 u61 61),Z6450,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3323,Z7299,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R Z7799 u99 99),(R u65 Z33 65)⟩,⟨Z897,Z4683,Z897,Z897⟩,⟨Z1712,Z5634,Z1712,Z1712⟩,⟨Z2596,(R (R Z6772 u68 68) u99 99),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z321 71),Z3864,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1104,Z5031,Z1104,Z1104⟩,⟨(R u102 Z1963 102),(R Z5777 u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2826,(R Z6851 u68 68),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z520 76),(R Z4316 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1276 121),(R Z5353 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z6010 u68 68),Z2151,Z2151⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6997 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4490,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5485,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2406,(R Z6554 u28 28),Z2406,Z2406⟩,⟨Z3376,(R Z7377 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),Z4929,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1789,(R Z5669 u106 106),Z1789,Z1789⟩,⟨Z2657,(R (R Z6796 u28 28) u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z338 7),(R Z4083 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5202,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5805,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2869 127),(R Z6878 u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z585 76),Z4359,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1340,Z5382,Z1340,Z1340⟩,⟨(R Z2237 u99 99),Z6098,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3203 126),(R Z7072 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4568 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1578 u63 63),(R Z5525 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2440,(R Z6715 u68 68),Z2440,Z2440⟩,⟨Z3441,Z7508,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4961,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1831,Z5689,Z1831,Z1831⟩,⟨(R u52 Z2683 52),(R Z6813 u68 68),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u1 Z392 1),Z4192,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z5271 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2055,Z5839,Z2055,Z2055⟩,⟨(R Z2929 u116 116),Z6898,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z629,(R Z4400 u93 93),Z629,Z629⟩,⟨Z1386,Z5408,Z1386,Z1386⟩,⟨(R Z2266 u12 12),Z6366,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7154 u99 99),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u76 Z795 76),Z4610,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1634,(R Z5567 u93 93),Z1634,Z1634⟩,⟨Z2487,(R Z6732 u68 68),Z2487,Z2487⟩,⟨Z3505,(R Z7614 u99 99),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z7705 u99 99),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4654,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),(R Z5611 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z6758 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,Z3829,Z294,Z294⟩,⟨(R Z1074 u93 93),Z5000,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1902 102),(R Z5762 u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2771 u125 125),(R Z6836 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z472,Z4282,Z472,Z472⟩,⟨(R u84 Z1226 84),Z5324,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2095 57),(R Z5958 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R Z6964 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z686,Z4452,Z686,Z686⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5465 u106 106),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6478,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3335,(R Z7310 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R Z7823 u99 99),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),Z4695,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1741,Z5640,Z1741,Z1741⟩,⟨Z2611,(R Z6782 u68 68),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z326 71),Z3881,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1110,Z5037,Z1110,Z1110⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5783 u106 106),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u127 Z2853 127),(R Z6858 u68 68),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4330 u106 106),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5357,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2196,Z6030,Z2196,Z2196⟩,⟨(R u121 Z3060 121),(R Z7018 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4502,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1542 126),Z5491,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2427 u63 63),Z6586,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3386,(R Z7427 u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),Z4940,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,Z5674,Z1819,Z1819⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6800 u68 68),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4092,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z5237 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z5817,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u52 Z2885 52),Z6886,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4372 u93 93),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1363 u28 28),Z5392,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2241 u99 99),(R Z6142 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7076,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z768,(R Z4578 u106 106),Z768,Z768⟩,⟨(R u127 Z1588 127),(R Z5530 u93 93),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2446 127),(R Z6719 u68 68),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3449,(R Z7522 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3778,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z4971 u93 93),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u52 Z1835 52),Z5694,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z6818 u68 68),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4200 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,Z5282,Z1196,Z1196⟩,⟨(R u102 Z2059 102),Z5844,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z2946 57),(R Z6922 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z647,(R Z4406 u93 93),Z647,Z647⟩,⟨Z1390,Z5413,Z1390,Z1390⟩,⟨(R u76 Z2275 76),Z6386,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7208 u99 99),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z799,Z4622,Z799,Z799⟩,⟨Z1640,(R Z5574 u93 93),Z1640,Z1640⟩,⟨Z2497,(R Z6740 u68 68),Z2497,Z2497⟩,⟨Z3527,Z7642,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R Z7653 u99 99),(R u1 Z5 1)⟩,⟨Z804,Z4630,Z804,Z804⟩,⟨Z1646,(R Z5588 u106 106),Z1646,Z1646⟩,⟨(R Z2504 u110 110),(R Z6745 u68 68),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R Z269 u38 38),Z3800,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1038,Z4983,Z1038,Z1038⟩,⟨(R (R (R Z1867 u68 68) u99 99) u116 116),Z5700,(R (R (R Z1867 u68 68) u99 99) u116 116),(R (R (R Z1867 u68 68) u99 99) u116 116)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6824 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4243,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z5296,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z2069 102),Z5853,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2953 121),Z6928,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z653,Z4422,Z653,Z653⟩,⟨(R u84 Z1422 84),(R Z5428 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u76 Z2287 76),Z6418,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3305 126),(R (R Z7250 u28 28) u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R (R Z7749 u28 28) u99 99),(R u65 Z26 65)⟩,⟨Z864,Z4666,Z864,Z864⟩,⟨(R u1 Z1678 1),Z5617,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2551 121),(R Z6764 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3840,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R Z5017 u106 106),Z1082,Z1082⟩,⟨(R u102 Z1951 102),(R Z5769 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z2809 126),(R (R Z6843 u28 28) u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z491 u106 106),Z4298,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1239 57),(R Z5335 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z5982 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z6981,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4474 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u76 Z1439 76),(R Z5471 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6518,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3353,Z7344,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z915,Z4703,Z915,Z915⟩,⟨(R u102 Z1757 102),Z5650,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2619 52),(R Z6787 u68 68),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3955,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,Z5044,Z1124,Z1124⟩,⟨(R u7 Z1981 7),Z5793,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2860 127),(R (R Z6866 u68 68) u99 99),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u76 Z573 76),Z4342,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1322,(R Z5374 u106 106),Z1322,Z1322⟩,⟨Z2207,Z6054,Z2207,Z2207⟩,⟨(R Z3118 u116 116),Z7059,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4556 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z5500,Z1553,Z1553⟩,⟨Z2432,(R Z6650 u99 99),Z2432,Z2432⟩,⟨Z3415,(R Z7449 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3722,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z958,Z4948,Z958,Z958⟩,⟨(R u52 Z1824 52),Z5681,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2669 52),(R Z6806 u68 68),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z364 71),Z4102,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z5251,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z5825,Z2030,Z2030⟩,⟨Z2914,(R Z6891 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z599,(R (R Z4384 u93 93) u106 106),Z599,Z599⟩,⟨Z1373,Z5398,Z1373,Z1373⟩,⟨Z2247,(R Z6254 u28 28),Z2247,Z2247⟩,⟨(R u127 Z3255 127),(R (R Z7130 u28 28) u99 99),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z782,Z4590,Z782,Z782⟩,⟨Z1606,(R (R Z5548 u93 93) u106 106),Z1606,Z1606⟩,⟨Z2461,(R (R Z6724 u68 68) u99 99),Z2461,Z2461⟩,⟨Z3488,(R (R Z7590 u28 28) u99 99),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R Z7669 u99 99),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z4640,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1652,Z5592,Z1652,Z1652⟩,⟨(R u57 Z2512 57),(R Z6751 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u102 Z286 102),Z3806,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1049,(R Z4992 u106 106),Z1049,Z1049⟩,⟨Z1871,(R Z5753 u106 106),Z1871,Z1871⟩,⟨Z2758,(R (R Z6829 u28 28) u68 68),Z2758,Z2758⟩⟩,⟨⟨Z450,Z4255,Z450,Z450⟩,⟨Z1217,Z5304,Z1217,Z1217⟩,⟨Z2073,Z5858,Z2073,Z2073⟩,⟨(R u121 Z2961 121),Z6938,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z663,Z4440,Z663,Z663⟩,⟨Z1427,Z5445,Z1427,Z1427⟩,⟨(R u46 Z2304 46),Z6434,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3319,Z7295,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,(R Z7778 u99 99),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),Z4676,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),Z5630,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2576 52),(R Z6768 u68 68),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z318 71),Z3859,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5026,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R Z5774 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2816 126),(R Z6848 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4306,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1265 121),Z5345,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2143 46),(R Z5998 u68 68),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3047 121),(R Z6992 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z705,Z4484,Z705,Z705⟩,⟨Z1464,Z5481,Z1464,Z1464⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6542 u28 28) u99 99),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3372,(R Z7358 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,Z4722,Z935,Z935⟩,⟨Z1773,(R Z5666 u106 106),Z1773,Z1773⟩,⟨Z2629,(R Z6793 u68 68),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z335 7),Z4074,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,Z5051,Z1128,Z1128⟩,⟨(R u7 Z1990 7),Z5799,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2865 127),(R Z6871 u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z579 76),Z4350,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1337,(R Z5378 u106 106),Z1337,Z1337⟩,⟨Z2222,Z6078,Z2222,Z2222⟩,⟨(R Z3123 u116 116),Z7064,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4564 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1564,(R Z5518 u93 93),Z1564,Z1564⟩,⟨(R u127 Z2437 127),Z6698,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3427,(R Z7494 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3741,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1001 84),Z4958,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1828 52),Z5685,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2677 52),(R Z6810 u68 68),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R Z386 u68 68),Z4112,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1167 71),Z5256,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,Z5833,Z2048,Z2048⟩,⟨(R Z2926 u116 116),Z6895,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z621,(R Z4396 u93 93),Z621,Z621⟩,⟨Z1381,Z5403,Z1381,Z1381⟩,⟨Z2254,Z6334,Z2254,Z2254⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7145 u99 99),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z788,Z4598,Z788,Z788⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5560 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2472,(R Z6728 u68 68),Z2472,Z2472⟩,⟨Z3500,(R Z7594 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R (R Z7690 u28 28) u99 99),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4650,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1656,(R Z5608 u106 106),Z1656,Z1656⟩,⟨(R u121 Z2535 121),(R Z6755 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u102 Z291 102),Z3823,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1070 u93 93),Z4996,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1898 102),(R Z5758 u106 106),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2767 u125 125),(R Z6833 u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z462 u12 12),Z4268,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,(R Z5317 u106 106),Z1222,Z1222⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6953,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z681,Z4448,Z681,Z681⟩,⟨(R u84 Z1431 84),Z5449,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2336,(R Z6454 u28 28),Z2336,Z2336⟩,⟨Z3326,(R Z7300 u99 99),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7802 u99 99),(R u65 Z34 65)⟩,⟨Z899,Z4684,Z899,Z899⟩,⟨Z1726,Z5635,Z1726,Z1726⟩,⟨(R Z2607 u116 116),(R Z6773 u68 68),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3866,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5033,Z1105,Z1105⟩,⟨(R u102 Z1966 102),(R Z5779 u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2848,(R Z6852 u68 68),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z522 76),Z4319,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1277 121),Z5354,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2154 46),(R Z6014 u68 68),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7005,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4492,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5486,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2408,(R Z6558 u28 28),Z2408,Z2408⟩,⟨Z3382,(R Z7378 u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),Z4930,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,(R Z5670 u106 106),Z1790,Z1790⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6797 u68 68),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4084 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5203,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z5808,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,(R Z6880 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z588 76),Z4360,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1341,Z5384,Z1341,Z1341⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨(R u126 Z3204 126),Z7073,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4570 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1584,(R Z5526 u93 93),Z1584,Z1584⟩,⟨(R u127 Z2441 127),(R Z6716 u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3443,Z7513,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3757,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z4963,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u52 Z1832 52),Z5690,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z6814 u68 68),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4196,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5272 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2056 u38 38),Z5840,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z2930 u116 116),Z6900,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z632,(R Z4402 u93 93),Z632,Z632⟩,⟨Z1387,Z5409,Z1387,Z1387⟩,⟨(R Z2268 u12 12),(R Z6374 u99 99),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7155 u99 99),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z796 76),Z4612,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1635,(R Z5569 u93 93),Z1635,Z1635⟩,⟨Z2488,(R Z6733 u68 68),Z2488,Z2488⟩,⟨Z3506,(R Z7617 u99 99),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R Z7714 u99 99),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4655,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),(R Z5612 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),(R Z6759 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3830,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1075 u93 93),(R Z5013 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1903 102),(R Z5763 u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2800 126),(R Z6838 u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4283,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1227 84),(R Z5328 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2097 57),(R Z5962 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),Z6965,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z689,Z4458,Z689,Z689⟩,⟨(R u84 Z1435 84),(R Z5466 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6494 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3339,(R Z7313 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z7827 u99 99),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),Z4696,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1744 102),Z5641,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2612 u116 116),(R (R Z6783 u28 28) u68 68),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3918 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z5038,Z1114,Z1114⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5784 u106 106),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2854,(R Z6859 u68 68),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z529 76),(R Z4332 u106 106),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5358,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨Z3071,(R Z7021 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z722 7),Z4504,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1544 126),Z5492,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2428,(R Z6602 u99 99),Z2428,Z2428⟩,⟨Z3388,(R Z7444 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R Z4942 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1820,Z5675,Z1820,Z1820⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6801 u68 68),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4094,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z5244,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z5818,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z6887,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z595 76),(R Z4374 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1364 u28 28),Z5393,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z6150,Z2242,Z2242⟩,⟨(R u127 Z3245 127),Z7081,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z773,(R Z4580 u106 106),Z773,Z773⟩,⟨(R u127 Z1589 127),(R (R Z5543 u93 93) u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2449,(R Z6720 u68 68),Z2449,Z2449⟩,⟨Z3469,(R Z7548 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z4972 u93 93),Z1023,Z1023⟩,⟨Z1836,Z5695,Z1836,Z1836⟩,⟨Z2719,(R (R Z6819 u28 28) u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z422 65),Z4204,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5285,Z1197,Z1197⟩,⟨Z2061,Z5845,Z2061,Z2061⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6923,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4410 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1391,Z5415,Z1391,Z1391⟩,⟨(R u76 Z2277 76),Z6390,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3301 126),(R Z7217 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z800,Z4624,Z800,Z800⟩,⟨Z1641,(R Z5575 u93 93),Z1641,Z1641⟩,⟨Z2498,(R (R Z6741 u68 68) u99 99),Z2498,Z2498⟩,⟨Z3528,(R Z7643 u28 28),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z7654,(R u1 Z6 1)⟩,⟨Z808,Z4631,Z808,Z808⟩,⟨Z1649,Z5589,Z1649,Z1649⟩,⟨(R Z2506 u110 110),(R Z6748 u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R Z270 u38 38),Z3801,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1041,Z4984,Z1041,Z1041⟩,⟨(R (R (R Z1868 u68 68) u99 99) u116 116),Z5702,(R (R (R Z1868 u68 68) u99 99) u116 116),(R (R (R Z1868 u68 68) u99 99) u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6825 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4244,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,Z5298,Z1210,Z1210⟩,⟨(R u102 Z2070 102),Z5854,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2955 121),Z6934,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,Z4424,Z654,Z654⟩,⟨(R u76 Z1423 76),(R Z5433 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2288 76),(R Z6422 u99 99),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3306 126),(R Z7265 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,(R (R Z7750 u28 28) u99 99),(R u65 Z27 65)⟩,⟨Z881,Z4668,Z881,Z881⟩,⟨(R u65 Z1692 65),Z5622,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,(R Z6765 u68 68),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z315 7),Z3841,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R Z5018 u106 106),Z1088,Z1088⟩,⟨(R u102 Z1953 102),(R Z5770 u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z6844 u28 28) u68 68),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z493,Z4300,Z493,Z493⟩,⟨(R u57 Z1242 57),(R Z5337 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),(R Z5986 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z6983,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4476 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5473,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6530,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3355,(R Z7353 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,Z4704,Z917,Z917⟩,⟨(R Z1762 u106 106),(R Z5663 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2620 52),(R Z6788 u68 68),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4064,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,Z5045,Z1125,Z1125⟩,⟨(R u7 Z1984 7),Z5794,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2862 127),(R (R Z6868 u68 68) u99 99),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4344,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1326,(R Z5375 u106 106),Z1326,Z1326⟩,⟨Z2210,Z6058,Z2210,Z2210⟩,⟨(R Z3119 u116 116),Z7060,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4558 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,Z5501,Z1554,Z1554⟩,⟨(R u127 Z2433 127),Z6654,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3422,(R Z7461 u99 99),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3724,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z969,Z4949,Z969,Z969⟩,⟨Z1825,Z5682,Z1825,Z1825⟩,⟨(R u52 Z2671 52),(R Z6807 u68 68),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4103,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5252,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z5826,Z2035,Z2035⟩,⟨Z2920,Z6892,Z2920,Z2920⟩⟩,⟨⟨Z603,(R Z4390 u93 93),Z603,Z603⟩,⟨Z1375,Z5399,Z1375,Z1375⟩,⟨Z2248,(R Z6266 u99 99),Z2248,Z2248⟩,⟨(R u127 Z3256 127),(R Z7133 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z783 u12 12),Z4592,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1614,(R (R Z5549 u93 93) u106 106),Z1614,Z1614⟩,⟨Z2463,(R Z6725 u68 68),Z2463,Z2463⟩,⟨Z3489,(R Z7591 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3551,(R Z7672 u99 99),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z4643,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1653,Z5593,Z1653,Z1653⟩,⟨(R u57 Z2518 57),(R Z6752 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z287,Z3809,Z287,Z287⟩,⟨Z1053,Z4993,Z1053,Z1053⟩,⟨(R Z1893 u38 38),(R Z5754 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2761,(R Z6830 u68 68),Z2761,Z2761⟩⟩,⟨⟨Z459,(R Z4260 u93 93),Z459,Z459⟩,⟨(R u84 Z1219 84),Z5305,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2074,Z5860,Z2074,Z2074⟩,⟨(R u121 Z2962 121),(R Z6939 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u46 Z670 46),Z4444,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5446,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2310,Z6438,Z2310,Z2310⟩,⟨Z3321,(R Z7297 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,(R Z7797 u99 99),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z4678,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),Z5632,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6769 u28 28) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3860,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5029,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1960 102),(R Z5775 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6849 u68 68) u99 99),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4308,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1270 121),Z5347,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2147 46),(R (R Z6002 u68 68) u99 99),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3048 121),(R Z6993 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4486,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5482,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,(R Z6546 u28 28),Z2401,Z2401⟩,⟨Z3373,Z7366,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),Z4724,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,(R Z5667 u106 106),Z1787,Z1787⟩,⟨Z2632,(R Z6794 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),Z4076,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5800,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2866 127),(R Z6874 u68 68),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z582 76),Z4352,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1338,(R Z5379 u106 106),Z1338,Z1338⟩,⟨Z2225,Z6082,Z2225,Z2225⟩,⟨(R u126 Z3200 126),Z7067,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4566 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1565,(R (R Z5522 u93 93) u106 106),Z1565,Z1565⟩,⟨Z2438,(R Z6713 u68 68),Z2438,Z2438⟩,⟨Z3428,Z7503,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z194,Z3752,Z194,Z194⟩,⟨(R u84 Z1007 84),Z4959,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1829,Z5687,Z1829,Z1829⟩,⟨(R u52 Z2678 52),(R (R Z6811 u68 68) u99 99),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z387,Z4114,Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z5269 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u38 38),Z5835,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2927 u116 116),Z6896,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z625,(R Z4398 u93 93),Z625,Z625⟩,⟨Z1384,Z5405,Z1384,Z1384⟩,⟨Z2256,Z6354,Z2256,Z2256⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7152 u99 99),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u76 Z790 76),Z4602,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5564 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z6730 u68 68),Z2485,Z2485⟩,⟨Z3501,(R Z7605 u99 99),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R Z7698 u99 99),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4651,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1657,(R Z5609 u106 106),Z1657,Z1657⟩,⟨(R u121 Z2538 121),(R Z6756 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u102 Z292 102),Z3824,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1072,Z4997,Z1072,Z1072⟩,⟨(R u102 Z1899 102),(R Z5759 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2769 u125 125),(R Z6834 u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4274 u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1223,Z5320,Z1223,Z1223⟩,⟨(R u57 Z2086 57),Z5869,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6955,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z683,Z4450,Z683,Z683⟩,⟨(R u76 Z1432 76),Z5451,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2339,(R Z6466 u99 99),Z2339,Z2339⟩,⟨Z3328,Z7301,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7808,Z35⟩,⟨(R u84 Z901 84),Z4686,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1735 u38 38),Z5636,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2608 u116 116),(R Z6775 u68 68),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3868,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1107,Z5034,Z1107,Z1107⟩,⟨(R u102 Z1969 102),(R Z5780 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2851 u63 63),(R (R Z6856 u68 68) u99 99),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z523 76),Z4322,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1282 u93 93),Z5355,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2189,(R Z6018 u68 68),Z2189,Z2189⟩,⟨(R u121 Z3058 121),(R Z7009 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4494,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1539 126),Z5488,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2423,(R Z6566 u28 28),Z2423,Z2423⟩,⟨Z3384,(R Z7379 u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z88,Z88⟩,⟨Z943,Z4932,Z943,Z943⟩,⟨Z1791,Z5672,Z1791,Z1791⟩,⟨(R Z2661 u116 116),(R Z6798 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4086,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5205,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5811,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,Z6884,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z591 76),Z4364,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1355,Z5390,Z1355,Z1355⟩,⟨(R Z2239 u99 99),Z6126,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3206 126),Z7074,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z754,(R Z4571 u106 106),Z754,Z754⟩,⟨Z1585,(R Z5527 u93 93),Z1585,Z1585⟩,⟨(R u127 Z2443 127),(R Z6717 u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3445,Z7516,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z4967 u93 93),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1833,Z5691,Z1833,Z1833⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z6815 u68 68),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4198 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5274 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2057 102),Z5841,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z2939 57),(R Z6910 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z638,(R Z4403 u93 93),Z638,Z638⟩,⟨Z1388,Z5410,Z1388,Z1388⟩,⟨Z2273,Z6378,Z2273,Z2273⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7157 u99 99),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u76 Z797 76),Z4614,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1637,(R Z5570 u93 93),Z1637,Z1637⟩,⟨Z2489,(R Z6735 u68 68),Z2489,Z2489⟩,⟨Z3519,Z7634,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z7737 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4656,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R Z5613 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z6760 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3833,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R Z5014 u106 106),Z1076,Z1076⟩,⟨(R u102 Z1905 102),(R Z5765 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2803 126),(R (R Z6840 u28 28) u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4286,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1228,(R (R Z5330 u93 93) u106 106),Z1228,Z1228⟩,⟨(R u57 Z2102 57),(R Z5970 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3021 57),Z6973,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z692,Z4460,Z692,Z692⟩,⟨(R u76 Z1436 76),(R Z5467 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6506 u99 99),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3341,(R Z7322 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7829 u99 99),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),Z4698,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1750 102),Z5644,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2613,(R Z6784 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),(R Z3934 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1116,Z5039,Z1116,Z1116⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5786 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2855,(R (R Z6863 u68 68) u99 99),Z2855,Z2855⟩⟩,⟨⟨Z535,Z4334,Z535,Z535⟩,⟨(R (R Z1312 u28 28) u58 58),Z5359,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2200,Z6042,Z2200,Z2200⟩,⟨(R u52 Z3079 52),(R Z7046 u99 99),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u7 Z723 7),Z4506,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1545 126),Z5494,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2429,Z6614,Z2429,Z2429⟩,⟨Z3390,(R Z7445 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),Z4944,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u52 Z1821 52),Z5677,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2665 u99 99),(R Z6802 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z344 7),Z4096,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5248 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z5820,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u52 Z2897 52),Z6888,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4376 u93 93),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1365 u28 28),Z5394,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2243,(R Z6194 u28 28),Z2243,Z2243⟩,⟨(R u127 Z3246 127),(R Z7100 u99 99),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z774,(R Z4582 u106 106),Z774,Z774⟩,⟨(R u127 Z1597 127),(R (R Z5544 u93 93) u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2454,(R (R Z6721 u28 28) u68 68),Z2454,Z2454⟩,⟨Z3470,(R Z7568 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3783,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,(R Z4974 u93 93),Z1025,Z1025⟩,⟨(R u52 Z1837 52),Z5696,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2735,(R Z6820 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z424 65),(R Z4214 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5290,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2062,Z5847,Z2062,Z2062⟩,⟨(R u121 Z2949 121),Z6924,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4411 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1392,(R (R Z5421 u93 93) u106 106),Z1392,Z1392⟩,⟨(R u76 Z2278 76),Z6398,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3302 126),(R Z7220 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z801 76),Z4626,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1642,(R Z5578 u93 93),Z1642,Z1642⟩,⟨Z2500,(R Z6742 u68 68),Z2500,Z2500⟩,⟨Z3530,(R (R Z7645 u28 28) u99 99),Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30562 ok30562)
