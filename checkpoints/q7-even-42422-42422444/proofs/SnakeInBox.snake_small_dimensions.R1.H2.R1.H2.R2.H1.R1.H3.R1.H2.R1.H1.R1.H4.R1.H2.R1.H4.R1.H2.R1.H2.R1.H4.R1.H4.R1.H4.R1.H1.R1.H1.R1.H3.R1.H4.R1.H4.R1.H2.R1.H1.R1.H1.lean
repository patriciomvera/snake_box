import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s37509 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227941) (lf 7674611231267590848538) (lf 90117)) (node (lf 10625756967207516225552) (lf 1053942377423388726) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1531963) (lf 1026915279752052780) (lf 1531963) (lf 1531963)) (node (lf 15101321375) (lf 8855446081551400173658) (lf 15101321375) (lf 15101321375))) (node (node (lf 13490069641) (lf 3162443) (lf 828755801064947750) (lf 13490069641)) (node (lf 10847144907794593103878) (lf 1053952273028038728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 869299194305052832) (lf 1008905279020646452) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 132506789404901) (lf 93467615510536) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 130857454469230) (lf 7674638256168252833928)) (node (lf 1351106279510409228) (lf 1080992562489983082) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1477224663142137864) (lf 8412724203990356328502) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175194319) (lf 93467883945996) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715094446217) (lf 1035922479140667403) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959873587) (lf 8412697165899917639704) (lf 3959873587) (lf 3959873587)) (node (lf 14027448521) (lf 8412697187890150195264) (lf 14027448521) (lf 14027448521)) (node (lf 1933500) (lf 7453376399873705295892) (lf 1933500) (lf 1933500)))) (node (node (node (lf 1138823) (lf 3440941) (lf 7453250305681208459296) (lf 1138823)) (node (lf 2617548835) (lf 1008908580441292858) (lf 2617548835) (lf 2617548835)) (node (lf 855786745484361882) (lf 8486529189186280128556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 9150621011627589025888) (lf 1859683) (lf 1859683))) (node (node (lf 1206988890464952330) (lf 3490139) (lf 7010555475006696325162) (lf 1206988890464952330)) (node (lf 15637815463) (lf 131950724382806) (lf 15637815463) (lf 15637815463)) (node (lf 14161633475) (lf 9150593965840568942644) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803273) (lf 111059801817096) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1220629) (lf 810731504870522904) (lf 122059079008326) (lf 1220629)) (node (lf 4228259887) (lf 8633850929201975492632) (lf 4228259887) (lf 4228259887)) (node (lf 15772246211) (lf 8043645209526441345082) (lf 15772246211) (lf 15772246211)) (node (lf 132507192074417) (lf 111060070252556) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14698373275) (lf 864790093561856052) (lf 14698373275) (lf 14698373275)) (node (lf 1387137825643986964) (lf 7084360466799689891884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839151171) (lf 9150666030031676768320) (lf 5839151171) (lf 5839151171)) (node (lf 3293443) (lf 828750302432985110) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 7674755349754201849888) (lf 2483134469)) (node (lf 1351717) (lf 105562176667712) (lf 1351717) (lf 1351717)) (node (lf 35738356211743) (lf 8486322028001467220020) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442787) (lf 6493884492663606050824) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695889) (lf 3424615) (lf 936849889374634032) (lf 1695889)) (node (lf 1044931881714614408) (lf 1117012563684425818) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125907571875973) (lf 8412553067204515938358) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411765419) (lf 7305586270103599759372) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1237015) (lf 1080947482513244184) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 7379517368183718068248) (lf 16040452263) (lf 16040452263)) (node (lf 129755929673868) (lf 1116994970223034426) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023651) (lf 8781370836397368541204) (lf 2023651) (lf 2023651))) (node (node (lf 103364428988556) (lf 1026919677798285323) (lf 103364428988556) (lf 103364428988556)) (node (lf 11437512784544503578646) (lf 8412535047308448284716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426780905495) (lf 9150593976835685220424) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 891813891356016662) (lf 3244301) (lf 3244301)))) (node (node (node (lf 73735) (lf 3506497) (lf 828759099465662500) (lf 73735)) (node (lf 125906229436579) (lf 1080969472745799744) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 8043645206227906461748) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 84671522357256) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 2214731785) (lf 3506545) (lf 13154844740) (lf 2214731785)) (node (lf 129204361715875) (lf 1053967666190827620) (lf 129204361715875) (lf 129204361715875)) (node (lf 98531217821735768159698950) (lf 8486403093894271664182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 87970325725196) (lf 1957999) (lf 1957999))) (node (node (lf 819742003734659206) (lf 900814488306286603) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16174686383) (lf 8412580072309605793816) (lf 16174686383) (lf 16174686383)) (node (lf 16040730831) (lf 9150639005135377612858) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 7231916391796985692180) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966595743) (lf 864791193073483830) (lf 14966595743) (lf 14966595743)) (node (lf 101717107974297) (lf 8043645201829859950636) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245001371) (lf 1026943867054456918) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 122055857782806) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 7453277323980437848090) (lf 155659)) (node (lf 123705863954585) (lf 1080963973643681803) (lf 123705863954585) (lf 123705863954585)) (node (lf 1414164371814563866) (lf 1116987273641639980) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 8855464095949909688410) (lf 1843297) (lf 1843297))) (node (node (lf 106507) (lf 3342667) (lf 936849888703545382) (lf 106507)) (node (lf 15503515811) (lf 1117002668079775816) (lf 15503515811) (lf 15503515811)) (node (lf 5033730115) (lf 1080962874132316212) (lf 5033730115) (lf 5033730115)) (node (lf 136905372803303) (lf 882806691161735176) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570207763) (lf 94567060045835) (lf 15570812990) (lf 5570207763)) (node (lf 103915728511117) (lf 1117021359777448042) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747652) (lf 9150593966940080570422) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943791) (lf 7010555458514021908492) (lf 16040943791) (lf 16040943791))) (node (node (lf 828746454143238280) (lf 1053936880133685292) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148170915) (lf 8486511163792654336024) (lf 12148170915) (lf 12148170915)) (node (lf 15101206729) (lf 9150566950839874437184) (lf 15101206729) (lf 15101206729)) (node (lf 16510730462) (lf 8781541973183208931348) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 1204363) (lf 3211569) (lf 891813892027105312) (lf 1204363)) (node (lf 2886000675) (lf 1026922978950807610) (lf 2886000675) (lf 2886000675)) (node (lf 1548475) (lf 8634112148975479734316) (lf 1548475) (lf 1548475)) (node (lf 6778806307) (lf 8634112179761805312100) (lf 6778806307) (lf 6778806307))) (node (node (lf 11611021453) (lf 3440993) (lf 936849888971980842) (lf 11611021453)) (node (lf 12416589989) (lf 1026940568519524359) (lf 12416589989) (lf 12416589989)) (node (lf 55530236715013) (lf 9150611980239078457396) (lf 55530236715013) (lf 55530236715013)) (node (lf 9150666052579048063176) (lf 15570370568) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1243022085866012676) (lf 837753102634795032) (lf 15570911306) (lf 1243022085866012676)) (node (lf 7449468971) (lf 6862999526919656341528) (lf 7449468971) (lf 7449468971)) (node (lf 15906513099) (lf 900822185827434554) (lf 15906513099) (lf 15906513099)) (node (lf 132506789224625) (lf 130851279847436) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805797005) (lf 900818890849321012) (lf 10805797005) (lf 10805797005)) (node (lf 103915996881045) (lf 8264952087519248678956) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728707) (lf 1053952271081717832) (lf 1728707) (lf 1728707)) (node (lf 3482023) (lf 87970996813846) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 122056528871456) (lf 4630814725)) (node (lf 29140078338053) (lf 981890281211904064) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575611) (lf 7084387492795500675124) (lf 12953575611) (lf 12953575611)) (node (lf 195719848542244) (lf 81372987424776) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1302663) (lf 3441003) (lf 108863462883376) (lf 1302663)) (node (lf 1400875) (lf 1026943869671735392) (lf 1400875) (lf 1400875)) (node (lf 15369543813) (lf 9150422830154240180278) (lf 15369543813) (lf 15369543813)) (node (lf 1062978719843958954) (lf 5903651734897633214476) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 47830836387863) (lf 810742499986800684) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446959) (lf 9150404799263056248856) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 9150566947541339553850) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 6494001592850987663380) (lf 1859763) (lf 1859763))) (node (node (lf 2214846487) (lf 1053941277911760948) (lf 2214846487) (lf 2214846487)) (node (lf 105015777091751) (lf 9150404810258172526636) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248573974) (lf 8634112164368642523208) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162383) (lf 999900282413105174) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122439) (lf 3293509) (lf 855785095276511268) (lf 1122439)) (node (lf 12148056197) (lf 1116998268757737483) (lf 12148056197) (lf 12148056197)) (node (lf 1441187619047604256) (lf 8633941016587685855284) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400238163494748198) (lf 7453205256490795139080) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5436088337) (lf 3424627) (lf 999907981276201030) (lf 5436088337)) (node (lf 8633859947400709554314) (lf 1080989262411497483) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486430125394151096454) (lf 981884780365398070) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897103) (lf 828752500785184780) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 18143619768329) (lf 94567328825388) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686381) (lf 8043681219631762702360) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 8265042170506912530496) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 8781442893991406600212) (lf 2039929) (lf 2039929))) (node (node (lf 12819095703) (lf 100061329932299) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184567) (lf 8633941012189639344172) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489179290) (lf 1117015860944044118) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408153) (lf 7010483408616565243930) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 107762474844186) (lf 548883)) (node (lf 12953329809) (lf 864793387331960843) (lf 12953329809) (lf 12953329809)) (node (lf 105016045559963) (lf 8634058105779951190060) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510223393) (lf 8855491117547673960538) (lf 6510223393) (lf 6510223393))) (node (node (lf 1155211) (lf 3342675) (lf 1071957877524906022) (lf 1155211)) (node (lf 100617059360931) (lf 125353386082390) (lf 100617059360931) (lf 100617059360931)) (node (lf 6644359235) (lf 8486484157588052852788) (lf 6644359235) (lf 6644359235)) (node (lf 16712016103) (lf 999900281473581064) (lf 16712016103) (lf 16712016103))) (node (node (lf 10134659219) (lf 109960223064075) (lf 114362363281476) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 6715389545532692463640) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249747592) (lf 9150611981338590085174) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1974385) (lf 855785093665898508) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 1116987273641295883) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388627) (lf 8855464059666025971736) (lf 12282388627) (lf 12282388627)) (node (lf 15101206673) (lf 8486529200181396406336) (lf 15101206673) (lf 15101206673)) (node (lf 135255903944894) (lf 122055723565076) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1597587) (lf 3375413) (lf 999900283084193824) (lf 1597587)) (node (lf 12013838499) (lf 1053944574500093963) (lf 12013838499) (lf 12013838499)) (node (lf 12685058221) (lf 9150666019036560490540) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 9150639028225121796196) (lf 15504023779) (lf 15504023779))) (node (node (lf 1417357) (lf 3375461) (lf 108863060230186) (lf 1417357)) (node (lf 15637880997) (lf 1035947770123173978) (lf 15637880997) (lf 15637880997)) (node (lf 1614019) (lf 8855491096656953032756) (lf 1614019) (lf 1614019)) (node (lf 1630363545429098538) (lf 7231790286609372577804) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12147925139) (lf 900803497686532120) (lf 15571075166) (lf 12147925139)) (node (lf 11879702699) (lf 8043591147639215128600) (lf 11879702699) (lf 11879702699)) (node (lf 15906463885) (lf 8486403096093294919738) (lf 15906463885) (lf 15906463885)) (node (lf 1085498367650955440) (lf 7453160227091591118868) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12684845197) (lf 981883680853491719) (lf 12684845197) (lf 12684845197)) (node (lf 846776247694688404) (lf 8855247897879028072492) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14161584277) (lf 8486484168583169130568) (lf 14161584277) (lf 14161584277)) (node (lf 3178761) (lf 7305649325995941199894) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3277119) (lf 828753601907441700) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 1026926274868150283) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 105015911309487) (lf 8264979113515059462196) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108474425541) (lf 6493929528659879837704) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695903) (lf 3285391) (lf 15570698288) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 1053965467436007520) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47834058006599) (lf 8265006136212335362102) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941739) (lf 7305604284502109274124) (lf 1941739) (lf 1941739))) (node (node (lf 84022336846697872777953286) (lf 819749693805658123) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446929) (lf 8043618169236979400728) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989323) (lf 8855446063959214129210) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 7453232284685629177876) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112411) (lf 1080962874132037643) (lf 4228112411) (lf 4228112411)) (node (lf 7010591510958326464662) (lf 8264979109117012951084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107586635) (lf 9150639012831959007304) (lf 6107586635) (lf 6107586635)) (node (lf 3293455) (lf 107762206408726) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3227975) (lf 7453376408669798318116) (lf 1122313)) (node (lf 125905692565637) (lf 981894679258415176) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691389105) (lf 8043681235024925491252) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777095) (lf 6272631650169745866760) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456909) (lf 3375481) (lf 127556906319946) (lf 11879456909)) (node (lf 1417261) (lf 1117018061242564708) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1053942375477067830) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 90169349013516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1261021641035644936) (lf 1008900883591462956) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953460881) (lf 8633977029991542095896) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412361) (lf 9150485886046581620800) (lf 53331750412361) (lf 53331750412361)) (node (lf 3080313) (lf 936849887495585812) (lf 3080313) (lf 3080313))) (node (node (lf 35736342749209) (lf 1008906381418037302) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526453) (lf 8265042159511796252716) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1117018059967332438) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 6493992588950267789338) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 90170691190816) (lf 1138821)) (node (lf 123708011454617) (lf 102263641784378) (lf 123708011454617) (lf 123708011454617)) (node (lf 855787295844221098) (lf 8486511174787770613804) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709957996704) (lf 8634103170363527299168) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1155085) (lf 3473751) (lf 114360350015526) (lf 1155085)) (node (lf 12416508069) (lf 128651921014870) (lf 12416508069) (lf 12416508069)) (node (lf 15235326147) (lf 8412724202890844700724) (lf 15235326147) (lf 15235326147)) (node (lf 16175145189) (lf 107761266884616) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013723795) (lf 136348502523915) (lf 130855037943876) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 8043555118842196099096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12175328513094792527882) (lf 8855491097756464660534) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792661942320) (lf 127555697999884) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12550660251) (lf 819754091852234763) (lf 12550660251) (lf 12550660251)) (node (lf 1482805) (lf 9150638986443679940632) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 8634112159970596012096) (lf 132506252353681) (lf 132506252353681)) (node (lf 3219847) (lf 6272586621870053474326) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 107762877497376) (lf 1409359877)) (node (lf 15235080355) (lf 1116994970222805003) (lf 15235080355) (lf 15235080355)) (node (lf 35738356244535) (lf 819754093999734836) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 9150666053121420951658) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187979) (lf 3506533) (lf 114360618450986) (lf 1187979)) (node (lf 15637815433) (lf 1080983764853276683) (lf 15637815433) (lf 15637815433)) (node (lf 15369576645) (lf 7379535399074901999670) (lf 15369576645) (lf 15369576645)) (node (lf 131407546245323) (lf 8781316788803793485836) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12147957909) (lf 1026904286984699928) (lf 12147957909) (lf 12147957909)) (node (lf 11745452199) (lf 8633886957998994522136) (lf 11745452199) (lf 11745452199)) (node (lf 15906414733) (lf 1008908577555529786) (lf 15906414733) (lf 15906414733)) (node (lf 811091) (lf 6272613642368306118676) (lf 811091) (lf 811091))) (node (node (lf 12684796045) (lf 1008905281637974068) (lf 12684796045) (lf 12684796045)) (node (lf 30239992635415) (lf 7379517379178834346028) (lf 30239992635415) (lf 30239992635415)) (node (lf 14094467220) (lf 8412724213885960978504) (lf 14094467220) (lf 14094467220)) (node (lf 3293449) (lf 7453250300183650320406) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 7305676355290286866468) (lf 11074183301)) (node (lf 12148056227) (lf 1053947873035026439) (lf 12148056227) (lf 12148056227)) (node (lf 12819325087) (lf 8855274923874838855732) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040484) (lf 82472499068936) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1140957193) (lf 3408241) (lf 127556101013566) (lf 1140957193)) (node (lf 102815948431523) (lf 1117015862219309152) (lf 102815948431523) (lf 102815948431523)) (node (lf 56630687948871) (lf 8855301946572114755638) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177901) (lf 6272613637970259607564) (lf 16175177901) (lf 16175177901))) (node (node (lf 6715326495144419672198) (lf 837764098019508268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702701) (lf 8855274908481676066840) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 8855464078357723643962) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 828755799856988180) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 1116991672963498036) (lf 6375858207) (lf 6375858207)) (node (lf 9076653869361651826838) (lf 8855274919476792344620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1035947767908483158) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 1044943975268007958) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205138888510980100) (lf 3408201) (lf 122056797306916) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 1026930675263766600) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115557171361) (lf 8633977045384704884788) (lf 106115557171361) (lf 106115557171361)) (node (lf 8781695141208057757862) (lf 828753600028393480) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940553) (lf 3473785) (lf 14899675230) (lf 14026940553)) (node (lf 26941055082509) (lf 1080990363466727526) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 8486484158687564480566) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194347) (lf 828755799320117260) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520954929289) (lf 1026915282100977708) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855301943827497320592) (lf 1008889885857857560) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843385361) (lf 1035933474257289280) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712122552) (lf 104463537258516) (lf 16712122552) (lf 16712122552))) (node (node (lf 53330676293657) (lf 1026920779927552054) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953526425) (lf 8855337969871575646252) (lf 12953526425) (lf 12953526425)) (node (lf 52232909938719) (lf 1080992560946430038) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244321) (lf 6494019610548032061466) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 93468823470106) (lf 155653)) (node (lf 10805829785) (lf 1053942375476805643) (lf 10805829785) (lf 10805829785)) (node (lf 34638576050203) (lf 1035922479141011500) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070927) (lf 9150593986731289870426) (lf 14967070927) (lf 14967070927))) (node (node (lf 13490135177) (lf 3195211) (lf 93469628776486) (lf 13490135177)) (node (lf 10847144912192639614982) (lf 1080973870792310856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 869299194036617376) (lf 1026919677798563892) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904835916005) (lf 96766150443016) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1543675923) (lf 3416479) (lf 107764890763326) (lf 1543675923)) (node (lf 97318390292645) (lf 1080992560946429963) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 8486511180285328752694) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175194287) (lf 8191120057635816423436) (lf 16175194287) (lf 16175194287))) (node (node (lf 6789122479188201341064) (lf 1035922481624170540) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 8855419023669752184856) (lf 3959840787) (lf 3959840787)) (node (lf 15101206735) (lf 8486484164185122619456) (lf 15101206735) (lf 15101206735)) (node (lf 16577847519) (lf 7674737328758622568468) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1204359) (lf 3457325) (lf 7674611234566125731872) (lf 1204359)) (node (lf 2885984291) (lf 1026922976333217799) (lf 2885984291) (lf 2885984291)) (node (lf 12953559227) (lf 8634103141776224976940) (lf 12953559227) (lf 12953559227)) (node (lf 6913040483) (lf 8855491120846208843872) (lf 6913040483) (lf 6913040483))) (node (node (lf 9731940485) (lf 3342685) (lf 96768432144426) (lf 9731940485)) (node (lf 12416508041) (lf 136348502523990) (lf 12416508041) (lf 12416508041)) (node (lf 15235375299) (lf 8486529193584326639668) (lf 15235375299) (lf 15235375299)) (node (lf 16712081641) (lf 114358336749576) (lf 16712081641) (lf 16712081641))) (node (node (lf 29138736029715) (lf 810731499300257803) (lf 15570878534) (lf 29138736029715)) (node (lf 7449485359) (lf 8855211858086892765208) (lf 7449485359) (lf 7449485359)) (node (lf 15772377291) (lf 8265006138411358617658) (lf 15772377291) (lf 15772377291)) (node (lf 132507191877809) (lf 114358605185036) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120409073868947) (lf 864790088797028363) (lf 120409073868947) (lf 120409073868947)) (node (lf 169328347742228) (lf 7379508371979579588652) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839151123) (lf 1008916274136924232) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 7010483406417541988374) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 114359947362336) (lf 4630618117)) (node (lf 29140078338083) (lf 105558888153099) (lf 29140078338083) (lf 29140078338083)) (node (lf 34638576148527) (lf 8633895980591412068404) (lf 34638576148527) (lf 34638576148527)) (node (lf 8634112179769926238370) (lf 7453115184498247565320) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302667) (lf 3457383) (lf 12349472816) (lf 1302667)) (node (lf 1044936279761125512) (lf 1026943867054456839) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1876165) (lf 8486340043499488362550) (lf 1876165) (lf 1876165)) (node (lf 1071986469458690250) (lf 82472767504396) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 30238247673875) (lf 1116976278524854279) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 8412535036313332006936) (lf 16040583343) (lf 16040583343)) (node (lf 129756332327052) (lf 8412697184591615311930) (lf 129756332327052) (lf 129756332327052)) (node (lf 2023635) (lf 7305649324896429572116) (lf 2023635) (lf 2023635))) (node (node (lf 103364831641740) (lf 1026919680415924276) (lf 103364831641740) (lf 103364831641740)) (node (lf 11437512780695877238806) (lf 8486322023603420708908) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104422856248672326) (lf 8634103157169387765832) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260685) (lf 909828289865531414) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3522881) (lf 7010555471708161441828) (lf 188423)) (node (lf 12148121765) (lf 1080969471201902603) (lf 12148121765) (lf 12148121765)) (node (lf 35738356162593) (lf 8265006135112823734324) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 6125039683181291503624) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473609) (lf 3539313) (lf 127556503666756) (lf 3288473609)) (node (lf 129205167055019) (lf 1053967664244621323) (lf 129205167055019) (lf 129205167055019)) (node (lf 127007083520195) (lf 8633977046484216512566) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929895) (lf 1044923083875680268) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1253401) (lf 900814492802809900) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 8486367048604578218008) (lf 132504104607919) (lf 132504104607919)) (node (lf 13893198023) (lf 9150666026733141884986) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 7305703368091958116372) (lf 2023655) (lf 2023655))) (node (node (lf 10671579287) (lf 864791188308672523) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297269) (lf 8265006130714777223212) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410684874907) (lf 1035951066443415638) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 15570485270) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 12349292570) (lf 286731)) (node (lf 123708011454623) (lf 1080963975456096310) (lf 123708011454623) (lf 123708011454623)) (node (lf 1414162721943142426) (lf 8265123224305089069100) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338129) (lf 9150612001129799385178) (lf 6510338129) (lf 6510338129))) (node (node (lf 221195) (lf 3178833) (lf 12349390886) (lf 221195)) (node (lf 12282355879) (lf 119855827861590) (lf 12282355879) (lf 12282355879)) (node (lf 5570601027) (lf 1116991671688151092) (lf 5570601027) (lf 5570601027)) (node (lf 132506789404873) (lf 891813890416492552) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812127763) (lf 98965106622475) (lf 108864805060676) (lf 1812127763)) (node (lf 103915460010125) (lf 1117024658043895920) (lf 103915460010125) (lf 103915460010125)) (node (lf 936859236700815496) (lf 8486529194683838267446) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911055) (lf 7305703363693911605260) (lf 16040911055) (lf 16040911055))) (node (node (lf 828750302635278472) (lf 1080958476085461003) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12148170899) (lf 9150593950447406153752) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 8412724209487914467392) (lf 16174948553) (lf 16174948553)) (node (lf 16510730430) (lf 111060607123476) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1335435) (lf 3244337) (lf 909828290536620064) (lf 1335435)) (node (lf 3422871587) (lf 1035930177937129530) (lf 3422871587) (lf 3422871587)) (node (lf 12953559221) (lf 8855473077860397006892) (lf 12953559221) (lf 12953559221)) (node (lf 7181492323) (lf 8855473108646722584676) (lf 7181492323) (lf 7181492323))) (node (node (lf 11610988677) (lf 3490145) (lf 12349423658) (lf 11610988677)) (node (lf 11879620745) (lf 1026940570868416602) (lf 11879620745) (lf 11879620745)) (node (lf 1459205866317692932) (lf 8634112153373526245428) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1925227) (lf 130851011411976) (lf 1925227) (lf 1925227))) (node (node (lf 10268876947) (lf 837753102903230488) (lf 122059750096976) (lf 10268876947)) (node (lf 4228243495) (lf 7084360455804573614104) (lf 4228243495) (lf 4228243495)) (node (lf 14027415693) (lf 8043681238323460374586) (lf 14027415693) (lf 14027415693)) (node (lf 1085498367919587536) (lf 6272568606372032331796) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12684894363) (lf 98961818288135) (lf 12684894363) (lf 12684894363)) (node (lf 846777897163571364) (lf 8412526040109193527340) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1728659) (lf 1080973869248593992) (lf 1728659) (lf 1728659)) (node (lf 3514795) (lf 6125057705276382412822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3473723) (lf 15570567200) (lf 9463472261)) (node (lf 55528894341157) (lf 1008911878707740736) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 7379535397975390371892) (lf 12953575607) (lf 12953575607)) (node (lf 1603336999258325028) (lf 5903633718300100444168) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433735) (lf 3457387) (lf 111062486171696) (lf 1433735)) (node (lf 58826892337187) (lf 1035951068658057312) (lf 58826892337187) (lf 58826892337187)) (node (lf 1630279) (lf 7379562420672666271798) (lf 1630279) (lf 1630279)) (node (lf 1071985919098699946) (lf 6051225687487578062860) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 47832447000599) (lf 810742494416699403) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605713) (lf 7084387477402337886232) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376005711) (lf 8412724206189379584058) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 828753600833699860) (lf 1728691) (lf 1728691))) (node (node (lf 4228128799) (lf 1053941275965161483) (lf 4228128799) (lf 4228128799)) (node (lf 105015777091735) (lf 7379535393577343860780) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 8855473093253559795784) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 127555698081814) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3342661) (lf 12349374500) (lf 1237127)) (node (lf 15369412773) (lf 1116998270033264704) (lf 15369412773) (lf 15369412773)) (node (lf 175926222913568) (lf 8855301945472603127860) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012120989734) (lf 87970057289736) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 5436219409) (lf 3506547) (lf 127556637884486) (lf 5436219409)) (node (lf 8633913991695816810634) (lf 1080989264223535204) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035937878814244998) (lf 1008906378532274230) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856897071) (lf 7010501415318493364236) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18143619751945) (lf 981879285827190828) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766673) (lf 8265042148516679974936) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 8412616123096857378880) (lf 16040714439) (lf 16040714439)) (node (lf 25233924214) (lf 882806691967041556) (lf 25233924214) (lf 25233924214))) (node (node (lf 14966579351) (lf 981884783385329718) (lf 14966579351) (lf 14966579351)) (node (lf 12416639129) (lf 9150449846254446313516) (lf 12416639129) (lf 12416639129)) (node (lf 120410617757850) (lf 1035953265466703958) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490073) (lf 7453205266386399789082) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 108861986488346) (lf 548899)) (node (lf 15100813457) (lf 900822189115768890) (lf 15100813457) (lf 15100813457)) (node (lf 105015911276715) (lf 8855419034664868462636) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457250336) (lf 9150639022727563657306) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1269899) (lf 3359063) (lf 107763280150566) (lf 1269899)) (node (lf 127005875298467) (lf 125351037157387) (lf 127005875298467) (lf 127005875298467)) (node (lf 13356277955) (lf 8634058110177997701172) (lf 13356277955) (lf 13356277955)) (node (lf 15638257865) (lf 127555697967112) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403094675) (lf 9060401163) (lf 1044949475913236548) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 6862963498122637312024) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249731208) (lf 8634112154473037873206) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856716849) (lf 909828289194442764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10404224882845061103626) (lf 1116987274916986924) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12550824099) (lf 9150611964845915668504) (lf 12550824099) (lf 12550824099)) (node (lf 16174948497) (lf 8634103152771341254720) (lf 16174948497) (lf 16174948497)) (node (lf 3162371) (lf 15570468884) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3391797) (lf 127555698163744) (lf 1597603)) (node (lf 15235063971) (lf 1080966174210916410) (lf 15235063971) (lf 15235063971)) (node (lf 1548469) (lf 6863008549512073887796) (lf 1548469) (lf 1548469)) (node (lf 15772459235) (lf 9150666049822886068324) (lf 15772459235) (lf 15772459235))) (node (node (lf 139275) (lf 3391845) (lf 7674755355251759988778) (lf 139275)) (node (lf 15637717129) (lf 1053962168632688730) (lf 15637717129) (lf 15637717129)) (node (lf 15369543875) (lf 9150639001836842729524) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545428901930) (lf 7305577262904345001996) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12147957909) (lf 83571944112152) (lf 15973810286) (lf 12147957909)) (node (lf 11879702695) (lf 8264952076524132401176) (lf 11879702695) (lf 11879702695)) (node (lf 15906513093) (lf 8855337977568157040698) (lf 15906513093) (lf 15906513093)) (node (lf 1085497268139327664) (lf 82473304375316) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10805747853) (lf 981883683873701940) (lf 10805747853) (lf 10805747853)) (node (lf 846777897163456660) (lf 9150395803058917769260) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1720516) (lf 8634058121173113978952) (lf 1720516) (lf 1720516)) (node (lf 3211529) (lf 90170020102166) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3309887) (lf 91270471270436) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 1026926277485690944) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105015911309471) (lf 8412553066105004310580) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474425509) (lf 828744803935240200) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1695919) (lf 3309935) (lf 130853695766576) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 1080987064931844192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630151028807) (lf 8412580088802280210486) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726061) (lf 7453178237092054122508) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517438318590189256710) (lf 819749699509993516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215908654132681342992) (lf 8412553050711841521688) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 9150593969139103825978) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 91269397528596) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375596059) (lf 1080962875944468532) (lf 6375596059) (lf 6375596059)) (node (lf 9076653869361651925158) (lf 8412553061706957799468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586587) (lf 9150666034429723279432) (lf 6107586587) (lf 6107586587)) (node (lf 3326223) (lf 1044942875756363798) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40133852209157) (lf 3260743) (lf 108862657576996) (lf 40133852209157)) (node (lf 125906229436549) (lf 1008916276754251848) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691389089) (lf 8265042163909842763828) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777063) (lf 6493992579054663139336) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940557) (lf 3408249) (lf 13960151120) (lf 14026940557)) (node (lf 26941055131685) (lf 1053968765702455398) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 1080963973643943990) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143666798638) (lf 1044925282898968588) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1261025489527685128) (lf 1008900880973791243) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16174817457) (lf 8855337958876459368472) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434569) (lf 981890277923536960) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905775456441) (lf 12349243412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 53328528793625) (lf 1026920777309929479) (lf 53328528793625) (lf 53328528793625)) (node (lf 12416622745) (lf 8412616112101741101100) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 1053968763756265558) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 7305649328194964455450) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 7674593220167616217120) (lf 1204357)) (node (lf 123708011454609) (lf 102260353220619) (lf 123708011454609) (lf 123708011454609)) (node (lf 855787295844221082) (lf 8634085127377715462188) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101313184) (lf 8855464099248444571744) (lf 15101313184) (lf 15101313184))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 122056931524646) (lf 9887652990688889487364)) (node (lf 15637733541) (lf 128649974693899) (lf 15637733541) (lf 15637733541)) (node (lf 13624729795) (lf 8486511179185817124916) (lf 13624729795) (lf 13624729795)) (node (lf 136904835899593) (lf 1044942874816839688) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161207443) (lf 774702707851493400) (lf 111063962566726) (lf 14161207443)) (node (lf 1433647) (lf 8264916047727113371672) (lf 1433647) (lf 1433647)) (node (lf 14698537163) (lf 9150639002936354357302) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792661942320) (lf 7305766414088694906892) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14698143899) (lf 837768495797583924) (lf 14698143899) (lf 14698143899)) (node (lf 29140480991253) (lf 9150666008041444212760) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906933904) (lf 9150620994035402981440) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227907) (lf 828747003898052630) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 7674737335355692335136) (lf 2483101701)) (node (lf 12013887651) (lf 1116994971498381370) (lf 12013887651) (lf 12013887651)) (node (lf 35738356244527) (lf 8043600170231632674868) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 5534653800828964536328) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187975) (lf 3539301) (lf 15570649130) (lf 1187975)) (node (lf 15637880969) (lf 1080983766665396314) (lf 15637880969) (lf 15637880969)) (node (lf 13490495621) (lf 837769592020877366) (lf 13490495621) (lf 13490495621)) (node (lf 131407546245291) (lf 5903633720499123699724) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12147925125) (lf 1026904287253135384) (lf 12147925125) (lf 12147925125)) (node (lf 12819226795) (lf 8855247886883911794712) (lf 12819226795) (lf 12819226795)) (node (lf 129756332376260) (lf 1026922976333447226) (lf 129756332376260) (lf 129756332376260)) (node (lf 811059) (lf 828750302298767380) (lf 811059) (lf 811059))) (node (node (lf 87971266199692) (lf 1008905279020367883) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638307581975) (lf 819749695953223724) (lf 34638307581975) (lf 34638307581975)) (node (lf 1605780) (lf 8486511190180933402696) (lf 1605780) (lf 1605780)) (node (lf 3326217) (lf 93468555034646) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 7453250307880231714852) (lf 13221666949)) (node (lf 15369281699) (lf 1053947874981527616) (lf 15369281699) (lf 15369281699)) (node (lf 12819292335) (lf 9150422829054728552500) (lf 12819292335) (lf 12819292335)) (node (lf 1062975421309026468) (lf 8191029983444245594120) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 2214731789) (lf 3441009) (lf 1071961177267748926) (lf 2214731789)) (node (lf 129204227498147) (lf 1035953267681312868) (lf 129204227498147) (lf 129204227498147)) (node (lf 98530627489893313900199942) (lf 900819986804178998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 7305631306099873546252) (lf 1941733) (lf 1941733))) (node (node (lf 711652314142883974) (lf 864785690750451723) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783085) (lf 9150422813661565763608) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448523) (lf 9150611983537613340730) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 7231889370199221420052) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829787) (lf 837769595309211702) (lf 10805829787) (lf 10805829787)) (node (lf 9076653868811560468630) (lf 9150422824656682041388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 1053962166686400598) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277077) (lf 111060741341206) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143287027277830) (lf 3424585) (lf 15570599972) (lf 9740205143287027277830)) (node (lf 56628540137507) (lf 1026930672914726923) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115288670369) (lf 8855337974269622157364) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076843046387410583718) (lf 91268592222216) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879587985) (lf 3506553) (lf 1900728) (lf 11879587985)) (node (lf 1351106279510458404) (lf 1080990361923141643) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1477224663142154308) (lf 8634058111277509328950) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 132507192090831) (lf 7010528436916257636364) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 101715631349911) (lf 1026915279751708683) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466419) (lf 1026904284635775000) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502259728) (lf 1053947873035206720) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905708339384) (lf 7453367392674450538516) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 53330676293649) (lf 1035927976698888199) (lf 53330676293649) (lf 53330676293649)) (node (lf 16711688377) (lf 9150485875051465343020) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393488019486) (lf 1117021358502264918) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277089) (lf 828755800259641370) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 8191120065332397817882) (lf 286725)) (node (lf 12953329823) (lf 1053942377691824182) (lf 12953329823) (lf 12953329823)) (node (lf 1414164371814629418) (lf 1053936877918928940) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070879) (lf 8486529214475047567450) (lf 14967070879) (lf 14967070879))) (node (node (lf 7379382255801213173892) (lf 3244363) (lf 96768163708966) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 1080973871060746312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869298094524989600) (lf 1035926877187522612) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 128108608659657) (lf 1044931879700398088) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812111379) (lf 3383707) (lf 108864402407486) (lf 1812111379)) (node (lf 103915460059301) (lf 1117021359509012586) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035269) (lf 8634085132875273601078) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943847) (lf 1044928581433901068) (lf 16040943847) (lf 16040943847))) (node (node (lf 720660063086346376) (lf 1053936879865249836) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282405043) (lf 9150566928849641881624) (lf 12282405043) (lf 12282405043)) (node (lf 16174948559) (lf 8634058116775067467840) (lf 16174948559) (lf 16174948559)) (node (lf 16577716415) (lf 108861583835156) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1335431) (lf 3522861) (lf 93469226123296) (lf 1335431)) (node (lf 3422855203) (lf 1026922978682372154) (lf 3422855203) (lf 3422855203)) (node (lf 12685107381) (lf 8855464070661142249516) (lf 12685107381) (lf 12685107381)) (node (lf 7181475939) (lf 9150639026026098540640) (lf 7181475939) (lf 7181475939))) (node (node (lf 11611021453) (lf 3318163) (lf 1044931881982099498) (lf 11611021453)) (node (lf 15637880999) (lf 1008926169741606919) (lf 15637880999) (lf 15637880999)) (node (lf 1613893) (lf 8634103146174271488052) (lf 1613893) (lf 1613893)) (node (lf 16175145161) (lf 1044949471886704648) (lf 16175145161) (lf 16175145161))) (node (node (lf 29138736029701) (lf 810731505138958360) (lf 130855172161606) (lf 29138736029701)) (node (lf 3154468903) (lf 9150359763266782461976) (lf 3154468903) (lf 3154468903)) (node (lf 8634058124478159274122) (lf 8412580091001303466042) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057856721) (lf 122055186694156) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8043618172539877081226) (lf 864790093830291508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916265447573) (lf 810742496698466348) (lf 103916265447573) (lf 103916265447573)) (node (lf 12470404365078690807826) (lf 1026930672914841672) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3326211) (lf 7453205264187376533526) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 1044949473497317408) (lf 2483200005)) (node (lf 55528357404707) (lf 105562445103168) (lf 55528357404707) (lf 55528357404707)) (node (lf 11732412989545260630046) (lf 8855256909476329340980) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069))) (node (node (lf 1433739) (lf 3359083) (lf 127555698294832) (lf 1433739)) (node (lf 1044936280432230536) (lf 1026943869403299936) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1613957) (lf 8633913996089433210934) (lf 1613957) (lf 1613957)) (node (lf 1071986469458690218) (lf 1044917586317459468) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 47830433718291) (lf 1116976279532273688) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 8486322012608304431128) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 8634058113476532584506) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 90169885884436) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 1035926879402246196) (lf 1302559) (lf 1302559)) (node (lf 105015777091763) (lf 8633895976193365557292) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104422856248672278) (lf 8855464086054305038408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293453) (lf 936849887629803542) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3547567) (lf 96768029491236) (lf 319495)) (node (lf 11611185285) (lf 1116998268757737479) (lf 11611185285) (lf 11611185285)) (node (lf 175926223028272) (lf 8412580087702768582708) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219142) (lf 828750301493461000) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957257) (lf 3359091) (lf 936857586492899398) (lf 5435957257)) (node (lf 129205167022243) (lf 1053967666459263076) (lf 129205167022243) (lf 129205167022243)) (node (lf 127007486189767) (lf 8855337975369133785142) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129856929871) (lf 8781370831999322030092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 18143619768341) (lf 94567060389932) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 8633941001194523066392) (lf 12953460909) (lf 12953460909)) (node (lf 14966972619) (lf 900825484362317888) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 7453277320681902964756) (lf 2023607) (lf 2023607))) (node (node (lf 12819095707) (lf 900819990092513334) (lf 12819095707) (lf 12819095707)) (node (lf 12953526455) (lf 8412580083304722071596) (lf 12953526455) (lf 12953526455)) (node (lf 122060489244874) (lf 1053965465221333078) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293463) (lf 130851950936086) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 127555698114586) (lf 548875)) (node (lf 12953329817) (lf 1116992772206690358) (lf 12953329817) (lf 12953329817)) (node (lf 11584834533905444192282) (lf 8412697176895033917484) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510338081) (lf 8855473103149164445786) (lf 6510338081) (lf 6510338081))) (node (node (lf 352267) (lf 3244369) (lf 999900283486847014) (lf 352267)) (node (lf 15503581351) (lf 119856096297046) (lf 15503581351) (lf 15503581351)) (node (lf 5033746499) (lf 8265123228703135580212) (lf 5033746499) (lf 5033746499)) (node (lf 16175145191) (lf 936849886690279432) (lf 16175145191) (lf 16175145191))) (node (node (lf 5570224147) (lf 100064618266635) (lf 1044943978355015748) (lf 5570224147)) (node (lf 130303739076749) (lf 1117024657037197323) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 8634103147273783115830) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911023) (lf 96766418878476) (lf 16040911023) (lf 16040911023))) (node (node (lf 828750302635262088) (lf 1116987273641295879) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550856883) (lf 8486529178191163850776) (lf 12550856883) (lf 12550856883)) (node (lf 14027399313) (lf 8634085138372831739968) (lf 14027399313) (lf 14027399313)) (node (lf 16510599358) (lf 8781559987581718446100) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1597579) (lf 3260721) (lf 936849888300892192) (lf 1597579)) (node (lf 11208532131) (lf 1035930175722176523) (lf 11208532131) (lf 11208532131)) (node (lf 12953559213) (lf 9150620983040286703660) (lf 12953559213) (lf 12953559213)) (node (lf 6913024067) (lf 9150621013826612281444) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155205) (lf 3514795) (lf 127555698245674) (lf 1155205)) (node (lf 15637815461) (lf 1026940568519524363) (lf 15637815461) (lf 15637815461)) (node (lf 13490495683) (lf 8855473082258443518004) (lf 13490495683) (lf 13490495683)) (node (lf 61030076604459) (lf 6124985642184786214924) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147925139) (lf 864774700399067160) (lf 15570960464) (lf 12147925139)) (node (lf 7449468967) (lf 7379508360984463310872) (lf 7449468967) (lf 7449468967)) (node (lf 15906463941) (lf 8265042167208377647162) (lf 15906463941) (lf 15906463941)) (node (lf 1085498367919587504) (lf 828744804740546580) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403094669) (lf 98965106901044) (lf 10403094669) (lf 10403094669)) (node (lf 846777897163571348) (lf 8486313016404165951532) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569923) (lf 1117002666804428872) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 6272631657866327261206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 1044957170078826528) (lf 10000343173)) (node (lf 55528357404677) (lf 1008911876090232843) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953575599) (lf 837768492509249588) (lf 12953575599) (lf 12953575599)) (node (lf 1603336999258325028) (lf 6051207670890045292552) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695879) (lf 3539307) (lf 114361021104176) (lf 1695879)) (node (lf 58827831877675) (lf 1053965467167572064) (lf 58827831877675) (lf 58827831877675)) (node (lf 47833655337027) (lf 864791189785149494) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175177963) (lf 6272586616372495335436) (lf 16175177963) (lf 16175177963))) (node (node (lf 47832446984211) (lf 810742500255236140) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446957) (lf 7379535382582227583000) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747535) (lf 8486511182484352008250) (lf 7449747535) (lf 7449747535)) (node (lf 135255098540210) (lf 7231871355800711905300) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 6375612447) (lf 1053941278180196404) (lf 6375612447) (lf 6375612447)) (node (lf 135802505339063) (lf 837764094462738476) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376087635) (lf 9150620998433449492552) (lf 6376087635) (lf 6376087635)) (node (lf 3244303) (lf 1071957876451164182) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3162439) (lf 127555698196516) (lf 1368199)) (node (lf 15369281669) (lf 109960223178824) (lf 15369281669) (lf 15369281669)) (node (lf 106115691421881) (lf 9150449850652492824628) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777123) (lf 8191075019440519381000) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9731940489) (lf 3539315) (lf 936859785516154954) (lf 9731940489)) (node (lf 8633913990596238000266) (lf 1117018060974129252) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1035941177416278150) (lf 1026920777310191670) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076833871) (lf 7305649320498383061004) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10330320810210796666888) (lf 981879282806915083) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607917) (lf 8412616101106624823320) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040845519) (lf 8486403099391829803072) (lf 16040845519) (lf 16040845519)) (node (lf 25233924214) (lf 891813891221798932) (lf 25233924214) (lf 25233924214))) (node (node (lf 14966841503) (lf 981884783653765174) (lf 14966841503) (lf 14966841503)) (node (lf 16711622839) (lf 900814489246040108) (lf 16711622839) (lf 16711622839)) (node (lf 794715) (lf 1053967664244621398) (lf 794715) (lf 794715)) (node (lf 3162395) (lf 7674566195271317061658) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 111061009776666) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 900822184887795723) (lf 15101075617) (lf 15101075617)) (node (lf 105015911276699) (lf 9150566939844758159404) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025113761) (lf 9150666044325327929434) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1400971) (lf 3408215) (lf 108862791794726) (lf 1400971)) (node (lf 127005875364007) (lf 126452897726550) (lf 127005875364007) (lf 127005875364007)) (node (lf 13624713411) (lf 8855419039062914973748) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803301) (lf 1071957875511640072) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161191059) (lf 123154362793995) (lf 122058944790596) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 7379472332187444281368) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 8855473083357955145782) (lf 1663051) (lf 1663051)) (node (lf 202317723713616) (lf 936849886958714892) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10404368998033136959498) (lf 819754091852234759) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12550824083) (lf 8634112137980363456536) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353737) (lf 8855464081656258527296) (lf 132506252353737) (lf 132506252353737)) (node (lf 3187075) (lf 130851816718356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 1071957877122252832) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1080966172666970123) (lf 11476983971) (lf 11476983971)) (node (lf 1548461) (lf 7084369478396991160372) (lf 1548461) (lf 1548461)) (node (lf 15369789635) (lf 9150639029324633423974) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 3424613) (lf 111062083518506) (lf 647185)) (node (lf 12416589961) (lf 1053962166686400523) (lf 12416589961) (lf 12416589961)) (node (lf 15369543875) (lf 9150666023434607001652) (lf 15369543875) (lf 15369543875)) (node (lf 1630361895557480490) (lf 7453151215494289850380) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1253525) (lf 981868290710913048) (lf 1253525) (lf 1253525)) (node (lf 12819243183) (lf 8412526029114077249560) (lf 12819243183) (lf 12819243183)) (node (lf 14027366541) (lf 9150485882748046737466) (lf 14027366541) (lf 14027366541)) (node (lf 974947) (lf 8781325800401094754324) (lf 974947) (lf 974947))) (node (node (lf 12684894357) (lf 981883684142137396) (lf 12684894357) (lf 12684894357)) (node (lf 1499191) (lf 6863008545114027376684) (lf 1499191) (lf 1499191)) (node (lf 1720468) (lf 8855419050058031251528) (lf 1720468) (lf 1720468)) (node (lf 3227913) (lf 91269531746326) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3326271) (lf 828755800930730020) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 1035933476472012864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819325111) (lf 8486340042399976734772) (lf 12819325111) (lf 12819325111)) (node (lf 128108474179749) (lf 7231799291609604079624) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7600842271574581133446) (lf 3342703) (lf 891817192172601406) (lf 7600842271574581133446)) (node (lf 90068884532267569981440010) (lf 1080987063388209163) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630687899719) (lf 8486367065097252634678) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177957) (lf 84671790792716) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517546408279848181766) (lf 837764097751072812) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11216124826914795126800) (lf 8486340027006813945880) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989319) (lf 8486529196882861523002) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 8781397857995132813332) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112407) (lf 1116991672695062580) (lf 4228112407) (lf 4228112407)) (node (lf 9076653869361651925142) (lf 8486340038001930223660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107521051) (lf 1008926169741606998) (lf 6107521051) (lf 6107521051)) (node (lf 3178773) (lf 108861718052886) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 111061680865316) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 1008916277022687304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 8412616116499787612212) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 828752500516749320) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715081) (lf 3424633) (lf 127557308973136) (lf 10805715081)) (node (lf 26941055131661) (lf 1053968763756265483) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 1116992771199778870) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143398363182) (lf 8781388846397831544844) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1261025489527668744) (lf 1008900883859898412) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16174686353) (lf 9150485864056349065240) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 1008911876090413120) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712122600) (lf 127555698065428) (lf 16712122600) (lf 16712122600))) (node (node (lf 53330676293663) (lf 1026920779659116598) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711622837) (lf 8486403088396713525292) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034767) (lf 1080990361923141718) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 7453223280784909303834) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 91270202834976) (lf 1335429)) (node (lf 8265006124671624741008) (lf 981886982677020730) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844155546) (lf 8855446056262632734764) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709957996704) (lf 9150612004428334268512) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1206973497100812292) (lf 3359067) (lf 15570616358) (lf 1206973497100812292)) (node (lf 12416589991) (lf 128652189450326) (lf 12416589991) (lf 12416589991)) (node (lf 14161600707) (lf 8634085131775761973300) (lf 14161600707) (lf 14161600707)) (node (lf 16712016101) (lf 108860778528776) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161240211) (lf 774702708119928856) (lf 114362497499206) (lf 14161240211)) (node (lf 3288719403) (lf 8412490000317058220056) (lf 3288719403) (lf 3288719403)) (node (lf 15772278987) (lf 9150666024534118629430) (lf 15772278987) (lf 15772278987)) (node (lf 202317723467824) (lf 107761535320076) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12550627475) (lf 837768490630152203) (lf 12550627475) (lf 12550627475)) (node (lf 169328347856932) (lf 6715425585324827770924) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728595) (lf 8855491103254022799424) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 7010456384819777716246) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 108862389141536) (lf 4630585349)) (node (lf 15235113123) (lf 900825487650652224) (lf 15235113123) (lf 15235113123)) (node (lf 35738356244511) (lf 8264961099116549947444) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 6051162634893771505672) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302673) (lf 3359079) (lf 130853293113386) (lf 1302673)) (node (lf 828759099600830600) (lf 1117012562409111559) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15369576645) (lf 8043618185729653817398) (lf 15369576645) (lf 15369576645)) (node (lf 131407411962059) (lf 6124994649384040972300) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220741) (lf 1035911486239457304) (lf 1220741) (lf 1220741)) (node (lf 16040452267) (lf 9150395792063801491480) (lf 16040452267) (lf 16040452267)) (node (lf 114362766885004) (lf 1035930175722405946) (lf 114362766885004) (lf 114362766885004)) (node (lf 679987) (lf 7453205263087864905748) (lf 679987) (lf 679987))) (node (node (lf 103364831690900) (lf 1008905281906409524) (lf 103364831690900) (lf 103364831690900)) (node (lf 65424633159703) (lf 8043600165833586163756) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 8634085142770878251080) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 828759098526138390) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 93469494558756) (lf 13221798021)) (node (lf 99517413499043) (lf 1053947873035026443) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819292319) (lf 7379562419573154644020) (lf 12819292319) (lf 12819292319)) (node (lf 1062977070777794724) (lf 1044917586049024008) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 3288473613) (lf 3457393) (lf 891820490707484740) (lf 3288473613)) (node (lf 129205167038635) (lf 1035953265466703883) (lf 129205167038635) (lf 129205167038635)) (node (lf 98531217785703672605851654) (lf 8043681236124437119030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 7453205258689818394636) (lf 15906676909) (lf 15906676909))) (node (node (lf 819738705199775878) (lf 900814488306286599) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 132503030849709) (lf 7379562404179991855128) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448519) (lf 8634112156672061128762) (lf 14027448519) (lf 14027448519)) (node (lf 2040055) (lf 7453250299084138692628) (lf 2040055) (lf 2040055))) (node (node (lf 10805829783) (lf 837769590141796363) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719541) (lf 7379562415175108132908) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066955) (lf 1080983764853276758) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 114359276273686) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13490004101) (lf 3457353) (lf 130852890460196) (lf 13490004101)) (node (lf 56628540203047) (lf 1026930675532202056) (lf 56628540203047) (lf 56628540203047)) (node (lf 869299194305118384) (lf 9150485879449511854132) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266164902) (lf 1044926382142177288) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14027071633) (lf 3539321) (lf 15973417070) (lf 14027071633)) (node (lf 1351106279510458380) (lf 1117019160485757030) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1477220814650114056) (lf 8855419040162426601526) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507192090799) (lf 7305676342096147333132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88520954912905) (lf 1026915282369413164) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691421747) (lf 1080947480969527320) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540187664) (lf 1116998268757917760) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712007864) (lf 107762072190996) (lf 16712007864) (lf 16712007864))) (node (node (lf 10625612834976808763408) (lf 1035927978913873974) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 16711622809) (lf 981879282807259180) (lf 16711622809) (lf 16711622809)) (node (lf 15101321435) (lf 1117024657037197398) (lf 15101321435) (lf 15101321435)) (node (lf 3178789) (lf 7010528444612839030810) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 1044928582373425178) (lf 548869)) (node (lf 15100813471) (lf 1080963975187660854) (lf 15100813471) (lf 15100813471)) (node (lf 1414164371814629402) (lf 1080958476085805100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708908190) (lf 8634103167064992415834) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1138699) (lf 3293515) (lf 909828290939273254) (lf 1138699)) (node (lf 12282290339) (lf 1117002667811340360) (lf 12282290339) (lf 12282290339)) (node (lf 4765294659) (lf 1053941275965440052) (lf 4765294659) (lf 4765294659)) (node (lf 15638257893) (lf 855785093397463048) (lf 15638257893) (lf 15638257893))) (node (node (lf 3422724115) (lf 83571943604235) (lf 114361960628286) (lf 3422724115)) (node (lf 95119232770189) (lf 1117021358502264843) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 8855446061760190873654) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943823) (lf 828759097855049740) (lf 16040943823) (lf 16040943823))) (node (node (lf 828750302635278484) (lf 1053936877918584843) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550840499) (lf 8412724187497681911832) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595529) (lf 8855419045659984740416) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040845503) (lf 1044943975133790228) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1597575) (lf 3178801) (lf 96767761055776) (lf 1597575)) (node (lf 6644080675) (lf 1026922976333217803) (lf 6644080675) (lf 6644080675)) (node (lf 12685107373) (lf 9150611975841031946284) (lf 12685107373) (lf 12685107373)) (node (lf 6778806339) (lf 9150666047623862812768) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187981) (lf 3342687) (lf 891813892698193962) (lf 1187981)) (node (lf 15637733513) (lf 1008926172358901850) (lf 15637733513) (lf 15637733513)) (node (lf 55530236715075) (lf 8855464075059188760628) (lf 55530236715075) (lf 55530236715075)) (node (lf 16712016073) (lf 122054918258696) (lf 16712016073) (lf 16712016073))) (node (node (lf 1243006692703223812) (lf 819738704125280280) (lf 122059347443786) (lf 1243006692703223812)) (node (lf 4228243499) (lf 6715425574329711493144) (lf 4228243499) (lf 4228243499)) (node (lf 14027415749) (lf 9150449853951027707962) (lf 14027415749) (lf 14027415749)) (node (lf 132507057660081) (lf 15570403340) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805797013) (lf 900818890580885556) (lf 10805797013) (lf 10805797013)) (node (lf 101716973625493) (lf 8043591158634331406380) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794259) (lf 1035937872303800392) (lf 1794259) (lf 1794259)) (node (lf 3449251) (lf 7674566193072293806102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 8781587015776552484896) (lf 4630683653)) (node (lf 55528894275619) (lf 981890280943468608) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691405495) (lf 9150404814656219037748) (lf 106115691405495) (lf 106115691405495)) (node (lf 195719848542276) (lf 828743704423596040) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1695883) (lf 3391851) (lf 107763951239216) (lf 1695883)) (node (lf 1044936280432214152) (lf 1026943867054456843) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15369543813) (lf 8855274924974350483510) (lf 15369543813) (lf 15369543813)) (node (lf 1071986469458493610) (lf 8781325796003048243212) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650343447) (lf 1116976279800709144) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416622125) (lf 8633895965198249279512) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465227) (lf 8855419042361449857082) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 6272640663966070390804) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 1035926877187244043) (lf 2214846491) (lf 2214846491)) (node (lf 101717107957927) (lf 8855256905078282829868) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419007622332438) (lf 9150611991234194735176) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326221) (lf 12349259798) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3227973) (lf 1044931881579446308) (lf 581639)) (node (lf 15369347237) (lf 1116998269764829248) (lf 15369347237) (lf 15369347237)) (node (lf 175926223028256) (lf 8486367063997741006900) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219110) (lf 7305631303900850290696) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288604689) (lf 3391859) (lf 13289062470) (lf 3288604689)) (node (lf 6862972516324592599178) (lf 1080989263955099748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927851487757353094) (lf 9150485880549023481910) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856929839) (lf 6272631652368769122316) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13745439023113) (lf 94563771711499) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879686289) (lf 9150449835259330035736) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 8043681241621995257920) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 96766955749396) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579355) (lf 100064618528822) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719513) (lf 8486367059599694495788) (lf 106115288719513) (lf 106115288719513)) (node (lf 122060489244826) (lf 1080987063388209238) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326231) (lf 6272613645666841002010) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 7453340374375221149722) (lf 286739)) (node (lf 15100813465) (lf 864793392096739386) (lf 15100813465) (lf 15100813465)) (node (lf 105016045559979) (lf 8486484153190006341676) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332689952801) (lf 9150621008329054142554) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 614411) (lf 3342673) (lf 127555698212902) (lf 614411)) (node (lf 15503646887) (lf 123154362794070) (lf 15503646887) (lf 15503646887)) (node (lf 5570617411) (lf 8412697181293080428596) (lf 5570617411) (lf 5570617411)) (node (lf 136904835915977) (lf 12349145096) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5570256915) (lf 102263641554955) (lf 111063828348996) (lf 5570256915)) (node (lf 6936768500368374268044) (lf 6641602569237720039448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044945627757707400) (lf 8855464076158700388406) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855513644349823500462) (lf 1044931879968833548) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269787) (lf 1116987274648551468) (lf 1269787) (lf 1269787)) (node (lf 12282388643) (lf 8634103130781108699160) (lf 12282388643) (lf 12282388643)) (node (lf 16175079633) (lf 9150593972437638709312) (lf 16175079633) (lf 16175079633)) (node (lf 15973728446) (lf 114359142055956) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1335443) (lf 3309873) (lf 12349341728) (lf 1335443)) (node (lf 11476967587) (lf 1053944576446644282) (lf 11476967587) (lf 11476967587)) (node (lf 1581245) (lf 9150638997438796218412) (lf 1581245) (lf 1581245)) (node (lf 7181459523) (lf 8855491123045232099428) (lf 7181459523) (lf 7181459523))) (node (node (lf 11610988677) (lf 3539297) (lf 107763548586026) (lf 11610988677)) (node (lf 12416491657) (lf 1026940571136852058) (lf 12416491657) (lf 12416491657)) (node (lf 125907571876035) (lf 9150620987438333214772) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098570) (lf 6272559594774731063308) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1220755) (lf 900803497418096664) (lf 130855843250256) (lf 1220755)) (node (lf 7449600047) (lf 810731501582188568) (lf 7449600047) (lf 7449600047)) (node (lf 13624713357) (lf 8412616119798322495546) (lf 13624713357) (lf 13624713357)) (node (lf 1085498367919390896) (lf 7305586274501646270484) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12684845205) (lf 98961818288139) (lf 12684845205) (lf 12684845205)) (node (lf 828761849185206420) (lf 8633886968994110799916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569875) (lf 8412697192288196706376) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 828752501456273430) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 6272640672762163413028) (lf 11074084997)) (node (lf 55528894275589) (lf 1026926277217255488) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953575583) (lf 8043618184630142189620) (lf 12953575583) (lf 12953575583)) (node (lf 195719848296484) (lf 6124994647185017716744) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433759) (lf 3162479) (lf 122057602613296) (lf 1433759)) (node (lf 58827831894059) (lf 1053965465221333003) (lf 58827831894059) (lf 58827831894059)) (node (lf 56629748359235) (lf 8043645207327418089526) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726117) (lf 6493947545257412608012) (lf 15906726117) (lf 15906726117))) (node (node (lf 47832447049751) (lf 819749699241558060) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672337) (lf 837753099346460696) (lf 62125695672337) (lf 62125695672337)) (node (lf 5302214727) (lf 8634085135074296856634) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 7305658332095684329492) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 1080962875676033076) (lf 2080595991) (lf 2080595991)) (node (lf 135802102669463) (lf 8043618180232095678508) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376087579) (lf 8855491107652069310536) (lf 6376087579) (lf 6376087579)) (node (lf 3260687) (lf 104463671476246) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3211591) (lf 107763145932836) (lf 1630343)) (node (lf 99517413499013) (lf 109960491614280) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421873) (lf 900818887292551220) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805726957799) (lf 1044923083607244808) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10805715085) (lf 3252619) (lf 13557497930) (lf 10805715085)) (node (lf 8633913991695749628042) (lf 1117018059967332363) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1035941177349128326) (lf 1035927976699150390) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076833839) (lf 7453223273088327909388) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1261025489527685140) (lf 981879286095626284) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 132503030833297) (lf 8486403077401597247512) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 8633977051981774651456) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 909828289731313684) (lf 25233924214) (lf 25233924214))) (node (node (lf 1318945) (lf 1008906381149601846) (lf 1318945) (lf 1318945)) (node (lf 136901614297241) (lf 8043681230626878980140) (lf 136901614297241) (lf 136901614297241)) (node (lf 23354671194) (lf 1080989262411497558) (lf 23354671194) (lf 23354671194)) (node (lf 3195163) (lf 6272631660065350516762) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 15570518042) (lf 1106053)) (node (lf 123705863905425) (lf 900822189384204346) (lf 123705863905425) (lf 123705863905425)) (node (lf 105015911211163) (lf 8412724198492798189612) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101313232) (lf 8486529217773582450784) (lf 15101313232) (lf 15101313232))) (node (node (lf 1663115) (lf 3424599) (lf 111061815083046) (lf 1663115)) (node (lf 8486322024707295297670) (lf 126453166162006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161584323) (lf 9150566944242804670516) (lf 14161584323) (lf 14161584323)) (node (lf 132506789388489) (lf 104462731952136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403111059) (lf 131950455947275) (lf 15570862148) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 774702704563159064) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175256455500754599946) (lf 9150620988537844842550) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 202317723713584) (lf 12349177868) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10671579283) (lf 819754097288069172) (lf 10671579283) (lf 10671579283)) (node (lf 6863008549520194945170) (lf 8855473066865280729112) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178546321) (lf 9150611986836148224064) (lf 132505178546321) (lf 132505178546321)) (node (lf 3195139) (lf 5903651740395191353366) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3473717) (lf 104464342564896) (lf 872488965)) (node (lf 12013854883) (lf 1116994971229945914) (lf 12013854883) (lf 12013854883)) (node (lf 1564735) (lf 7379517383576880857140) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 9150666050922397696102) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044590002182) (lf 3457381) (lf 1044946175633473578) (lf 81605370723245044590002182)) (node (lf 15637881009) (lf 1053962168901124186) (lf 15637881009) (lf 15637881009)) (node (lf 1646789) (lf 7084387493895012302902) (lf 1646789) (lf 1646789)) (node (lf 13355938164155175485482) (lf 81373255860236) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10268876933) (lf 1008889888475185176) (lf 10268876933) (lf 10268876933)) (node (lf 16040468655) (lf 8486313005409049673752) (lf 16040468655) (lf 16040468655)) (node (lf 15906513037) (lf 981886979388653626) (lf 15906513037) (lf 15906513037)) (node (lf 974899) (lf 7453178241490100633620) (lf 974899) (lf 974899))) (node (node (lf 12684894349) (lf 1008905279020367879) (lf 12684894349) (lf 12684894349)) (node (lf 34638307680295) (lf 7084369473998944649260) (lf 34638307680295) (lf 34638307680295)) (node (lf 14094467220) (lf 9150566955237920948296) (lf 14094467220) (lf 14094467220)) (node (lf 3260681) (lf 6494019608349008805910) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 7010528450110397169700) (lf 13221601413)) (node (lf 11611185315) (lf 1035933474257109003) (lf 11611185315) (lf 11611185315)) (node (lf 12819325103) (lf 8633913994989921583156) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040516) (lf 7305586267904576503816) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1187857) (lf 3375473) (lf 12752191550) (lf 1187857)) (node (lf 102816082665643) (lf 1117015861950873696) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630687883331) (lf 8633941017687197483062) (lf 56630687883331) (lf 56630687883331)) (node (lf 1974509) (lf 6125039685380314759180) (lf 1974509) (lf 1974509))) (node (node (lf 84023517546408279781031942) (lf 837764092583575563) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11216124835161333678096) (lf 8633913979596758794264) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731143) (lf 8634103149472806371386) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 6494019607249497178132) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596055) (lf 1116991671687872523) (lf 6375596055) (lf 6375596055)) (node (lf 9076626847213796245654) (lf 8633913990591875072044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1026940568519524438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 8191246163922941165590) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 114360215797796) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 1026930672914726919) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 8486403092794760036404) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266394278) (lf 90169080578056) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456905) (lf 3449251) (lf 1071971072872398928) (lf 11879456905)) (node (lf 24741897609229) (lf 1053968765970890854) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 8412697182392592056374) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090855) (lf 6272640659568023879692) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715094462613) (lf 1026915279751708679) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607889) (lf 981868287690981400) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750363153) (lf 1026926274868330560) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905708339384) (lf 1071957876316946452) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 35736342700049) (lf 1026920777309929483) (lf 35736342700049) (lf 35736342700049)) (node (lf 136901614280857) (lf 8633977040986658373676) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232909938767) (lf 1117019159478976598) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178785) (lf 6272640667264605274138) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 828755800662294560) (lf 1597573)) (node (lf 1335331) (lf 1008908580172857402) (lf 1335331) (lf 1335331)) (node (lf 846779546229620890) (lf 9150593961442522431532) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101198496) (lf 8634112177562782056544) (lf 15101198496) (lf 15101198496))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 130853024677926) (lf 9887652990688889487364)) (node (lf 11879637129) (lf 131950455947350) (lf 11879637129) (lf 11879637129)) (node (lf 15235342531) (lf 8855446060660679245876) (lf 15235342531) (lf 15235342531)) (node (lf 15638241481) (lf 1044943974328483848) (lf 15638241481) (lf 15638241481))) (node (node (lf 7748434236364146507923) (lf 810731499300257799) (lf 1044949476047454278) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 8486276976612030644248) (lf 3288719399) (lf 3288719399)) (node (lf 14698504387) (lf 7379562422871689527354) (lf 14698504387) (lf 14698504387)) (node (lf 132507192074449) (lf 108861046964236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698111123) (lf 837768496066019380) (lf 14698111123) (lf 14698111123)) (node (lf 169328347856916) (lf 6862999537914772619308) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107619411) (lf 9150639008433912496192) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 84672461881366) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1044943975939096608) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 900825487919087680) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356211759) (lf 8412535051706494795828) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442819) (lf 6272523563778688778248) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433745) (lf 3408231) (lf 891813893100847152) (lf 1433745)) (node (lf 1044936280432230564) (lf 1117012563415990362) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13490495621) (lf 8264979114614571089974) (lf 13490495621) (lf 13490495621)) (node (lf 131407411962027) (lf 6272568601973985820684) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1482901) (lf 1053925884748972056) (lf 1482901) (lf 1482901)) (node (lf 12819226791) (lf 6863008534118911098904) (lf 12819226791) (lf 12819226791)) (node (lf 129756332376204) (lf 1080966172667199546) (lf 129756332376204) (lf 129756332376204)) (node (lf 1666396739890462770) (lf 87970862596116) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 103364831690892) (lf 1026919680147488820) (lf 103364831690892) (lf 103364831690892)) (node (lf 11437512784544503578662) (lf 8264961094718503436332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 8855446071655795523656) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 96767089967126) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3473729) (lf 1044928583044513828) (lf 1105927)) (node (lf 125905692565667) (lf 1053947875249963072) (lf 125905692565667) (lf 125905692565667)) (node (lf 7084410014100092207262) (lf 864790090273521716) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 6272586614173472079880) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3482023) (lf 936856486981271620) (lf 5435957261)) (node (lf 102816082649251) (lf 1035953267949748324) (lf 102816082649251) (lf 102816082649251)) (node (lf 98531217821735768226848774) (lf 8412616117599299239990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941677) (lf 7674566187574735667212) (lf 1941677) (lf 1941677))) (node (node (lf 819742003801809030) (lf 900814492534374444) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12953460911) (lf 8043645190834743672856) (lf 12953460911) (lf 12953460911)) (node (lf 14966989007) (lf 9150620990736868098106) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 93468420816916) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819112095) (lf 837769595577647158) (lf 12819112095) (lf 12819112095)) (node (lf 12416639157) (lf 864785692227010604) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 1117012562409111638) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 1044949472826228758) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10268844169) (lf 3490121) (lf 6494019617145101828134) (lf 10268844169)) (node (lf 10846928735012479320070) (lf 1035937874518523976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869299194305118368) (lf 981883680853770292) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870067985174806694) (lf 6494019600652427411464) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 3187075) (lf 127558248497246) (lf 14027202705)) (node (lf 1351104630041640972) (lf 1117019160754192486) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1477224663142154248) (lf 9150566945342316298294) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16175194343) (lf 7453250294686092181516) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715631349909) (lf 1035922481355735084) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857203) (lf 1116976278525362200) (lf 3959857203) (lf 3959857203)) (node (lf 12396716473473078771728) (lf 8265123235300205346880) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941693) (lf 8781532965983954173972) (lf 1941693) (lf 1941693))) (node (node (lf 10625756950164884619280) (lf 1035927979182309430) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9150449853405433594008) (lf 1008900880974135340) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101321423) (lf 8412724223781565628506) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 7453250302382673575962) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p37509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc413a52978dbe0c428b1c11b0b6920a619080e708c60d4a40ac82910291f8621691488f9718548b140b7902e205447789010fc21f2c05b8152a4cf499c22244ef80de13ba05bc5f7016d4a5637c878e90a72294429488990ae2222949c58b0a7549ae3de87ed91fe1fb28f5c31f01ba47ac17a926aa49f022406e82f90082026a407c015249e203a948c10302ca0542947c68d0e59454604a91508503019414047cf8f9e02da946c0ff2517157c06a526f802a49bc3e0528986be0352943c36101a91f6e46887da8fbb1f7447f87d5024d4a1643687b0a507238c432886308d54a061f583d2a4ff199447388bea4fb024404b853ea4f70c948f548839202220a93cc36f01a9483605b920d02a5149604b8524a4ef074404592768fcb0eec3f2527782160eec91b409f806e027a93ac7b5102d49c62a38061091a49c2939c06124e313dc26e47958f2a026a3e9c7d3016d49be477879a8f9302dc3e488ff0f6201e2936c7c9016d47be8f78280a4cf499c05b48e79206239c39f526b81361f163e2880ea4d30184934407b80c201ea934c03b00e9486e0b480e1063e1f928fcc06124051f9603087e5114a203c13f800f000a47e23f2c0610f721f9490d52678f9e21464688850a4cb483c3f851fb802a02dc8fd87969037229440d526381a6166a433c8ef10cd21de42b88768f2b1e5405b52618f9602da8fec403016e47f40c9488b816e15ec44587c8a4bf0cdc395525da4a211aa92dd23b03f949663da87c085a3100c1685257811a0b42423c903108d495640d87c5914a1f12929c2190c3d494647a885ca49f22943d0489f9206227a47ac8f711e91f463e880b6a49b05941cf517786fe0e7a409c81322ee0d4a8dcc465108b46e4422524ba3a60e72924c2150901491e2c7872ea48b0dfc1ce47af86fe101c3d78844a487158406a524180d607a41e58158a47f0b4c05b91fb102948f647f8812901723bc405523b8ff21ed647787b4a44f0194913523982d207f291bc063016e48340ab4827904e0d5a91ac905108948ce24a8542a463022417c809ea45f0e74916d1d30ed948ae2c4821ca4532054414835482fb01340be5227807201d23dfc9010f7d479e8f38354a3eb1cfc8fa88b0a44b12942d9521f811a0194114921f05a620244808814a4470854242480780ca487a3d1c0b7013a1e563e488ff0f79001e403880f0f2a1e8c3d88875000d1f363e680b6800f001c03c487191de21c2910c80f114a21d290fc2290501487624685bf09c1486e03a800302a1486604d8353242f1efc414c9011051485604b92138ab60352908d20d016d482e90580b6a41f23bc3f0520d8fc223bc3e6520b8f9e45bc0a8482f8f4620ba003c00709b948262598656a40f23fc3ee479980c61e62902c063007603840b4920380ea479605b91e50f611fce46887f2a3ef47dc4035201839e05428ffc8ff100d1fbe48087ee90db23fc43651fd8fde47ee48087ca8f3b1fdc0ff4799821602dc3e487cb0f9a1e543cc879d0fee1fbc3f081ff032a17cc0a947e38fc6234440651f982a201d43ee91f791fe1ec28fac90511c947b604a91eca2d3025c8b451f38f46203a8f8c2150c39231e48188c6a3df203c05b87a30fa147b619d82ea834b024c0d251eb845209fa0d2c117034947a634f8656a3cf02dc41391e591fe1f2246ec3ed0eed1ea63d488dca3c7130c32b51e18ade14ea8efc093034947762b4861690871bfc3c547ad8f5a210a8d5d1ab108908e611b82390e994636217918ca3b71a3c3ba51d9814e150a8cfd19f1089475e1bf91d58ede0e7c8e9c8f31067240c41951d18b4e470a3d3c8f50f4e2174232489391261ebe3d791cf91e21dba8e6c34508c9472e2198780a3931d5c26a85c2a38f0e141d651c58b4e16d28e1c4b70b654706090839ea37f04842da51bd8d4e1dea8ddc231006946e63d78858a35f10a409991aea36f07e423351b5827e16d28d9c467078246c642c883d920a20f28d7c38707ee0eb28d6c1350b69469e21291a6906b20d423387a710b946ae4828830a34f0fcc8d351a986fa0e7a8d3c387234b04e41d651a382960f028d0c5ed181923a6474873e8fd71d743c547ab8f561faa44ec9051139467e48288f0a33b1a243ba519b8d421dd28ccc2150c3d465e4828892a32b106c20e839305d1464e8c9874c86ef23dc41a436386ee0d8c06a5193805e00c43215191814e084c0df518f847a0cf4174518d8422029c0df518b8eb6052c2e2518986760b9a8c3c35103ee11aa8c2c33905d1460e36885230a75460647a88f7115145fe78e82f9218d45f620d841f012a08bc19d82e8860b08bc18282e6a2f7112420d5179812e158c24d8524a2ef23fc4135175884e107a8b9c42d0f01139e03784e682fb01a407a817d010945c6439916f91a21f8a8b6c0c7019a00d2118c23104661d328b5c06f0ac6139a8b4c5650a49459e03787750ebe13ba8b2c56d01a9458e2af916183c2181a8afc75d0ef1457630a855f0b35222e47f888aa2b71d743b186a8a2b31b7c8abc4350f0145562178780a2a71aec8a8c33d05d5453e11a82e6a29b1db4324914b91e622ce48188b2a2931b7c3c051478ea61dba8a2c3ef0ef1450e3aa876ea28316a42d58034a27f1dbc39b839ca27b0d3438e513b870210e42025139846a0ce414b5137869a0bea89ac4d509f5) (ReplayFast.packedGroup 6 0x12dc2dd53558e76191a9a9c387083d4d462d385b8a69f02240469316a69b02c40d081c0a697130c2dc5349898616ea9a3c4b90b754d162158780a68706849a0c5230bd54cfe261865aa67b21241bb9176a6770b748ba5339842a11fa99bc5230bc94cd60d085e6a30346043b753338972150a998c5a70b654cbe2528646a65b04f42dc532b8c6e18d401a53298b4e1792993c08f011a1aca93cc35d24f14c9698e861ca6471c0c38080d5263a166430e53218e06035298fd25108cd4c76109820701a94c6e2c78616a63304fc1d85317869a0bf298ac59f0bb54c4e36f9311884e1e0297ec4290f012bee41282fe95eb035456ec5910426187252bc4c30b6528b621b8466938f0b74362498195ea022c044808d0f0210bc21984350852295c4e38981145a0dfc205884b1046231417f82fd04960d141a68add15f61a6497e872ca61f0b7420c530d86fe102a985c22f05d14c26047808d25fd2bd63bf808f0112023436b86df0da21b6c57d898115ea2b7431286b5119a209417f82fd0482092c1a689c714ae04fc1f883b2a60f23d4464530586ca11f2981c78508354c062af859901a94bf6047808d0dc21be497e52ff8c4a1ad297ec6b315e94a2e047855311594a1604880ef01a946368c6842f01aa02440df5233a46614928b8c4dd250a01e246fc1e101fa4a2a0abc0630b7e237c8b88156a5f7481c3de52f98c721b0a021c0dd00861e5276ed0c91cd313d48634e439c8639a406c8edc9c87038406d8e42a5ef0cdc39185610e1d4bd636f8540a5e7118c0e5925aa5e307541dd8150a3df038c192822923dd4ae636792b8a4370bcc111921aa5df1ec403c52ed816206fa913c641244d4bae2d385eaa5d3190c3a652e78b160de2972c33506f14b8e3b28788a3fb1dfc29f449f893e12743a64327811a0c9c8fe52e188660eaa237c46f0f014b7e3808788a5bb088493491f704fd4b6e1c283aaa53f4a7c17d52d98ad213ba96bc06b03d2035296ac615043911de23b8780a5a71cfc3d683c0a5a31b4436451b1a3621192967c6330cad4b3636692cb8df21b1a964c7bd01390f6601b83d88e4f1c9c3c052c783da117a962c33503da4a32961c6d70f0145960f69164a58318e436452bf8df6035295ec11102c145961a19164a57715a427652b98c661b2295bd23b03fd4ad62b484e6a5671fb40ca490585ee24121ecc3d900e94ac61bf8404a55f0ed422f52ad8aba139a955c39d1066216c23247258ce213ba186c7250f010c2e186830b0f014aa60f78184a4f7042c93d52a78b7e055a3cec8ad0f39240e0ff89030ff149960a99265032948a6914845ea54b049c3ed879ea5231b24319864104e948f611491ff247a09fc16a83b50802117a8f7c2f5006e47ba93dc5ed032949de1188274a4eb1ed403c52738f4a20c2936c75d0ee948a61a18788a443121c26e521f8aba13ba189c0d308bd0c3e189877f061d48762c58732a4370c7491482d2a4331b443c052018db645523f1d27b0fc64802448c89b112148163d6873ea3df0b4c93a8074a3d71b4c18a49058082088c04d925505a5240e3ec81268933126424b874c920320f441848ff863e23be06e804105f223ba1ecc7b30f7e02721e8c3d10e8a0f6247bd22109b902de0eb80b68f33074c3cc4813863a204a477c089243123b604491ea8f2b02243ca48eb80ca47ba3d7c7550f5d001e033800691d3072490242d1811a0b42472c32b24ed237e2a8921c91ab072494848d38392486a468c54924e5027e044809e919f0c9490f407980c201e203ac06100e901de03080768327022c0c9427f80ca09fa169c08d05a50656045819489bb019c26e409b8112026a28cc08f0a31136e03384da89c3019c27044df80ce137a141c06505050a16032828482af018c0ab415380c6054a0aac06302a9054603181508a2f023c28b409d81120272050c08901410b5604682d4919723dc47448c191ee230244bc8f7112d21ee47b887a908323dc42048b591ee22d240fc903103d1e6e477879a900323bc40047d991de1f62456c8ff24d91e4e47f8792910323fc467486591fe2202431c86510c5213e432884e9077219441d482590ca2092455c8ad1155228645688a0913722b444d487f915a21fa462c8df1195230e46f88c290fb237c43e48b791be22da3d2c9050f4922f648288c490af241445e45ef90ae17ba2d2c8570b49229e42b88d4914b215c453488f90ae223a435c85710d5228e45288d29007229440147fb91a21fea3cbc9010f2d1ffe48087fe8e7f23b439f489191d61cfa3d2c8e50e7d17be45185ee8b4b22442d240158f4a00523d0c7a100291e7e3cf80148f371e6c00a47978f2e00523c9c7930029496e070806124b549ee032927aa403042c0319200a3b71d7c8ed518f812a463a8c2c0952309462604a9188860b0254182515d81fa457214bc06d052d0bbe04a82ee85cf025417342e9812a0ba2175c09505d5453e04a914e85db02541765153812a454a274c06f09d10566035815882bf01ac0af416180d60582042c06901090576035815c82b701ac0ad44eb80de13aa276c06f09d946763af919ca2d7126c8b5513980da44e2409c81305a54a8e36d8780a4b7496c03a52278c7e00d23ebc0e3244e1ecc48087d7024d4a8617f929f906e208e46f8822a53b038c913529b8a6e1e0294cc7810db6)) (q (ReplayFast.packedGroup 6 0x177c8ef41938a321bc44518886801f100c17a82d10326000c007925485a31fd43f9881b0f860b44002809aa85707641978444a4ab0c7492a542580c6075c3e853ff89461d32932c1cf02160594932434f8cc6023c356822911d60a044678811069e229c37853e383f24c7c3b84df9886a2bd60df81c30226477a550c7510ea61d543a78cf31bea2a846ee85fd0f1a1e2421b84550dc21c1469f8df90b4e1cdc39a85e70bca063c28a840727c21aba550c7510ea637d43aa8cf30e6e1d3c39a93e308b6117422a8d3f284a2bd42ff8aa1153e03542e580a723224ffc8ef4af595422a7c3a787890e162bd2a12caa1153e1dfca1587890dc21c2c382942501a950ae5508a9f0bfe035498e94298b22187a9f1c7530e6a1d3c39b87550ea237d45508a9f19e61e343c586010bfe1b84386870501aa4f8c69f8429071a172c5508a9f083203542c8942905d202a436f9426a8530354017829307b60f4c98e80a7038605dc0ad53e39bf250943bf86df180e4f8c0c79190a84b16446fc85cb284a4f8c60380a9284f48cc29f54258b22172c0c780a724661302a11c8bd106150860c78406a6eb108c9ba541f8436164430e541d81521b7c29f541b8b1e187aa0cc8f31166191aa0bc4230f01505637f94138ec61e22a08c7510ed5487e287921f0a25503e3b083ed0ef15036312864687c30f849be540b8eca112c3c65409a81222dc32487350e761db48e983a0a81320dc47c83a10e6e1db2924c77f2491501e1fd8776a80b148c2a053f78c624fdaa01c377116a4d569aa839ea6c318949b086aea8030e2c09883b0a7ff4c74960c12f038547f631288b1117a1aba848c6e30c561aba18ac4350dbe02c418a44c18b22029c8fe9190895f12bc2608034a10f025c04a92c0a103420484386ad21214ff645a88daa7f718943249359a6b222ea9fcc8330741287625e850e93db27b450e8ef7144128762f693e714394fa68cb85c493db3bdc4f693e915b24f9c2f68ac0a7ef1a1432b48438ec6210a9fac4370f154fb604b80930bd14fa63ae899f0ef127c638f859a93db27b44f853e584321212965c5f10dc21e3a850c6cd259527c677b90a113e14f7636a8780a1431d5477b842f0122024c0e08121027e475c4de49eda14227b29eac24b248942869f38091012610bc0e08121027e17b44da907f9fe2450a831c3730e65413e048809327a93fc6479883322ed267e4cf93dd27ce25bc77b85ed12e93ede36b93ec9e13192477dc8b7106d3b3e2168091012a0db49f249df8122024c0e0499f87f63fc4767899f13bd3bde21780910126413a4cfc3f1133e0df40488093085e450c479883327d20e7a767c3fb1fe24f2c21793cd042a3b3c4f889eda7ce17b44f64ecf87e210bc9e6847b08e63b3c04880951e123bec8318fb705f23afc1dd8ef69f6f3edc1dd907ea0c70a948314efb8122025485082f91df5418e78282f921493fbe2a98fad8dea228c3e84f0987e210bc9e6847b08e63b3c04a8f091f5a0a9482f4827a516209a784c2f1003200ac21792989d9f0bc404b80910032025401582cd1d9e100c78493f520c53b3e16682f1012e006404a802b1d9e3fbc9fac275257228144e6924527e7474c8a153f186ee4912784c2f705e63c229f7c8f310664912767c09101260bdc1798ecea0c73bac17a9062a7db025c048858f0a7d4fae3128648a0af025c04985fd0bd1413e10a81be9f5b415c7d683bb209d4fa609081c0a3471d6c8d153e7812e024c9754ff1885e025c04993cd042a2b642f693e69fdf024404a80931d963fbc17a8ff0a7cf4bac560466d8cda1d329eec6df085a024404a93dca7cb1b6418a53e3859a102c35893e1918a212a9efc8b70c8d4b2e04b809525954f761b28314a7b71d543d653d9908e20fa3d6c3c10ede1eb447e53d7898609d29eac42f041a06fa9e9c90107814f460488093041e06fa9e7c5890c3d4f360488093037d4f2e01480c302c14f2637c872ea78f1cd439c85c2847708ec11e874ca78b1d3411e841ea78701941108792a783023c2a888aca77f0cac0ec87cca77b088412853bb81f64ee60ef80d4a76f14b43c053b581f64ece0f080d4a76315ac27653af86620c0c9c8c22f05cd135e0ef9390850b042c0e7806324c21f3491b87971016135c14253ad88ce216c42e8833275723d489f404f809e02129d4d133213a198c89153a78c9e4e968a5876ca747189432653a1a7160354049841ea73f4c1c358539d8e2e4e6e3d488f8a7334c7c8a153978c4618ac6864f959ebe1ab47ca525585ea495292bc4f91fa1495604d925524ad241619286ad12094e563568518a727073c085819286ab01041aa5391866a117a92cd25901354e3e36d8656a71b00dc04e538b812a0cec06a53898da21b129c3c74b0b694e163cb87b2a41b018c906538380ba00d29c0c2bb0ee94dfe31d92178ece1d3240ac31d06a6205492b435585f2026c90b835486af1c4c1ab536583c6045c0b052118ac64d920aac1c9242205529bec38508660eb29bdc1e5082e0cec22f5379886e0b2420c537786ee21729bac447071a10629b9c0b103854dc624292c50c3d4dbe3118648a6db215c458536b87ea0eb23bec3fb0ef94da62d987470cad4d9e3668780a6cb126c27453638e8616ca9b0c64726bf22d4464535d8daa1cca9adc69d0cb94d6641d839ca6af) (q (ReplayFast.packedGroup 6 0x3e4a33ec833074519e633e87410cf11bc67a5857109e2511c06680bb00de1bc47c1859b13e23e244c2806f1f061ca47b180e31c861a3457e8ead115221ec27d84a50b7217b42d38abe9d5b2464036806f1e9e0cb40358f2f0c2623a42f685530dda2afc7c085231609390e01d806d00de3d3c196806b1e5e3e0c02f877111f622ac3098169039249a43d887b325161efc7c0809d0a563aca4c2c06f1e851bc62b884f109ea3e3c0c9c0cd0176166c4f894590de2064c214830c832701b47a68f7f0cc60cb42ab8711019600944c28f7b091a064c35586ad05de3d6a4c2c06d1e9a1ca47b080e31efe0cb406580250a560c34758843505ce3d6c17a88070f8a027a378c7290e22149c29a830d085226147c584290196009421a82e70de2516c0b18f671d6e3e548f78f5e930b01b47a48ead086a01b47aa8f510196009417386c71e8e0bd435689848de301ac02f86f11e6a3da47a08f8d1d72038c18f81690392023c2a7803724051bc6035806900be155c7578e431e7a3cc47b28eb502d2072404480370de13abe331832d0aae032c035805f004a023c24681930d561ab41748f2b1d5e3d5c79c803701b205a40e486f180ea1ed43784f4b8ae213c406680cb017601bc03680251fde3dc47b68f4b0b3613d43888f6b1eea149c4f88f6f061a3ddc2a7848d065a198c0c986ab0d5a3d64177842705d13fbe7f7857109e243cca2c94ab836a1e027f7c06b1fde52a67e38169205d3fbe2b884f1019a02ec037806d00d601a402f818b120e439c7e3908b21e640bc27a81c90b36038487090fb0e221c7c29390fd21de0cb43318feea917438c27a90eaa1bf13d486f457180de15c4a4590e69e870ac47a154a78bc214bc0dd548ba9160334064947f294b4714303548b9c9a13e42ba9447294a05fca4554a58ae201bc308903ca917516c951948aa94305a4799548b8f021b5ca458b0b15ce1894a47d4190ee1395629186c282ab0eec19581549c9b15c4472c06900de3a722bbc6df0162150a2b8c4f700d23a3c2ba88e52942511c585877111fa218c27984f70ae215dc72a8e4ca3cf169c3034e55922e01b4035806900be396473d8e9909862b9c1fc83f3056e0ac41f5948f139e3a0c73b8a0704960c7c1dd91e70392119a726d4a1288e15d44728b0b0ee223ec3d5891709e613dc2b8857709e2032405d806d00d251d47268e7b1d32130c35482b70562197c7418e77063e088447581d503923a5c7358e5188e60872726c06d00d601a47278e5502e6130c0f986a9056e0ac432f8e511c9a50c61109430a94701a475454a180d213dc754549f8dae1caaa22c763288910ee21d840491cb1b5c27b85710aee15d4a2380cd01960324036806b00d20094a3f8e591cf63a3c30391c50f0251bca4e9443035e398404581cf1f5a1be437f878705de3a5c74088e5080613545154fad80da01a473d805f1d5651c41968faca8df01b40348e7b00d639643b287830ec61e14a38946f1d2d52761d2842f026a0ffaa4dc98f13aa092c576549990660e72a4bc6230c8d3fc67f88770a92b092c3275493819202ec0b1821d1e75524686e8e8aa907520c4f7548f949615d4530548d87da1dda8b8c013000a45c2a45c6d70da22c023bbc75d0eed522636a8656a90f10b41b68484a90b14c43c04f3b80d601a479d54838aea281aa40c147028647ea86ec4f709f24372a37c3bb13f951363b083e90eed511ea3d946f288e51fc8af83fb07da5132a3fc06f00d23a9c27b9120a89b032405d821d00d601a43ae87750d221a8ca3a946d28fa3964735944d02960eec74b878728e22a52a3ec06f00d613dc7ea8169207951d649b85751281511ea37856f28ea51ec06480bb00d624bc8af83fb07da0874a2389e51f52052c536547b87fa457aa3cd2690f6209f44565477826a0622a3ac06f00d21a9c28852ab86fa4aaaa37d15f07fa51baa39d35926dd51c603780691d56198c74e512f80de01ac7ee911d0776198c8838787225d51be3ae877528ce457c06680c9017601bc036806b00d2087435382b705621a44351859b1d463f7484c911d20ee410c8668169288e0c7c483893d09a623a2a36c06d00d601a473d8fb502d24072a35c0cd01764674347859aa8d312dc287546787f6457aa32c6d10e1d518e0348ea6a8c31a9c4f8545f819a02ec2cd912a9e773cb479d8e4700d601a4729c1651ca53cee0358f2d00d23992796cf3b02d205ac7964f3b9e76059c7d0545da8b21e02a2dc0c9017610bc10e5459819a02ec36b859aa8af032405d821d085e0334186859aa8ab1b5c8e5545380de43a2a28c5ed1269513e00b80250db61b7c13a5373886a4dcaa26c9ef03f22782a25c833073d51261a282c0a88f29cc49781f914795116037806d0dfe19f2a21c06d00d611541c683daa8830eec493543f80de01ac0348fc11d1605a4814543d927a24bc26a8932a87701b4035838507ad50e603580691f8a3a340b4902ca86f01bc03694358c6219ea448c757112247224f8c0cd017627c2a19c06d00d6112c1e85431863e23aa003c007050146ce0e781d1236550be3a3874b047d50b6213841aa4eb0884451c32d050122362bd92751119012e02580ed0109221600f8027005a00cc2dbd1410b6d219e2a385170956219c44248878ad613a23fac10503291f0e3b2878a8de30c8c06e87cc85a3) (ReplayFast.packedGroup 6 0x1e0415880e302fe41dc01d86df0a723c8c17c891b1eb1095643885c1004e095479c806f224601ac02f90e71faa447427c80e522160ac430f907302fe06d401d8781056e43249db86df0a720c7c88d8f1f0a8e1e5212ac06f04aa448a403c325100d0956013806b00de3f542e08f610c2a40f40b480e102aa0954885803d00ea01ac0378fd50c2a40f40e4816901c24ada12ac06b00de3f542e080271ec2185481e806d212a439c2b784a5056213ec8398879116620cc15b825521913cd601b8f349ed32c2c1a68a669ecb1c1497c4f6180de44827afc06f22463d6e15b90c89e9743e489882b7219d009e2e0887100de01a40138f4b1d391e5617c891b0f293d2e75c806900da01ac02f8e591cf63a8c75484f31d320ac473b82210c3e05fc0da8781056e3a0c29c86df01d60c7c722804105f23d2c48dc91b0292259275cc0691d1d009e03480271d1d3a1636c8780804f170443894630c2a01bc036806b00d2017c74280271d3a396473d8e6b1cee3a640e480491d520adc74180e71d721e047ac81b91c893d6618f822105f23d2e3ca809b09a61f0440582809d7301b40348e7b063e01bc74e80cb00be009429486df0da214dc75082e91c8a153c7a88794804f0ac41d3944f019a009c00b80250f0210d40dc82750a82195c31985fd0a493a1643885330f020e947428017004a3ae2742c5c10a663d2c8aa87810b1e032c05d8f591d0a10d41bc4e8580d23a127accf4b00da01a4a244f4b8a661e042148f4a9eaf1d547aad22d23513d2e29987810a6a21c41d280cb056e009415884a50ade01a47a5843505ce3d5c7a88f549eaf25544a49177106e21f42804f5580d239127a8c2f505f239c27a7ca9f14820d344b24f4d8e0a1e2a7a5c0691d053d2630d81b51e7b14cc3c04f3585ea1e52757c1a1071a106a378c7652885170679e8155288e2b5c037806d0b8213dc79a8f4715963ab454787530ed623cc47c88b30f521bc43b1867f0dc21bfc38a8ad28b8301a47548f3d02aa511c56b887100d601a47538e591d5e16c47a38acb151e16f42e0946f0ed601bc03688f311661bc433f874d0e0a0dec56688e70c4a130c5624f4789aa2a3a7a1c6630e293cd627a84f709e2033405d806d222e44448498eb11e6a166a79ecf3d019a0324037912123ce16ca79ec155122a21c4037806b00d23cf479c91231d3a439c8908fd50562039483982b721920c7c7a0903d28fa072447487e50a9a44143c391249e83032405d806f02fe08740d9846111fe3c7a79ec15510e2511c56b8f3d019a02ec278859b094a01bc87384fb224621e443e830d106623e41d2876b13721cdc1cf4f3d80de447279cc06f00da4252438c06f1f0a3e4c43984f509e221c40c98f309e6b198c3468aca9e6313dc7c7487189e221cc27b8f911f1e01bc036806b00d218547a98f331e7e06140b4943d0b6a1d0c3a3874b0cfe1e1c7bc83db2881123e21483bd8a6a070a008c663065a1f3443884e1002212442479237077a0ee4795c76b0f4a23c2439c0691c911bc625286210ca2191c562415580d218240aa86f11c910026439887122de1f3400481528de318243784eb9886a4f5a378ceb90de205540348e7705623aa275cc06902aa3a3a378c1550de2528a759c2f90f291bc606680bb09e20554378859b0ae2511c1868eaf094a130c09f843529361dc4280887f11f53abe06680c900d216cc2d386071d4d1bc62b880691d4505560aa86f11e9615c42788eaf09ea3acc3b888f311f623f445988331156218c30985ed0562511c036806b1e563ae44f887291e5e3cc48298fb3061a234c1da949c9e6303840f7806d00d6017c01d8f312126427c7da946d0a4e0c8c0e48075212e4a2c3d84f3184aa3f447f285270aae198c7ed9275091a145c441880884ab088418f803b01c205a4469807507721ec43d9839f23fe1ffc12a949705013cbe036806b210a431c8698fbf20ca149c2ab832d2196023c4744eb981c201b40358fdd213244ac83b8169039200ec110807524b61ec48ff8eb908ca0cac3f24f2b81c2033405d806d00d6517c2cd8fdd213241dc0b4803b044201d43d891ff1d720adc8664eb980da42640358fdd063e234c89782809d6705543788f4b0ae213c406680bb00da3acca2f859b21320ac483b803b04420adc86680e3063e3ad403a92dd0f6244bc8ff82809d6b01b484c831f00d63f7406480bb02c605a4821821d036611844778f229d673abc0aa94470d1a2bf426a8aa29d6344444f891189d5f3d2c37881551d5e15c42789447019a02ec037806d223a42542cd89f10e524494864832d1d622bf4158869920e63acc81e817f28b60c32759c03b00de01b484a891901c60cb40358fd5019603240b481c911a623a44a287e500ea0ed437683f907e644143d88b05247a526c22f82dd21613ac6037806d212a447439490c901c601ac7ea80cb01921dc447c88fb10fa22ac27d8613007a05a40e488d30fca0ed4186925b220a1184214845e9d5f15c427880cd017601bc88e868d0b3505562b881551d5b13c406680bb225a51142cd415582aa390e037912282ab13d488b86f11e9615c4278912d28b20554825817f130b516c3c041558de215c489685351e4e036429391290a9e023c036909d226201ac7f1805f02d2261426a866302aa44cc3c39108930b04d449e46f18de2)))) (q (q (ReplayFast.packedGroup 6 0x88418f88ef246211843e0880110164ef413f8399076a0ffa798c34d08d53cbe88684f9223d390e15b8e428ae318242b84f1d8392496a75cd29d063e4792449c7531126170a208c0cb0192104422f4eb589e25172489c103024d229609085ba8ae3183c2b84873811a08a43cb487181b602723f2c6d70cb11f660db87808f3300fc09345fb8fb21fc22a8c4a526a1152e3b1943688db1d0c2da434f8986195c0c9c7470b71055634c8ac4813f23e43b84073914a17ea021c22104fd009e166913a802f0324011842923bd00462f485d71515003e01385f100da01ac0348155001e246c1a7801111ca15544768e831d46396473d80eb063e16fc48982b1284a39dc8f9822104fe0eec74b8617019202ec438817f1ca1004648d801100de448c79c85f100d644748648fd501ca152c18f81d7056241cc01d80171e8240f4307891511d1005e037805f0c3206cc7598f1e8023246c2f8806d00d6095427b90991fba433415883a920ee185c75a400f82aa009c2f8806b0022005c007804309ea01cc7998f491fa101ce01381550022005c007804309ea17c403991171e923e4a039c027008616fc0aa8011002e003c27a809f00e63d9c7be83a90a6605a41588f3f1e8a1e0421a81b712ca0be475b407383ae13d42f8805f1ebe3cf473480e3075201cc158906f25363d6478e409f8be201b47a98f492125010e037806d212a01bc0358fd5004e05540088017001e17c403780431ec63d2476e4043804e075c0aa8011002e003c2f880cb00de017c012831f1f0a3d7c3c0853322164a6c29492f51e3e446c368855105d2010c17a90b0801f13c406680cb019202ec037806d00d6166c04f89f1001e3e148648fd5212a4494071831f061a075c2ac81b5207a05a446987e5076a4414236845f081e10448589013011a1e62007c4f1013e27c406680bb0b36032c035802509ea0c340c981b510e6038c7978eb900e610d40dc842905ce3cc40078fa89e6316fc0b489651dc20bd48124f2f8aaa01b40358fb5213e40742df82b10646244c47490529d73038c27a806b00be0ea47d48fd1039a0ac429a8fb31d8600ec7ac43a98aaa017c0eb85bf12260ea2439c4f5204e0ac479743a981c60c7c456920d0f62000c03a409f80da01ac02f8e4310f2434484e8fe30a4e14d4071831f03ae44a479393c1006e4b2200bc02709e2033405d90fb002e166c4f8806f00da01ac8738fc7211643f42df86630d1a2a5200bc01100de43ec0aa80270be201b4035806900be3dcc8738fc72116430c2aa84f51d72075c2df831f01c64384489861b115a0af43de8655036e0ea478b82f1013d00460348e8f10e60554013801709e201bc03580691d063a7472c855503ae16fc754891300d201b473d806b1cb201bc74e80cd0176166c02f830d13e206d475594711cd62a54073946b00222a8a00bc87302aa009c2f880cb00de01ac0348017004a3d7c7418e9d1cb216fca51830d0f021b7c36885371e9e25941748e4525323d420aac1551f260adc7b9434f80de21cc7988f8482ab009c0aa8f6b069e246a7b5c5f109e2033405d8f6d1ed643ea7b6c5f109e2033405d806f00da01ac0da861b056e166c39186791c8642747f191330b7e198c54a4f6b8e52166c7afc1b50c35055603481551d1e01bc8738eb9923613d479e90e0923701bc75c90e7121313dc87948ed84aa528a0aac155004d21e627a911682ab17c4278878102aa186ca2c834e90e301ac0348e6b1d46396430787278b7e2a3a1a7c345056e528c7af825589ee44b20aac7810196032405d817f08f6087430b87270dbe0de2013c15510e2009c12a84f7069e21e489682b721e521e627a80cb017617042998781036a21e487d8729086a10bc1bc487980d60aa415b907b20963f8c01d879581c205a40e489088b83438415b9116869f009c12a88710b821e541a781b50c3d0d3e43885c1004e09543ca84f501960324036806b036a186c1a7903921c23f448498e6901c205a40e488d3063e1f941da910308da117c3c38411081e446480890af0aae198c045822911d50d3e43885c1004e09543ca81b50c36032c064806d00d621e487d904b213a3f8c86880e102d20724469831f0fca0ed4884846d08be1e1c2078527226642ec8948557069d21e643885c1004e09543ca81b500d621e47d48fc71f7e03841588fb3007610d4214800f80d606e4761806d1f6a0c7c06580c900be00940d782e71f3e3eec0e388ed001e0ed47e7842f08bd21e64388027036a055443c90c3204e0ac407081690392246c832487990e2009c0da815500da038c43c908b203a51b415881c920a6246e01d8909a56e01d243cc02704aa149c484853505e2246c43c808f1e41242601382550b82163c43881b91212130c1d48f6b1e2e0be483543a9802e00941d482749ed7009c12a84f510e20e942178f4f09aa3dac1a689a114aa293c348824b28123da27b5c9cf15ce3d8612583a31e6b3bec32749099212246e18f852710f23c5c7708f210562153c4748ef090f30c7c071806b00be00dc04d87c10f6a202c03a94a902d20ac480c82211eb2051c13f47958f2a13d4065806d00d6017c01287810a6644547e890931cd2185429480e3063e40e488781c90dbe1b4429b854f05d23c7479a90ae8f2b13d427b806d00d6017c8969099222243cc7ee90cd0c3e) (ReplayFast.packedGroup 6 0x5e2f8861b081e01ac27b8fdd09ea3f4429985f100da3ed47f182b71f7e14d476180d90a4e3f6c01c878105623ecc17c8017086a06ac79e89651f3e17a434884d50bae2ac200bc06b00da103c7da8fe309ea3f4427b8fdd056e3efc18f85351d86036409085271fb6153c047805f02c64a743d888ad03a6471400b8f9e881f01ac0348e5887b31f044008252879b179c29243a98f4e1dc2186d1f305010c162e5860682ab103c18241518392039c9064073935a13544e24011801e040c03a87d700da004427b816700e623b484c82b7219a038c94e831f0f62481c8ff82b120ee4b7411082811e8244bc8954073801e00440b3812100d601a403981851266003c00881670fae01a4090806b00e6061448384f500da017c26881512126170481c8e6901c2072475c4151801e01cc29a85330f02048414291c5002d01ce03981510c2a003c00881670fae13d40369093222a17041d48e6880e7003c0a886150c121f5c00881670206149c29a815503ae15542df8f4100e61f9a0aac7d7001e00e403a806d2262426c79291271e960224246929d0f624f0c158907882a3003c00881670fae01d40a881550b7e0f3449941558fae05440aa8011001e059c27b810300ea0484036806b00d2511c4a2818503de184c4578863061a3ad4476909907f2299c15b90cd253a1ec490392f108cd0c360f7847914ce119c2148a3708720fac506415595ae1c9ca23415189e2033405d879f28b2166c0a883d9061a472c21a84290ee226e44b88a1f11e60dfc419839d049605521ecc7d702a2004427b8ead1e8e2b2a0a8c79f0fae0044007816702a221e429a8f2701b20f620a8c0cd017613c43cf859b0e22003c00881670fae13dc27a806d0e52054473490931d624a7418f85570cc61ec444086f482a31f5c008877111f622ac066879f001e059c27b8121019201b402f8535238a181c2b884cd0b7e134484d8f2502a2184a3cfc7d7002213dc0078121019a03242b885bf294a44aa2b8c00f0022059c3eb84f70072040c090806b00d22a3c4998771030a23ec0f788ab0fba184a1e6c3fd15450a1609081ba8023003c08187d700d200441428e6b03920f342a484d10a9e3a8c0a98ea10fbe149c3df8e99008e21c42958e44879b0044034800f024201ac1428185120e39ac03a84f10ae20f34754457180d2003c090806b030a39ac75185710c3e24da1e6c1c900da01a473d80cd0176017c15b8e83063e039c3e787fb079a166c4f887111f590f3630481fe850b004403a87d7001e01a414288ed1d4613cc2a48e9910e61fc4486879f03aa0f3474b479f820601a402f920b0112023c722852f1d410f3603a891b079a1e7c03482851d46032401181d7039e51fc73094430bfa477a48dc7f10f3e004410789268fe3003c0088069050a1f5c0368e7b07763a5c3cf84f10c2e51bc3c3812100de083ca1e867f0e8e16d23cfc0750fae0a144768873001e040c00880691d4615243cf80cd0196032402f87f112363a5c4868985076a117c2008e430f9e48343f985bf28c64e4c8b081a11cc1390e03482851d4626140eb814f1c9a2a3a4c2c0750fae0a1447680691d46003c08180110a921e7c48680c901761fc410e887300be482c0eb8e4d07d627ba439c06d00d239ec18f8872921b01a4486491b80d21fc40368e7b00be0cac1dd81d5241624360758873856e3a0a3f8c089011639140d48e608f3f01b40348e7b00be11ec2398e831d2e0c7c07583bb03aa482c48383e712190a1603487d7001e004414284f110e63914044803f28b201b473d81030196017c012891b1d4e1f2c2e58781035610d42148e6105ce073c3fa8e810fe21fcc114920f0f3e13340a9491b801e00fc08187d70fbb1f747a04873836e4a6a142c0690c2a3a9c2df820f1265004600781210b7601a400781651cd6058c0368e7b00ea1f5c09080c9017600447518285043a516c2398e9707761e04036806b0dae16d4a4188038e861d2c1ed4285801e01a40b28e6b042a1f5c034800f00ea058c0b28e6b00223a8c2a488ed00da39ec02f82850f020adc36b8e83063e03ac8ac85391e9e39140a48089007e1e8a142c54900da01a473d81030196032402f8025036e06ac21a84291c8a39841738089007e037c0e78e81064a08a41938285255e3a5a008c0690a4e14cc75088030c2a1e0475385bf0356004473048038a66261203ac00f00d201d43de81671d1d1ef60358fc684f312349374151807e022408181c910e2036c3e087bd241e1e6c456827902a101d60348e8f00ea03643eb84f512363c5c29a90e08137200c1294075801e00e403a87d709ee003c01c80cb00de01b4035805f004a1ec43d988650f7e390ca45908f1f9643d408185270a6a43c478c854f091a146404d88730d560bc417490ac9c87246c7218f3900d63f1c03487d7001e0484278806b0312515c30a90f90b7e24ca79cc7b1240e1ecc00780390fae0484036806b00d2017c0c189071e8a40bc7e3908b0a4e23540e4810321de153c2468f389e8b01a4007812100d6060c48387b1240e1ecc3eb84f7007201b402f902d1f8a422446a81c90206054c26684d11e733ce43cb4f4183ae16fc0a94f3984f222b2721c7d709ea4382472d2510ee11f5e03790e700de390c864800f11ca00e47a0816702061f5c79c4f4180de01ac7ea4f3d85f2)) (q (ReplayFast.packedGroup 6 0x2082a71c34d0852208442e913706020b2404c8419038610dc0f78468a9c30e3422a841aa9bf0b24a6ec38d08aa1062a6dd1e719f553661a694d78aea1f7aa6ac6e10e2d5256a4a93fd2279534e03a8c28a9a31d8c37a54cf869a092c95554cda21a0e8aa65c5c1250152668a688f30e765262a63c24b28120484a6394c9894a16eaa63c24b274e5254a62c73726b1530e3a385b2a98304d42dd54bf992617b464e54bd8db24c42a5dc3db11020fbc0ad54b982963ebaa5bc29f0cf152d63b394b38c7a1d32a58ce0b0bda3872a57c5c1083152b605684c50a8552a60d685b8a947107c20d833b05d1527664785ed1931522e68085ed19ed520e0a5824b1f5d51fe6c085ed1b15512e3b785b911e60484a25547d886e1072a37c749083151ae36b92fca8cb1b5ca0b545f86ee22d41d094190c99516e25285b8a8b323244608664a8af12949a65443824246a2a20c5a714ad50f631b825b0cb1506625281210b714ffe0739430a7ef04848e253d78b4e4f0602e93bf80b216e28e9c6d523a54ef61bb91e68f4f1e9c3b653bb868a1cba9d2c38d08414d369d2940ca47b0d1491e532d84962f12983c5ed1c254bce10681c29e570df479552f1871a4dd4223876107d217041e952dd89aa4b743b752e390ae23c296ec8f911861992964c1ef14593e2631187591f114ade311875122994abe1be87590f49473621b91cca53b0dcc23e529b9df60e8a92fd25f0e654a6634c8732a50f1d9c1eb526f9a1247bc60f5269849644be8979142a4bb092c92dc37d245d49561ba80d4a4a31704440524b86e61cba920c58f0c3948f60f7846aa46f163c395523186ea4a1a916c58b0d161caa46ec7610d46237290ec28f250148363ae8788a40715bc370872ea3df092c8f3c37d0739479625093fea3a71a5439551a586fa46928e5c34508d14696120839ca31f18c43408658a30b156c2b3872ea2f711548b8c7650f1927c64f8878ca29f003c539512f86fa492a08ec4a1023a45b4292512b8a4e156c2d985a9224f169c29251258ab6166a88dd177073e0df466051198ee223cc4199177073e0df4662467d8cfa1dba88ac73b0d69443e0978034a21b474c3b851098a4a156c2a1510380621492878c4c5265943461f283d09eb303747ac50cf8c463dba863c4392731425e0078a86a127003c51e4a81801e2a02844c18f261942162c680d4a0f315dc1a2856f0fbd414e92e876ea05b0da418c5025917a235a808c4a528193fbe25185249fa349e43974fc58ade1c527d6c62b0ea23caa7cfd1ab25613e362b3833d1f193e563b1867e9f2308f411786589f1f1b844514f8d85de00cc2924f8b8ea220048484f8986fa49cc8d44f8389724fda7c0c2410cb53dfe92587709efb15d446388d90e293dee1bb83a291cb2394235467d8cfa23ca7bcd37708d53dde928876c9ee34c348d592449edf13543324f6d8c561d5c3d24f6b8ade1cba7b3c6870cb13d8e02e85429ea712ec2a14f51898e09c432d4f4f8b161a5c25c850c9e97076c06a4f498d3219627a3c84722753d1600789a69e83099c32e4f3d867a1cc219cc6930cf108d611a833905dd3ce63ae878c9d631a94758488d81ca2232193c1d1064d204e046881290cf12244334f2f81ba49521abc0eb06ad075e03293be82af075c0ab47c18ade1f02188c6d306211e66082879890f321e48914f2580764ef275cc33527753ad6214934c9d631b5c90e45178a8e145a756c433234921c601f887091ab018c46a4e69884645ea439c38710e50b460f382d082ab0cec0aa43e182660f8235fc6bf231d398619c914e9c9b015413a4e4395f6289a003c663000d2bee045808d26192ac62b6833d01a927c63a284189397092c17f4985930a25ec3678986930b1b743698ae29237068439346838d061dd2486c69d0ef9242e984824b15f62332440c38d07a5213e34887768d671d0c3bc428d8db6270436889cb2612233442788c911ea0a3436b89d10dbe252c1a689a3068a1dfc359847d07f626bc8a389d68d67022c0468437089210244ce428d8112023414689d10db21b3436a894b1396270498488cd104a0bf2146c90b010e023c044808d0da2272c4408981121a1acc98486b50dc22704310876328261b7434386770cea1e2c14685c10ad207b406a90a501e23c12486c8cd104a022404682fd0dbe252a440c6d11396023c37188812121241e224878a91db112c3e148a3886e1f0a440c8c711b21c5a439c42508312006983876e8fe31d2433d47e78c661b3c32c47df8e3a4e6c3b847dd8e960f5a3ebc387084a106a003d171000d1f1687891010d5a42b23e0c4f71e5d0956754825522450b4608e82d08f3f0884195827e8e4f169c2f346f58e9a12642ebc63d0069145e24485168b8308d48c24571823a178c8ef44cda5c6117a23cc11724811046368863f0a421b0a207c4351d090c4616e8310850b0834217847e83a71ffc40440758ea2188ca0c876c802f198c4514011819a032c36b9464801f01b403584f1001e1f5c03a8011081e00e427a84f71f6a3f447ee8fe30a6a0adc7618fbf01b2005c4f88fe50cc60ac47d992310f8a49d200bc06b00da00443eb800f00ea103c7da806909ee3f7427a8fd11fc60adc7df85351d86036429980390242005c7f086150f0206147d482b102d64bcc7d9842f050a3f3c79e83ed0821) (q (ReplayFast.packedGroup 6 0x22cc43188d908ca558c38b48cb8852565ca9e88ca963710a401794fe919746bcacb81992a52105421b94bb10c2564466886251752302c5f18bbf17fe0df42cf875b11961e94473885d116220c441f846720220e7c1e0816516353346abd8429258618946688d07069a35fc09a9581202135fe1a684652b3a216c42e88b3112e4faca06824b191a30f46408b3318e6167c3ad814b09e6171a683cd071c02327c6f3824b06fa167c6bac75b24e6479a668c62519a235fc6ba8c630b3e1d6cacfc24b06fa1e9445893eaab2346bcacb81992a521054214959eaa533ce4ac98606a9cb1d6c1be9272a5a702b40e151af885246bc430959729ca1d2c8d6951f2b5e048431294bb06f655dc20e843725a60e7c419885b106e22dc41892c32a5233445df95091a0d54a6312952918162ffc2cf875b0f4954a612593eaa5a7323461e8c811666167c3ad814b25a55396a3d94bb0852528c017841b08b20584019841f0592115c3ae9543235e54a4090926d2af61de415b86910d46564427580c1043a06fc04c95c529ca2c6c5df8bff17e23064ae3c14b09aa3f52ae2cc63187a2ea46408b33193e052c1a68fbea35f0e1c8d7813f2a51570e0d084290b4e246c9f385eb235a17c43ae95af288e4f1409e9570ab830df4465859d28bd4ef612593bc91970df43ad88caab7f092cabe55bd831e06f2a03c6a3280d56ee43f88b8ab734d940ae802f072a528a427c3fb109d56de3a191acab6b04fc1d655b3a7fa5032ad8c34d2aa941861259060ab5f10a40de80ef019e077c8ca55ad8c4a1ac2ad5c37d2b2956962f68c92a9cb092ca7282feab0b56149f553c5a78a528aac2c825117555c628f951690c310a4430956baa060684a9e551da1e212c4a8b4861a8f62182a6dc69117e94dde2f68ba690c355ec97e86d7297653acad2951d26ee2184ab594db0bda3822ab5c5ed1825536e12585ed1c2256ac67e4861a9b646841a685ed1b5e2e042ba81f908d6217c43087a911561c64ab88612a9b717b4a6d8b19177a2fbc60881f90aea1894ac284a5281a22e445d88ab10c6184cab591b6ab0b0df45fe875b0296561441991c111cd561641f88d90782558c38a54db84960d34ac28575227a2364459883327d6536aac2cb692b0a07e47bc5377a5fa1d7421481a12b1a1d2c1bd95770bd610742988437037e07040f7812126ee119aad5c37d27f55476ad294bb29d65474ad585ed1b0156ae2f68d85199e2f84ad4c37d2b4f092c9fd551d8852547c97e875d034256343a583930bd64cd428f85310be20704a23813d2a395696abd92fd0dae565cad095312b3217b46388b31174e15d40fc95a3869a4a0e941871cab4310a41c3959f827e4daaacec34d227a566eab98464aaef0e4c2099576ab3317b463055978eba06842d3891b27ce17ac87885f10a3e511ca8b958cab2b46dc9bbd377073d564e3f5856d1e7156468ca84590c0e1c3c906558f896e5302ac6c4292946107c2d3823a8bd3180c28d85e8ab17159430355898ace479429250858b024212ac3c6a324d94bae0d092eaab0b33748f78beea0234044a60477787fa1ddaac1c1f91639560645a94e6aaff0684a94557d86fa51caabdc6a724d955e624f84eeaaef1fac19e82e8aa971d4caa555758d3649b2ab9c7a910bd55c637085f1241955be069833d2ad155b60cc856d0c0d55ae2f884371e7155a6303878eaacf046c0ae55658ec61e2aab1c6e1086e1faaab0c00f1505478628a91e09d5b0fcc756555f8a2a129429d555d8b820f2420c555b869a1c5aa5dc4552975235e42b88d6aa071124a815559851219eaa83c22f2a0d463e36a918eaaaf1b5432e555583f211aaaa9c3f9050955460c781baa42f18c490b554f8d325536136865ca73f0d343d352a1a73e1db2830d2a107393ba636d801f015a131c8844e75a0c241547748e75006e3cba010c4290836107401083932a59552e31586e325b95526007892e8043024c0109524aa8f44b4825860f22615516a8b8418aa5b54b4a8e5543812600aca5155418c6e096c32d553f833a45f2a9ec75d089253f43f5856d0c0e54ee06194eeaa7304bc2dc55378aca159c90655358c561b8c35855338eaa1d4c61c55318bda3252a97c5ed18e154b606582e8aa5711fc1548480aa5310a4077841b2a4f077c0de55258836107404a9516aa47024c04a841caa4315b48b0551f8172030c10e93ccaa3b10a4a8b803529ff0674a515251885253840ce842929c253fc0cc815a82f711543b294ff083205ec928551b8bda3052a8cc34d29cd545e1c98395006954561c6845529971d94a658418aa271d543a98cccaa2308740df5503883a106c04a87452a05543e224847e9ed33da44c7550d8aea44f2077c1bd038203bc10e5109a2121502a85c55b0a4954261a68464aa0f0cc417454ef83ce53baa82c69d24d9540e2249195083a540619e878a99d71d4c3aa8ceaa9ff0e3422a8765295e0f6aa7ec4490f1953ee28f8034a9f3084424052f3826a4bcaa7bc767051e18c43438676a383167439e91c0a9eb0dec1ce521d8ece4872a79c67b0cee53c62b584e6a9df033c0f69194a9db1b6c7c154eb8db64bf2a74c12123a947068e085b8a6b71b6c261935aa9771d841c684290832106c2e08199033a52eaa73c42910422174232846b086e07bc20c81c30592026417e54e59ef6) (ReplayFast.packedGroup 6 0x4bc47d893070bda33ec9348c10a60f0e341bd874b085206842f58de5024247543a9875519e13ec61658861260e0b2c4308b0516123ec40bd52f1859605ec1c395a502f60e1c16589c9139a3ec61ca83930e9610a40d085eb1bca04f4a7d42cb82f61d1416588cb25950b2ea8882cb02f60e347d885ed25e13ec6a8882cb02f60e341c393770bda3ec2a88c17b08521e04214874b03424cd42f58de5026a18149f3874515a214c405d9510a97310dc9ed4abf8bd6379409a83ff129310a43a581a1266a17ac6f28135072a0e34302816127ce0e1c3a28ad128d6032c4908949132e26844d689cf1afe052c1a68fbc859721840bd82cb0e96232c1ca8393157d4b2e21484492a0653f4ab6878a957f17b45608abf235f43c401a8e75896216ca165c86102f60b2ca8d88611326263c683c74515a10b2e4308d0702f60e341c3839507261d2ca758429049617b41658ac1157e377c67f90f104ea00d425885b9026a2e14adc83ff29710b2e0bd874b10c20dec312824b28be23241c68387072653ac21481a10bd6145497f82c90596379409a813d07fe09d421481a1083a1e0422b874b0bd64f9c3a2840128d62b442988d7f00d239d26f2c5b90a5e0702683c17b070e1d1443089d913aa17b45688c9682f74b2c68391af1836092c4308e2502f637943a9925b1a09532e9a6941923a95316a628648a35f46bc9658d070c4a561421494cb17fe302ca8a9061177d54562cf8f2aa9974b2c12591af0c4a341c0bd8ceb2299175e31d85d6a35f341c43095851c064b2c60f86251bd2167c0bd91aea5271b5c25b9292a97718f4aac53e98b5253fa965cd070852550c9658c9d159a532a965c6252ad64fa468384292a2a52ec6408449245a167c20c8c3d05924b2caa98b32a5971d4c0a5876f11e623c446391970d624b2c2e254bb885204fca5d5515a7d2341c214956f2b1a04d4a8a8c63175230f48a1946b11ea546464f558d990221842148b3324a230f41ff95b92ae3052c7e3556f8c4a10a409f83b104824972ab5cd070852550cac28c8d154e532e09f94ef07614fa668388611942341c4308429027e0ec456b954329dd341e2f68d06a4bb027c324514b87ca4a72683d56b1a0e452cac294cb085239a4224922d03321064abb956f05d24fa492e8c10a7d30b243129571177a3cac3b7859d11e608ec46387632b5a303c371807527d2304aab8c24b2021532e6498625085239a4224922d083230ec164914311e622cc46395ad0dc21e2c3a1876319221b8c3238c9527d312941b985b9034e1202831c6d70b16418a830c455299649420bdc24b08524944a6e813502f60b240e180990b76272c83084a510421cecab8529fa7d223c28a5d14b253d5606125837d073a20dc45b92250c994a7e94f8d072b0a4bc6abb92f118222ef4312837d1e5647542ce812128ae16e2978d5770496404497853a3894a4d669ac93a2a5e355dc92ed25d19f54a7e683956b2b0a2e9c7d8cc611876450c47c88fd28d61ea44318c951f570d3489e861108d5341e2f68d069aeb092c1be8d749a0f341cab588612b0a384c3128ddf157e305421495432b1a092c7348449245a06649b2841919fe0b242e0956f06fa5704174929f119208bc10682110d622e1406a86e102961e3c3c58fab0ad21d8c7d886631c1d341e683914b8852452a668c4550eca3342683d58110c255acac68d07034230547098d8919fe377c12586252b82538c9784d0790c210a420f81c11a0e0b2404c8c1519fe56461be9060ab0355ac430813507fe10a4ac095b9034e06846c48b8519fe377c7d0c1f902963e82ac6c861192e56160d08d06ab0304d409088610852106c21b8d07192e36245c295ab19fd341e214841b0b4e341aab5c5ed2ad555de3a9875519d155aeab58429027e0eb41ef8429027e0ec48be81a12a8655dc3aa9581156653baac0c429027e0ec41209010aaef27aca77556b8bda55aaab8c8b50c9955ae4308429027e0ec48be81a11636550c55f825904d254f6a739529a28253fe25885b8a9df09a412c91410b69539e12c82690069138e3b3828f0c76138c33d529f8592105c2408345253e0e72a72c6d70a8552ee1f883aca95f561489b51958dae4652a3ec6ff282a1cb4962872a813f22dc04f53c585e656b2978d46b1c294a9609d8269076149ce47a94e69c47388c3b84f2b8eaa3caa937c2c90dc21ac2916c44908521d9492883e719a146be68494e524dd465637f922ca29711543b2925107d63342808c76b1c47452c9f54e1f83f239ac0b38fa89aff0de407880fb037d1f5e0d087d7070e10a4683d3c50f0a4cd2480c901073d2b460d085a72b1a17ac878957090c32184214956a919710a40d0950290c32184a7588cb15a252ec68043e387c656d2568c86129d6232c6c58c171c3210a49618e1b069a570c6ff95a119320df45648ac7158637842cf875b15a210dc23292ab10b621641218249107a20cc47383c1073e18bc0a5814d25492b46a9494ef1e71232e56892f110c2232cad08c9d183634141be824b28e6213c70f4ad190c2232c6c68c1b08524b0c711834d1a0e568464e824b15a252ec682837d255651cc21b8e1f0fd61c348ca81992a51341e43088cb1b1a21844658c1b08524b0c711834d0342568464e824b0eba52ecac68d052aee51f49554cd1871a52bc4404be39176))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c1d6415983c6045c0ac48a783ca477a24ac49500692156a718f3f29423922379c6f3114e2152a77c10302a5538ea718e5902d63ea2a71c16502ce39aa991d3231765532e1eb83d303d2056a41ac8350739520e2b484e8832f065c0de81dd023d066e0cd85e6a89716fc6d154018ece49ac3a64fbb9f663eec1798fbea7e70f5c9dbc11b0e994cb6861906b05e642aa991cc5b059a32ca983c6c90dfa0b9a096c12d00690e261c4838b006949ae1c7926aa5e307ac0c5526b872200d2841d08301dd49460cf85eaa32350041d883890069434e8a08035025e16d2865c1c30382080c8ef50bd906653d285cc0b10a7d42d609983b2a13f0e441e9508383c206f283ec37f06fa32fa6fcd31d01aa02946fc50758b5e179a801c6d305ba10d40588267062d3cd636991729e5f07bc30f4ceb99d614fa794c59d237d3a86294878095ef169c55b8abf8a5a16ca1f0d1d11d410b7e79a839c804300840bd84290f02085430f85330b661d2c22482de80430f84010876915ee1d2c1c9838d0b6a16cc09a813d07fe09d4794906b04960e341bd874b096e3cbc6bf8abe9e5f254c4c4875529953ca61f08af707261d2c2da813d04ea00843b4838d026a0ffc2d9906b1e5212dc7a28abe9e530254048894d21560bdc78b4f219aca332c0a58b5c9d67335c5b2814b1af52bde7908af69d574d940de4af79d6600840bd95851d563a8457b4f218de23aaa759c3e102f656147508f451d5710a4aa1817b15a20b7c22b92f09d4312dc2c491c30b7616a430f8617036645a429e4d7f801e257a646c39f07460df49964af7801e2794934895e956f06842f54a9d985a092c657441584820af2209c28707ad0086a358020872b083c30f402182f610a43c0839505be1d2c2da85b321e212c42998021034e187a16fc17b0852550c568841908260b7c19e878b0e8616cc87884b12a59104e92892f0872b05ec214878107c2115422b8459191a1d2c1c98395082610542da85b321e2468413a81611afe04d49db85330c2e1e1c54e83ff215649ac87e86ad21dd2a760bd874b0b6a04d48e190f10852464404287810b6614e429993b70e8a10043ba87790d220a947508a9d15022afa54ec9cd156e28144c48a9d15ee167c3118d749d4341d47508eab0d5a154c84190031f7642e47408f012146019418f81cf01d600ec7594eab9d56427c86990bd1e5200ec1108f2e9d433a8486590b51e4200ec1118f2ea0eb417483a86ad20f9323622c845708aa05ec21487812a864bc401294a3260e069c2da85bb0b3a12dc64653078c3e162429985b30b3a32367a2800f150227945368c8d12bd4bc616592a58c2e187c2ff931ca4e7124c275526b985e32cc68d8dfb29062e6258dc6250d5d28f6162804f057d0f862148387027e0eb41f8946b07c116562ca851087c349ac1c38429027e0ec412083ad1636550c0bd83e1254a0abc939806f147a12dc965c5890a1528f600789e512be558451e914311ea538a935c429070e04fc1d883ad1636550c0bd87810b6a16ec93585a9096e14cc2ff84e7055e0fd415894e704aa2a1a939c2592a7949ae2dd92558a66185a928c02505d148ce47d87708e635054421868d0e62115c9804731a82a1bfc42185ff0e62115c92a43aba9ce0eaa916c4a500e946be9359392a34317f499a517f8b3e1e927b7c6e31edd418635187749f6330c41258cb49bcb45fc8374c8d8eb63232683c4292a7533ae2b29232991b1894acf4ad1885211640cc841a9197115c381878a90c34c8c3c443e187c249423ebc4572a021062165c5910b0603520bdc17b29d60b2c5628ac910c23874465874b06f60e1c1c68c990fae340255fc74b2a39232e16594eb02f610a446590611a01232e0bd82cb29d656146ff8de10b3e218470e875328d6386c4658c991c32305c1be91d50ede3eb409088f51c2e1d8c96595191b15232e214813f076205ec16594eb158a2b24a7742cb82f653ac16585ed1c0e53ac430817b059638c421485a7034217ac6f2813f194a4c1cac247d7a1e21d5455f42cb8bda2b441c6838706f61d2c3eb82cb02f653ac465949d155e2aacabb90f1157d2b463eb817b2b0a53ac2f68ad1245a33da568c2cb02f653ac3eb95850eaa17b4a328e090ede23cc463817b29d610a422492cb08321d8c16495351c092526252850e8faf0b2c0bd94eb0fae25241c6838706f61d2ca4e948b0bda43c43aa8aaf15562afea8b84b128952526214906129d605ec3eb91a112920b2ca75817b0fae522c2f6946b0eaa0df46c08e09069a47548a1812124e525263eb817b29d6527421495430fae05eca7585ed085204fc1d88aab29dd1f5e165817b29d610a42d381a12b0a4f9ca7085eb06f61d146f281210fae0e7c41d88fd15a2450c4fa47d78b4e1f5c21481a129c221842f58de5026a0ffc4a49584859753ac0bd8861296253ac0bd886115da2bc4683958482f721840bd837b070e0e341658abf193a389460d8d0504964fcc1ce4abf991a2afc7d88625059605ec1c68ceb177e302ca8a8bfe99d7092c92e4c8d82f60e1c1658abf1f620e341bd8c3d0eaa3234312876f11e6239c2cf8c80957f3ec4165817b071a0dec3a58429034217ac6758de5024247540bd838d070e10a40d0950310c21d2c55f4fb190c20b2c0bd8ad715b20e541c9874b235d0b2e165817b071a) (ReplayFast.packedGroup 6 0x453c56b87bd0f6a27bc49b89b906fa003c5398185158a219c7d68acd0ba318cc36784b90cad06168a78ad70ea61ed44f7893713721db447e886311f21ea41be87bd030a24540368069245e090412582c3058225c42e8834506d2292c2358ad30f4e10fc1dd87171cfa1ba44744937830a1ed44f7814b126e1ef48a78ad700de01b403483f305860904135908f21d62b14330925c90cf167cae48aa68f6b219c8a78ad707d624dc8a388f310660f941ef89b90176032410e87bd030a01a473791770f6939be0b381651cdd219e3de914f15ae1d4c036806b00d20b141e88345086e50cc3d38a4a8fef1d94a1d47bd8f7a27bc8a78ad70ea6003c539869f158a219c3fb89b8943f0dfc3d2486780da01ac1ef83850eca0f5a3fbd14f15ae1db447988b30c46191c25288f10de2287c3f4c83306fe47043d247bd830a453c56b814b126e003c539869f158a01d425294c08ba306141fc83e5126e052c4f743b780764f0c977417381ca03a40b941d78ba2219a0c2c06f00d63f543de81d707e626e41f589ef06fa0fe4525914f02c6003c53995d515ae1d4c48a806b00d2396492d93db23aa110409081851fc607bc34990531596038c26c947883af1ef4aea806b00d224dc0eb8855027e01ac034914f15ae24dcaea87bd03ae538c3a989b9076e0ffc8ea837f0f6b1bc450f43b780d201acaea87bd03ae26e472c8fa901c2003c48a805f08c20f944f783b703960cac10087f90fee1ed440588ad00f213647bc43b786fa453c9ed8ad683af01ac0348e59126e003c48a80cd019202ec10e847308c20fc41f2847b1f9e26e44f78fbf076e0cac07187e91e6600e403c91c50f6a181c7f0855503ad1fa60f78121036605bc76187e911de4fe2a3bc06b00d251daaeac06b00da3ed29c2d38500f1453e93686a7229d574e1c08439077d574636c836d0e593d3e03780691e9d5566037806d00d61d9caac874907b54c3e213930eab9f1b740c9865a938f271c16e946e938f1b4c4e355c9897a4cc2ad5c68b28893e0e36a8f82901f0884407879e86af0c8c1ab51b582ca46d2a40c0b125e942d621990b489c71a4c27150638d4a418a7a8c6df1ea13e363608f8ca67f1b6c99f4311884e0c42a02c6d1280939262128e48a28b1d848a2547980ca51e27acc0671eb14b060319480a417018c90551b3838e46ca05bc063016d002603180088d071d7c34148f78cc623dc00b51b5839253ba7bcc00505010dae7bc917686b70dac1ad80d4912f463406a91df014e4b0244ac44909020daca8147798ef246d231dc63b09cd1de62c48ce319e256ac3ae877911b6225c44a8a010be217f467d87750b3e4724ae44a018eba1e241a18f38912b22545008a050596180430d4779aba2573c66b95ab0eba163c68c85910b0615bc44a8a010ef21dd430d82b70c0244f49c5831517895746ae78cd72b561d742c48ce319e2163c68c85910b0615bc44a8a0514021e2c79c86e10c0203543868d1309da1c6c26a903d08c64412ae7d4672b5733c42c78d190b22160c2b78895140a280468d914711f21ea438e83452b56565cae6c42f090156ae68d8d1919e2451c47c87a911e620cc66b95ab227a2f1436f95cd22ee4c4466255cd82424dca026c04d0109572e38a939b228d57263488d12ab8b1d8c386878aab874bdc3c755c1a82a1bfc4218681258a1cb2adcd47d108556d632b943d095d56be3708714ab573464621913d178a10c48a451b5912a187a646c6010c39225664688950f1a1e241a18a0514024c742b08616912b225410a8cd6912b225468d8cf10ea61db48da8d1903de23f44318f3122b22f1244ac5ff191a1dd43bc8cf10bfa33ec2cf86150be255eca828ce31a1a1a4415d8d1309da47249cb84d5112a447474e88b309f2191a8dacc8d140a28048da87890f1a4b7c1a181df01aa03f430b51b58c2a17fc6468a05140246d43c58eb90dae1cba8dac5ff140a2804381931c991b32346218743236932363ae8d1b0e861d8c68995ab1a3256bca0888f310661d048df83a3191a09046868f498daa3d22ad7d4bd0db233143c08431188646fc8bb883b11fa5042ad5c75d1a36085466b874f0e8607bc3b688f311fa20cc4318f31178a1b7c3c093110862331462191bf22ed569698f876ca6431c0499055a18a361792acfc47d276b0cdc9da5597889e113406a558d8bfa1872a87c4232a1d56167b995779d1e059c7e3556f8d8a398433f48ffa18641ac78b88ff211521e604880970a810f5643c8ea885330f5414c83daaadb36dc2f68dc0aa9f1d9c14794f2a41318d490444c98daa1324aa7556b850e08faab0c42f042a070aaacc7670cf555462d385ab23bd550e4ef81352a3d045608a81c0aa7b3e44177553b83b6477aa96c39123bd54960ef81baaa3b00d40ce9524aa370c5c18c835d05dd41b609a820f0c363cb60dd82d10b690f3e1e7874c9ccb1bf4a80872e85f70b3417d4e53a0da3c6417b90ac9c8f3cb47328e531c8d54662d385eb035e16e2a11d4230d6154562618542a1470bcc232506583de554225ac4b51109417692282f325613c360498095083d125604b84949e0307b420d4ef19de2428c78682f720c93bc677882f305f23c02778cef105ea417283ac19f20e9544619882eaaa030cc419b86c4a9f70cc417354f5859a1012a50c1e302b53cfe11782ec9c93)) (q (ReplayFast.packedGroup 6 0x1b40358069004a3f5472c8fb51f8e0ffc230895505621a4c35282b71f663efc01d8221063e038c03c87b10f7247fc417801706a63f941788fbb0e1e0b9c35d92fc92ab01ac7f148ad80e61d6c1da8003019a03240358f451242052c7e3957b13aa0ffc8a388f311e222cc41e9197115a17c4303918b0e724cc425284bd0c8e26fa49ad451030924b636c9172915b1e34a7e843713360e041e047db81c601e203bc4b7238101ce0c280cd019202ec03b85f10c0e511c456821d00e6249c37887da80e701ac03494e30b4e24b4378807323863d12039c073001e243c8e18a12925b0ffc4f081f9205d22b603b80c9019a181c00780a123a227923edc921128a1f3c49440a187ca50ca03bc0770fb6061406480bb115a02844cb940b1342244e10e81f910cd22b600188ad29fa502c4ed48ad830a17cc06480bb043a219c0fc8a0f1236291a433c06f00d6244a050c1850142000c06480bb00de01ac0348867115a0874a71890f14ce07e4489cfa90b7e40f2487c75323ad22b6035806928161e3450684730ea6538c8eb48679e7210dc43383fb07da2782433c37f030a032405d806b00d21184aca821d1c3d1f6e0c280770be6003c4908927125e24d437889290f9e55ec4a247cf8ea64fdc8eb4077801e061406480bb00d601a4a2387cf128a24844938753228e502c37888f311e2087449689291066465c4f591d7248a25ac02281270faa1f6c90387b700ee39b446a8e5a8f9f000c06480bb00d643e4a318fe102d2412410e84730f1916f62de87a4882b01bc03683388643169c44d41d982d24122039d1c3212d00e63a2874303424cd421493028007000c01c875d154500e603980030072061406480bb00d61d743b28a0d2b6e251410e83ff1f410286037806b21ce16fc7e340398eba299a001c07300062684433874f00721d944aa89e08073061452385f31481000e0018867030a00e4adb89350be624ca01cc7650e9e06144d9876f11fa218c3b4807300da01a40b181f908d60d141ff94930242105433e4003830a219c306874310ce17c42f3818513661d3c3b788f3108e243c039860b000600e400780a10ed201cc3a180c901761d9450391ad0b1608741ff9439124d02863b289e4807326cc3a7895480070614305874f0ede23e43d480030ab21c52002c2410581000e3b788fd10c611ac1a88f3108ce0c840ec88f31066003c02f87cf24c221443df80a1000645dc8ea837d0889000e02f81d9115a1ec43e891f30f9e45bc3ed806d00d601a44898003000a011401c812523ce482c13f8e4e92270764037806d00d601a403c89131c96399c73183bb02064a9a489c0c9017601ac034821d0352058c4898e3a9367219c2f881850e861d944cb914311e6211c4d685f3136628bc21c9335133528be99a899b0bce28961c0942093df1a4c28649eb91fa218c47d88ab03f6184c075846a92d7040c2d185c490cf56dc3b4807310ce1d941ff896b292624ca4b5c8670eca1d3c09089ad1eaa279a433c76512d61d3c0c2876900e61dbc478883d07fe02ec064821d0e8a01bc3b189eb124224b449e892710ce0df43c1878523aa0484abf89290872574c86d866321a927ae3b1874f0ed21dbc4789197107a23cc419800f07fe1d14035943f1e7604844f5886722ee1e0c3c289ef13b627f60d089f58852106a4f7c37d0296462c1d08fcd0786168447bc557044223da4f5c06b13423e844cb496b80e602ec064821d0ed2033403586070ec61d941ff8867132e3f240a5892090cf01bc036806b00d23f24874908d1d2240c42de8169127a219c493495586fa253ea7491c491d3211c4dc407380e623a406680c912d6181c3a787630eca1dbc47988b3085e1e044aa89fd0dbe253c36d89f5139f092c9b74955885e1e043c1874f0ec61dbc47988330e8a1d0c4e785eb156e063c4f586df12aa49a436d8a2493d7211c41987410e8645dc986812105921b2c36f800f0db627ac93482cd15c127ae44d895e939f10bc28a85e10dae39a44e79177024214c40e049cf93d628aa4b5c74f11d2061403987630eca1dbc47988470e86273c4b585e50bce455428a86d7031e0ee43c78437137228ac4ed89eb94663e2c51786d30d9e25549348a2492d710bc3b285ed0f0227ac1be86d10db61b7c5598aab2b4e25aa4e7c763084611244f8878f019a032ca0b86bb0e1e52f40bd490f95f64cd448749c5801e29b425284bd00ea2a424dcc37f080d25c6090889b896e16e2433c6611e550ee606680cb0d721c3a039c18511d21d0c4d68763138a01cc2f885f3136617948aa85150dae273c7c58523139101ce474806f00da0ee484a876300e6269c4748763138a0ee406680c900da426c3039331094a219a1dcc765132e1d8c4e289ad0e9e01ac44d86610ed623c44b883b91fc125c63b189c50cc21d944cb874f12e20ee62de83b90f4925c63c18763138a198c0358fe491371d944cb874f12e21e144dc85c9113648ca4dcc06f02960eec49083f921a925c6037806b1fae514c0a583f91241252607081fd247601da49bc4a50ade142a48ac4f5222523a63ae800f150e1d0c8e14867897a01d44df47bd841a0fe40c54185830a2a3a3dac58b0a21152e9cd876c830b01b40c28acb00de453c56b800f14e61a4c33c854b158a1d4c0348705159a25249a6454b830a2b2c343854a830b) (q (ReplayFast.packedGroup 6 0x15fa336c66f0cd93a8e06a932125be157c3974e999d463a6427b91109d4713cc27a8ea2a9df504497186230cd148e60709238a437039c90d496b8bfe4b7a37bc6f712d50826104861aa9d330f45df824b1a01013607c804c875f539c1d74e9b89ee13cc74d518fa31e0a5c16054e38db6538a53ad143233e44ea538ca7527ce29c253ac5ed1f6e29d2a3ccfb728f2538e2618878a98b090454754b3885e4b0aa57c433027e277aa4fc58b293d52962118f0c9ce339c44f654a1859a3b329e9c75b02964f4aa29c59f255d45d621a93cc9ce70254049838d22e93906a5094529c7f1b54a0b4e3d9c7e39cc71e82f31c8139ce17a82f71ce5528622489eca933031406189ed08bd1fc63a287f0a927025c048853ca8f32b242f68aaea8c702540498455274951862c48510a8a727b49a9c095012639fa4cfc09501260f944cf8e7f88461072738c095012610949a94e3f9c7e39c417c8e7ea8a300cc0188396a16b098c85a5447885e4f720c9c4c303264cfaa1fc763296550ee3a9934ca87312c428f92f4a843025404b92b8a7fb18dc12f933ea7f3130c9fac577225652029e1c69322d54ed628e853aa75b1474361422b844208ac1ce428384420a0a9cdc73b07394c1610a861a8b4b169400a51f5a3ea191a981c31f05014b6e2cc92daa5f72cf41258b92a5df1c0c39652eba0621caa96dc2170c3d4a9e3b383daa5430dfc92dc2cd0815474e34a86d523a63f5c396523ba11e3f2c1dd90d8a46718ac37192a0a45f1124ac98f390fd6108cacf950ea38f0b248e386b4a4271154905c38d29c2481e08b83daa3d30d9c0528318a3c712948e3c515290146f616694ae8bbb12842ee8524a3731774303518b894a47020f4c3d307ae07a49f9815aa2df10b42259304a29f112423e5113869a1db447c88fd0f52218c38b90e988ca436e37093f4a1af1a4493650d58d260b0a846c6870c6241fe36d91e2a0931c14476465984ce1b7432c46818dfe1a0436a95c10e5540c62b693b49e03079c78050078ec61c1433b4e5780c2018c0338e569fcb1dfc0df4fd7a41a4b143f54903820607244814fc990121efc927465d8db619727e1c58f0a753efe36791e89f7702340459006800f155c0034fa181b201e23e9c1cb01d21f4a7cec70f0ada1e327bcc33d05dd3d9e2ae84ec9e671a643f34ecda27610e48dc4e91ab2e1e3273ec73d0b8d39be2a5871c905b2bc44c9824b13b10f6602082f907b2493a100c2010ff620b2736ce8f02d23f1a733ce8302d23efa0b9c1731ced065608581949cc710bc0df4e5b84760b9a728c1c902d225223cac0370f29393e11d91889c97072c7ce4e3b891a153c26e4e1f82360582203c381080d2b5e5d8917717b12b4e0f5815e959b02340458ecc902b088c1798814958b00cc0188ac49597071c7cd4ac5872e12622eac5d51f852ace3b083ed23792aae07781dd0379045e08b94a0954f057c0ae80bd003602122b1c563093613ba1dbc6cf076d2a3e3188f6694e7018c03283c28a2f1c5428b8b1a9497012c15e4a2fa41e1e6c2d094ee82ef05dc50cc11102b9283e0f4815e93c327844f5c73529892786a4c876c938b017413a49bf884a0ec24d9c13f26f9268638a899ba7fa191a1f1c38507c525ae31c867692cb45042d946fba30a1bec3614911885624424a7c249248924d61ee91c692230f7496d48e980ba125246ac5270b6522b633190ea90e30b8c16b817a8f93076c04980fd24251ee603087c88cf704140e38194847b0bac173823d0d850ee643892fb11a90ede31986c4819b1be4396407391d2216a008c6f90d89000e00180cd0192003c03989ad14da0edc55180110ee223cc419867b0f7204848bb8a190de20ffc34986a529fa1124a0b878b0c0e0ee497547b980e624cc06480bb00d601a43dc821d10a91ee603983b7154600443b888f310660334064842f0f021ee4a52940a8f7326b4551800f14da279c1be86930d3e2a54548926900ea259425291c10da63eb454c467b92661dc4479883300d601a4abb917714321bc47ab89e6802301cc4998185019202ec33d8011148208740fc9032802319ec039893300d601a400895848cf7032406687b9000601cc1db867b0f1a181c00891c48cf72a8c4d6806d00d211c422589e7000b1d54002925a802301cc1db8aa3135a000c090842f0f020044224844b143241fc4f34011819a03243c6878b0c0e169c008806f00da556433d943713ce188454895810dbe25923dcc18500e624cc1db8aa3135a000c52083ff0de228641bf88ad0242475caca87510f7122b63788a1906fe2904499818503f202ec0648aa3019601b403488ad086e119c9d6885b10ba090442388f50582101c3b7818f0ea203bc54a8435288a0de2456c06d00d60f6caac874b152a27142dc47b9886e556454a43b780e6003cabd8a6c82e705a47d94073800601cc0b9944724da457c2f8878d0f120edca23800f030a219c30787b902961a9c49747b980d651847ee43b7819202ec728417380e622b41be875b076a003c00180cd019201b403580690f72425c488892f228e052c47988f111f639647da8fc727b620cc8cb87ab07fe10dc217878d0be2181c8e285c528ba04842d185a11fba0e840b983b68f7301cc456837d0eb61ee40a58945129e24d24aad08b0776435a3dcc073076a003c06680cb00de) (ReplayFast.packedGroup 6 0x10b4af848398ea220e403a49018aea44d241cc4a5282223cc3f488f08efb092ca3943a18c923bec1d0448b8db6147c2598540877f1d94a65416da5d61cca0a6c08d247d00260b6940f177200243ac94da8013503c5dc961717460df40a6812122ee20c441e946717ba10e40b683c100120efa1ddc0fb043905b65f68777281e2ee40a6961717460df40908b1522ee20c441e91a308721df45ee414da4da585c5d1940f17720df40908901281e2ee45e5869117ea1d6434e8bf30c461a8c5fc961717460df40908961029a0f0c1e0827d086e0eec5ee8441073e4a6c41b8839049e1fac46187a90f561b8433287170e2a118c2a4959302da51ec58a43bb92c6257c1fd922e829b503c5dc8bcb2c2e048492c8f11001211245ee40098d222fd413d827d07761a745f986230d462fe45d1837d12ba25841cf929b106e20ec419824f116e230c3d4885b0c8e119c23280e703920024374926117da1a445fa869d17e625744b0814d0f2e122c39f400984f609f43ac80089e23503c5dc869117ea09ec13e83bb02821d6434e8bf30c461a8c5fc961717460df4090895d12c23c445ee839f253620dc419824f116e230c3d4885b0c8e119c23280e703921fac37080098cca1c542438549258247ec0a680089e2309dc5e5869d17e6503c5dc961717460fec211847d08fe3ebc15c81b3049e3a1c7d08f10a4b3503c5dc869117ea1a745f986232c2e0484b0d4fa19f42036492c561b8eb22e8c1be83bf086e0e7c41b87eb11861b84333561985ca08fa3f2c6950fc90e861bf83a0a5374a6c9b7477b87da1d8434e877aac2f0fd48af43e388660f8a785cf0b0f1953563d494d4ac2b1b4497e561388923c2ca7e5611886e1e42aebc6cf2bad453e211914eac1f0e04473560d8ea2152e2a58714ac171ea441b46b38d6646b2b04cbbb18122acc5f6539b849622cc419939b0c9141a6ad693f1119141460e181bb085255421b1c3632b993ebe828906907763ebab03c1691c893c760b48f1cac0b1a4442796031da219e239fc6230eae1cfa16fc37f05bd4f1e3b185ff0e161e2278dc4b90cb93c2e23f847d20621e2a77ec757278e19a2244c55309113bb624f84e69da30cfc96344039dda3c2c7688f1b1db6100c77e56038d225232b00c6f911d948a63b1878c902b48a43c6440381ce118c2018814abff06fc02981bcabfb016402a81c0abf30b34a9a43af87e604e42da874b0b5216ac1d753e18d624f842024e558da23952adcc03305ce0bb419e8410ab6b148c966554d8d1256e2a94c6412a51507620b82d0a76707b442152ef8da60b742138316a05b1b64132902ca57f1be43c54dd58b52553a69bc36125dd12beada943d265612bcaa6436d8db20db43994b778dfa4afa546c4c50b7124d6215891100b224d2545c07f0ea637521c2c1ef26e501fe3a98d37276631fc3aa8ce90e9e1e2c3a88dd90f12180414783df070a2ddc5468a8b0bfe116c06a807f042e04e40c64385870a0f5c0b1815b02224df29d9cd370ea61d446ec875519d253dc6eb874f0f1611543c486010bfe116c5468a8b298e37e45fe4f0f886a06f219cc28f067105be3b8816f0f5623ea700d0d9215a100c8064ddb8b1e1cca69bc7531e1e4ecc37f8e011baa1d4c6ed8d370e161c343a9875519d22a2c5468d730896502c30080d5283a086c241847f01fe03c4a13c77f284d57de16690aca83b1d4c3aa83e519d134de37087530eaa1cd4a0e95f719d234dc1c695f90ee157ee2148418abf323cc47c88c70f521ac438b82c9069a10642138bfcabef1d4c3aa8ce908aa34daa0ec70d0ea61d543a7941d2bee33a45458a8d08ba0b2aafbc78d0c022a2c54682caa83b1c2c38686e10ea6185c3008a8b151a03543a987350ee223cc46386af0d621454166941d17f94ece3a987511bb13c3e3a987510e0a3762700caa11c013bce04b856527650bde17b8f0f1de60bcc78255f58b12150aac5c1e72b1554b61c6952cabe712dc2a15339885e4ce2af8c36d08f957be74c84f91d3957b65f885ed17dd268631189a0a5b725ac96d80d4845b01b411655eb9cda40baaf4c6e30e29579e36e865aabcb1b841db531988664c62af1c7410e8a0a2411f867905820da48a855e18d9e0b9425792ce9d573aac0c155df8da60b7436455dd806a190417295298a464b429dcd52900694e0e0569529270542e636886df02f5429636f90b8a0cf1b741338a8ea0bf0d0c9dc432381ce0c8a17bd05f214a0bdc833505f85f20bd482f552583ca5492aedc3370e460de29cac42b126912262449394a707024421480ad2a3926fe1c389bea473072491c422d845a4e0aaecc03d09f255628fbc4f72ab10a0e141803b23ed0c8e19187cca44315242799220abaf18cc32d524381fe490aa16c6bd07990bbe177942d05d1575636892f8884350b42e08420ab931e243a086c2ab83153419787cca96f155c33184dc879f0e4408d83cea4870cdc9214885857252da004c00909b5124e2498884ab6f007c042559f84760bba26fc5bf09bd564e07287b88bbb4e242ee55818ad613baabfc63927114ede08c93b6a3ef47dc03c557780d203dc06a538389324e0a43ac1eb02b51386270866310ea47cc93a555981ca01e2888c5650bb920a621481c289c3198c243855709c119be99e89b8840320a423181cb040115fe075854d0e26)))) (q (q (ReplayFast.packedGroup 6 0x5e1108017102221dc3318557244243842bf8f1702f213c426e848d06ad15fe110801723fe1ec402091f71d1e43ec7e482b9218505e61108017102221dc331922121c205e41abc52f21dd05e61108017102221dc33187dd101620ac4478809065a155c033848d24e21ddc74790c3009603ac1ab857f02f223ac0fa902e8fbb088400b881110ee198c044808f1e2e43bc29590f3244214bc870417982fa05e47b98fc7008a040c3cb47778cc649d4408887711a23a3c15c90fa8c171d0c3ee45f39d32258488545e9a9224392280c13d025e175a234c6db0b1212e429d416d8eee32740b68cb3190e1d4c3b585ed192623cc459860b19624b0c2d38fd9035e16e425284c3194a191c3118add02da32cc64385e918d21d4c3b588fd10c6182c65884370be631e436b88f9118614044e489cd273211a462183450eca117422d8ea30b264a643978ca50dc21bfc8678caa8be714043058cb10bd231a48e58eb08a0317cc65285e918d21ddc64e81f91672182c658816d196627244e68135190e1d4c4548c790ed623cc47c88b310fa51ac2f686111926169c7ec85b9151a067c25293b909f6193c89a85010996090465580710d1a578ca5d48a98bd231a43bb8c9d03f2563c59c45f38eee32742f48c6903f22ce409a934718f2321c3058cb1139227343408cab115223c48cb934b0eee32742ce85a7239217cc64948a982da504465946eb86921bac38b48978dc253da305cc8702da32cc3a98777193a1dac47e88630bd231a4454816d19661d4c3b588f3112e32ac47c87a9116617a46349261227a1c745d78345086a02c48338319194a0904305864e912f05b465987530eee32743b588fd10c617a46348897115315bc2ba8c79096e563c2bb95ef1671225e2f48c6902da32cc3a9876b11f21ea443e913d175e182c89a8c79096e4fd2305c777193a12942f693311925179e1a2856f0e3905b6a5f8cb125861b5c3bb8c9d0bda324c2d3957b18f205b444b88a910f622bc0d7860b0bcd22be4e489cd0b72129464391352a9a32aa305d57b0eee32742f68c93297e32c4961816d112e22bc43185e918d2169c8d68b3903f227244e681b50c16164c3029321145a1faa305c777193a17a463485a7235a2ce40fc904282db4b0c3bb8c9d0bda324c2b7860b0b4e1b5cad18777193a17a463491ad167207e463c8c87209a45ac0b681b5233a40f426a8caa82db1b5c2d389c9139a16e40b694a6ab4717ac0d8853ea09b1c9c0d586a32099225e3bb8c9d0bd231a42d391ad167207e444b85f10e4e4ca40d781ab0a36147c2dc84e70a4e321c08b903b0b7e3e9aa5fc777193a17b46499159175e17a463485a7235a2ce40fc957b18f215d4ad1510f8872458a62bd31302f528968e187432335238636d84c3241252243a386370b7243c48874891898653022f4c891196652cc6588777193a17b464991d1085e31e43c085752172315ca5f88d911c2211c45585e90c2617c479c940b0e4e10dc5128c42a97f2244659875d296632c44e489cd0e2a1b843c4878b07f6180cb0b95968bd32244659842f0eba27244e681ef0bd20fec78545e9939210dc226844f0896310c203818f0bd24632448d4bf0b4e2242734c74b0e8653f42ef8e68ac370f94785416f829605ba448c777193a321ca598cb12c3623b462185ed1926470c2d985b5112210bc3c08c7914322ce4299857502963f72b0dcc870ea61ddc64e94b319621b848e18c790aea152aa5fc777297d22562118894ac2f10bc1b88211090957c630192deabdf56c45d755c790460c028a2c6930a253f6639386030c0a169c2f594b3258631a421a8baf1fb21ddc64e8c870ea627244e685b3094a130c2978ca503764e9c09a8b3903f248c477082f9204d3f660da91c495bb210c6554899831e17aa44bc777193a184ca5981f918d122462d391ac85270a4c11f4777990e57bc63c889719662b742f891452be217f4649859f2c2e32ac95d875709aa1ddc34e8ca50c4651ec59c95c711224724621837b11320fb446183d704ee19a23bbd145112e32cc3bb948d1fb22ce40a58c42ac2f57c444b8cb30d221dd2af8c8970eba32caaf7c8972af632caae3cc7919562b7464391452576571a8b1c3812345451644b8cb315ba07ac70fce1f228a056c08891629c3f387c95e85b4a6e310bc9b89338895f1a7c257529fa53e1daa788c28b051e1c3a44bcadd0bfa17fc30089c9139a45645d78f1118d2085421787810db632940108897089a0d7c2404897885e085444b55bd91ea1db2788cf111962321c3a9876d11f223f43d488631e5f44f4798856f1e5d4e769ce876ca9b70484ade52eb8c624cfa964c4f31df53d0625c869f1e813c6e34f8f1aa1a30a3c86852618dbe44f45d752598c2e4cc429393289eef05240a291fa95bb3c444e489cd15ba186c30b856f1eee31a410c940b1672310c643814b24b210dc22492c118ae48341c093db196549666588f390f1e32cc37095ca9eef185c2b78f1124b2185c30d8add139227349608f77241a32ca7bbc9cd13922b7430d861725821e243a78f7724c14b062b0905ea4c34b2430d525999623ce43c6878f19661d3c91fc6e10a953c46788931aa45f574c467913a9f5f0d041624f118b1e3c427d0c45b0f853c4630f86d70bfa1f646754efb8c4619920b6c6a302d92586af7911c92bb) (q (ReplayFast.packedGroup 6 0xf7c523ca47000a000a523c06f00d24b2a002c02307d60012509c75114cd075e371816c800b008c007958f000a0ff454340058046563c52381d7001e563c4f280cb00d200947248699000a099c1b4918e800b075cac7800f13ca284c724869900d201b40024a138046563c00789e503ae392428680cb004a0d141548f331e920ba43a48e6d10b6119421b84392bf6284a736d58f001e27940eb8e491066276c8d44e4986fa1c443aa800f00da01a453c876d225e531c479824112be20cc1b482c10d1a29fc7368e49150139b63aa850d0eda23cc423912f0482003c3558311142610e489d87a724364e62724d34d23163eb2533c6e327392986370955a83af563c01181d7148f0fcc7a241d7801e563c4f287551506291c53c876d11f21ea43b4806d00d20df44f091d504820114530834505821aa40eb87150dc21db4479883311e201bc03691f71f2a2a04310934d23161e920ebc7550eda23c447988c7001e1c4c8fb8a810c4a4d3458d81d70f492986007958f13ca1d541be850d23aa04843b688fd10c601ac03492a908d5291eac78023001e27941f98f45148e2956120912e948f008c007958f13ca0fcc7a2837d0eaa279e8ea89db8242064a4d6d3a715b5265e037806928d124fe2529330926f0d1418cc43501621b7c18c493380de01a403a89371cdd24a60378069096e142a490c62317c61922305c2630579008e523806f00d2182c965915f004651dc4a28a4712661d4c25284bd127201d449e91f7269a24fa305c0c928ee02ec10e802322be251428689330006451c1cc88f30c16211c493813f086606f4724818f1cbe24a23fbc62327bd182e3fb8920877f038407190528047182c52a850d00d601a4af59585024206cc0d380231eae55c44d6402380d601a4ac281211cda008c20086f1132e3a947e38f172016414c33e91af249d008e036806b0046265c4d683d1228e10dc98f402382c601b401189e722ee0e7c4ed837b077d279e036806b107620cc47e885b228e119c4f3843707a1182e8af8a4700da01ac5518a61141a182c8e14a6180d655c24aac9551f8d296e2cf85c494ab01ac034813f2b09293e09f84330b721d2c1d64a478a1a457c84b800f00da01ac52383d1086e062c536875303de56920c5c06b00d2062caf59548948f457c84b800f13ca1d540358069149e5524ac28121027e291a527c00f13ca01ac03481890242457c84b87550272291e7aa8f44948301bc03693a88a1b424c5208a612b5629545238a4114c2424c03780690d4a296c5278a67245a1432533ca4123ba298252dca4114c23d3c8494a47aaf6299a520d0932af6299c52087530eda23e43d48e990ec629545238a4f00de01a434f84b9145a143452d856f2bd13a66849957b14ce29043a9876d11f21ea4037806d00d2488452a8a47149e1a7c74c909d224615bc7a14a47a12655ec533806f00d201d4252850b148e48ce2c48184a443424cabd8a6700de01b403491f70d2650d452d850f28ae293a901c4bd1459291e90185ed148d480e8e89092a3ef01bc03691eb8c721c147ca46638cc63f528eec58b2125109621292c2a3970b9420f511f88461124a9196129d4b1d4c3aa89e6922b565c78547c18f823a9448a911e9d3701a403581889cb71b0c364833d1cb51f063e08e9b1d3d46eeab18464869f1b6c1a750c18dca15cc38a4f4b88aa4afa78ac0931e953c1e8608f1501d63c1a860c0dd01be4302769c089011e3b4a88ed11d0e2643228dac74d0b5f16bc2d68034823f1d1c08f40fb81f611d41bc469b8d3617428cec61f03c2185a7f4c78d0c36327430b4fa38efe1154a6e926f0f153e5e3b688f3118e4e7417986b09c971d44919432584520c9416941d59c96073c0e481d51fd1392e72581c703a23e8a725ce4b1f2d45be21382dd23d5442e73091ed07a543f6048830f12d12ac604a8ab0a1e702f4068859aa1cb0f6c1f38874a19f1aa487d50318f1640c43c650b581fe166a00bd0fd20d643cc87380172115419e22495cca09b0f7c9be50078e9616a42d594e726313fde05886df22113f6616d86412ad53f0e45291769f7f116cae24efb9dda19fa45cca570e8e4cfa039c18f00e521fe26a87570efe22c445c885710fe3bec90191348ff3190411f468b8bda2cc22fac4392b2907fe34587f4839b1a343fa407380e6119a0a8c4390702450c9cc93db11e623f40b281cd020646d44238863241e44ec20384650ff2023418e926501ce05442fa81fe9f33077c40a4f418aba477274cc06f0a22424a732c25704ca00d208fc11f0bad397e21c840691a73fe47f38ff71f32234c72f46598c661a7432c42358e921d143a5823b046a3de433b4cb38e0a4e22658c7450f1132ae09581370069329622f8790993b03f49604555ac2a315a26fc55509bd324e21794f8990f078496a46fb8d9a1bea63cc6db2665008632280208feb1fd44214c698dbe3d0203fc60900fd310e07f95da975f0fcc85a4b398dae3f0a56ec3e522dd2b3631c9006945b18cc7df40118d9a00424e6c6cf259d078e0448acc834b078c0d249c9885254724b0c39127e522be366930691531b64a8d482b8ea64b721aac0dd06a91fd6a22947c8fbb1b3473247998846540a2f1c38f296904762f1811c8eef1fd42fd87988aff1784ac5435780b246ea0c0c181009905e6214843529f5) (ReplayFast.packedGroup 6 0x15bc53687531cde0d3427040058a1a008c0078013019601e406480050d4e0ac4349893d15fa017c2b78a950ea6451c73788f911f60d241a887a911561c540c2810f02890616037806b00d2061474e85bf1cb10616037806d00d6061484a8fd520e6052c141418580da01ac00385bf1f690516037806d00d23a9c84d80072241043e2b78005127a14342f8923303f2184a064ca830d262be205dc6910d262a1a02fc00f002601e405d805f152a1a4c53640bb8d0e1a7c53f405f80f21da406580bb0192043c03c806f00d2142c25286930ea61db447c87a911e622cc0098005001e01bc036806b00d224f44c08adb135a191c38b87150c52189c075805f1d3a39ec72c8549029250c202fc06f00d6017c01d9559270a1ec40a2886d11a23f52087c0bb00f2008c3a9876d11fa218c15b8013000a01bc03486e1021e142c2528415127a169488e86e100f21434011876d11e6211c45982b70026003c036806b00d2017c158841513022b6c4bf89ad15e6191c36983110c421cec31486270d8a28ac47b82c9081639ec7da83bf021600ec9c2410f80f21da406580c98d5247dc54040bb80f2008c3a9876d11e622cc15b8013001e01bc0368069019229e49f5934d01761b9488e848709ba23dc43b8e7b21321eecaec40bb804601e415b876d11fa218c00295490b4a02ea064c06f00d2142c252934d0d262b6a05dc76d11e6231c0078a7912be4d348f18b1a80f3032c0098005001e01bc036806b00d2043c33c86e123ee1d8ca1b81d900f21444aa48a8314da2a0453c875320223f8c84e8ea9273a052c071828280f30764037806d021e032c3b191f7286e19e4370800f00d215bc03c83a5017603245368a991522143c38a84a52b6503262b795ca8177001400780c901762a0c54f81852456219a1d2c079226106160f780050a1a25040fc861b030901e62b781d900de01ac036810f019647dc33c86e10fe2003c0348787254e0e9c1d28a830a1e129403c43a79d4a152c580407980de01ac036810f019607643f892a71d4a0e949a68078874b01bc035806d0fe24a9c752923f0cf10766037806b00da043c009926d0cf21fc40028023001e143405d8069150e251448c8aa30a1e144429383df03b2321c3c3885528da4a9c1ff8a0d074e052c7d98fcf1fb63f547d48221088210fc2a781f711d507669368005128a032405d806b00d23f841d28ea7043a07621efd26d000a251428680c901760e944898184874b49b4034806f001e5184543410f8026003c53f806900de14442c48005127a143406480bb07bd032e009800f00de01a406594450f6a29fa065c00f0d1a1a9453f401387ea49b41fa83a500260014007850d019602ec0358069150e251457685bd0b2a07e40c2810f06f23da473345bd80d201bc011800f150e14442b7850f094a188c002806d0b7a0b04120826307fe275416f86f1146d16f61a283691616266c38e459595da188c034806f001e2a1c28880cb017601b42ca92e705811656576898f00d201bc0078a870a22143c252850d0482193445d88631e62162c58543f5874a004c00280230a1a01bc035806907ea16f44a28aed0d4a0adc3118b0b0cc6263c7b485948cc7008c15882b7063116f635383f48b2b1694733928310b615bc459932f0a150fd61d280130046003c84b8a7907ea0fb415b82b11e8a27941be94730496138618c895e874b004c1d2869f0d3a425a1d2c06f00d22874009926d212d004e0028023001e1d4400983a500f21db447e88630b2a552453c85bd09c20aa413385a51afd138603680690fce0b042708a808b7b008c158800f117229e22cac013000a265c2ca869f127116564cb869f0ea2004c1d2807900461db447e8863132e0adc2d2859512f11696286806b00d20d347338f308b2b1d443b688f90f5224a42b787150dc610d457086d30f0113861a28a12874b004c00783a50cc629e427094c329110e960098005001e13841d29549097a24e2270c6a50d3229e21d2c0050a1a032405d83a5021e0f7e0c2821d03f2412a1d2c00f098629e2087c06f00d2165203cc00f00de01a45418ae70d3e2872009c7510a1a008c007806f00d2017c311941111e623e447888b3108e230c41e801300f216f491684e10cca199c1ef83a51506281c48b850f04f60ac403a914d090e01244998a3308720e0472f960f2346043c2e985a4948310e4851913a92670e1c98c466380de01a4352850e8b7b48b40078a4715063d14a63895f0aee00142c7800289c3188c2868023282223cc459801300f223ec4558005019202ec0378069245a16f4287850b056215bc2c48185043a07e4309946d203240f481c886709c116f60078a83074b1b5c01185bb074a1e0226dc13f0b7501e6002806f00d255244a086a5265e143a009c50d0046504447988b30c4619143b4865f000a01bc03680690e224dbc32382410092129453383ff073224cc1a28351069a0b04354850b0ade583437486e1282223c43118751001e198c52080790f621ecc43687ff04a23c94009822529de16f426d4a4180da01a4a388e7a8cc701bc036806b0cc63ed2499c711282223e43d486450ea21da432f871712661b843548a4094cf504447988b326de090447c87a90e2219143b4865f00da01a453386a905820d1438b86e11481299e011941111e622cc3118647094a))) (q (ReplayFast.packedGroup 6 0x29dc8a388f311e223f48ea8833108e465c4318121024604949228663086e10e466f87650f1a17c42fe8daf0b3e239c2e185c5044e124492687a11e62026a331c9b908ce198c2324e6d9b4a34bc09f84330f0239b45b6906d1d2314e42dd4e6d827e371c8a388f1107a3a4421c8e6c9d23458c736d04d19bd39966dc85ed1b5d39269a9889986e229e2398d4150c021cc22dbc5151131000e00185b69563000c5584915800624526fcc003236916be00185ae823f000c08f4da38006447a6bfc0031fd10d5e00183569957000c8034c9d800640c25bbc0031cc92c2e0018caa8a03000c2804b0580063272580c00326e12bf60018f0a91c3000c4704af9800648c21d7c003075d2bce00195e095db000c7794ae780064c922ebc0030bad2b86001954c86c7000c1b14adb80064b6a551c00316ed2a7e00193829533000c90a48e9800623a254ac00324852a46001905e950f000c9dc4a8380063a8a540c003280129fe001932a94f3000c9444a6d80063a42340c0030d01299e0018fd6948f000c8e949658006259251bc0032a890d6e001835a9467000cacb47c980061f22515c003264112be00184ae9393000c4e444958006125250ec00321a51cc600187308713000c1c442cb80060b2a506c0032321281e001926a93cb000c6fc49d5800642124d6c0032a2d269e00194d08deb000c37a499b80064e2a4cbc0032741263e0018eb892ff000c93c497980064a124afc00326392556001918c928b000c98048df8006237a4a0c00322c924f600192c49273000c94640d58006035201ac003006924ce0019140925f37347c48ce692530ab439749278852103c9b380209233000c9524917a62658540104913a35647ba47bd1471b45234636b86f90a4656d472a823d0e8222a619d92be90cf45ac33f486180061d943c6845d10c11f6e232939b10b50e8612583a08f7b0e048b1875b24091ed616693e0862b11941648345062916563b285948de31b84b0846e580061d8c9e38e908d9710e43aa837f23aa1ebc3d393990242198e0c7834d03de3c3c5f9413382664dca326cc3718de0e0421c87592c1e20fc8d144d780063edc2c786d70df21cbc26b86010bfe48c2314c6392add135e37c861d252a1e243b284d68c1710e495545bd8da23d922d2c36506311656001844b2c35153e41188b7226e192416486210d890c5e36f80b1062d152e1478acc8a93000c4b593011fa1146e00186cd0df21cac06690a12b921b0c9628741257d1446001876328264f1c3c686e106863f14992450f8c721c14365450d8ec63d32282c62323e9138616e946f2bbd137602985b8894354040788378892f169c9a1448791b2556a23bcb2d04962db20d1c0032682068caee446f8da64c4220ac3f50e990efe3ae83be87eb000c91343df8bfa49621dfc0030bfa415c7f485fd0f110eae00183aa874f15fc36143a5aab60d34acd436f9e6255ccaad435d8da2505a162c2c92bc9033636680cc85070fe4241418b8da24552096c44b0509045616c80b1022a125c25092f4822b000c21489c9006a105c08a40a18e0a504a03cd53b038501be0e5939d1cde0cbc2a680e924cd01b636d854280d7000c09d812c80d3000c36c80b1062e0c641ae836f26e6070478a8585214a147428d806928d622a2034c02f05b254ea012c11102b500169db815a8007000c00283fb22be000a007c62b1edd000e00780a100de01a40358025149e4b2c001402580d6003c012806f00d20adc287406b896e003e007800500d608540c5400f800a0fc47a2800f07ca279484b802506ca35fc217806d0f0101ae84b8005004a0d9403583f107ca11dc0078d7f1e8a2794036d26900f101ae84b8025000a0dcc050834500d6250449794750e3a236c47a876b0eaa50cc493406b801e0094002909706ca257c035847508de3cec09f89a70db6531c53c406b80d601b41e889e500da01ac4aa4185890e12aa0a2c48711ed0286002806b00d21ef2012c0a1028a0a0c034806d058201bc287944f004a12e41df89c4828b0284141800500da01a416082c504820f940079097074a3d12050c00500d601a43de8283074e02842c4800281430514002842f05060e9c050945c828b425c1418005028a1a4c34f83e505622bb450681850632526a141c28307be00141f8842b074e51742828a4e874f24a41d343df800a01b403483f105890efe8b980048763090418c418595fa55f44ea4145828a2754002806d00d20b1415e869f0d2609045768afd26de22ec41d9245229e28da0a2c00500da01a41f882c50d3e1a4c5768145286628320a2cafd000a0fc42158145086e11f20a2c00507e206144c7806d00d20af4120936f116248d48a78a37070210141668b050da24d12050c005001e55247a28a6d028a02844f24145a28e23c441e800506fa468c0a284372b990a0e00283f105050e9e1d3919900090e9e00283a707f20fc400143a7874e001474d800308564e1c1d643a7a12e00140368069001e0af4120813f134e50cc1d2d12f13c90a0e21792228047008c1d8405f827e017a0ecd36702f50616002806d00d20d943054145842a0012087c46d0ee9032e371955a819310a475740bb807a47fc3d887da80f31b6c53c405fa632008e3a585b880271b748ab40058046003c2868013019601e415b80c9000a29fc15880bb00be) (q (ReplayFast.packedGroup 6 0x1d45fa824b18ed063604d85c30b6a04840c68d351ae231f46e08b7519ce0afe1bf85f4831b026c2e183ff057e055c2da813d025e04843b888f3116620cc2d990cf094a2b144d3940d006a0dec11d839f040654a40b641578b86026c0ab91ad0b4e399205dc3891d59027e2e180bb0eca0c9c04d818d0242027c2d3956d0667080c7f88d2b0bda34b204fc13d025e1d942d984a50962281c1ab8a1d0e9a269c11d8621074a0604323809f062d06368e285bb094a1e24ab6818d0e0a0cca193c09b02ae04d419344c18ee223cc101939b2bd90c9e6978dc71b8a35ac63a837f0ee23dfc47988f911fa090442387a910c6198c21b87910dc2556c5f9822da6e648f418c4203aa5e31ca0c6c07502c336ec2f68db082af34bc6e38dc51ad636e45b68c750ee207e41bf88fd1efe218c1208f3108d624dc5f940bb817604d419387430b4e16ac0a885a90e961d1c0ab85bb0a5e015c499833f0a723d940b08189051250ba0c4d15123da1e420b0c22d29e60acc158818d0312080c0b0430b9c4605b20abc5c302ae0c9c2d585a7017604d42dd84a5067e0c2a1d2c3a513c234d46e6834186fe51ca19fc4350162432a199c77111e622cca068dbd0bda36ca193d1ad01750c2e185831700ea34c46e58d6d19c22fd463b8439069a1f6a18bc33f18f90c2e1d282df13c234d20c0c435062d055e6978dc71b8a35ac66f86cb18e9054640a95250f1902ee2e183ff057e06043a3874b0b4e16ac2d4815d1f8e3c848678151027a16c449980bb051253ca05dd0e1219e197c2d485a70512422c05d942f0f121c147fb9150817708bc15982ad21563a3c86180bb100d054686790f9057e3dcc3c4815121f503be74c80ee82a3040c32f87050ce2562487390ef02ae16fc69481511b590afe8ad90fa830316d409e812f0b860ffc0c08357006a08e411d82bd0cbe50fc50c908b21f242ac7e38807102221dc26f90e729e232c215ec6a901ef0b0c07b82be83032b142d9415985860afc02880f781ee0212071c1171555030e0ac8aaa81475144776409b9cda12440518121142e0af40618601025e056c09e809b01c61d943e18327030202fcae2833706821c2404283db05820dec12083a527f627846e841819cda124406180a30242285c15e80e3064e17f4300812f23be056c2ff89e503020f4486c8fcb1cc219b47008d1e830318040908a170bfe03542fe8765025e477c09e8181078e0a1c499830a830318040908a170bfe17f44f28765025e12440ad813d07b60e3c13a83330582060448c43338c02048450b893912310c9e3e184910c0204bc0ad813d0d5219cc953874b1cea281a071ce6d0922028c0908a17057a030c2fe8601025e477c0ad813d0bfe0ffc26090d91f9640340318f21021619b405f95c5010a4aec74990eb0f2a44042ab8a3d22720ccc85690c501c60c9a51ed23b211e22b46704795866e3eba336c60912be03548198463218a55dc0788e930f2a3c62260c4911cda0ffc0518121142e0af406185fd0c0204bc8ef815b027a17fc04d86a922b65714280878b13ca257c06a86730e0a0bac260874b126608fc12082b32bd62dd4a048b2c89831c142fe866d28a245a42604a17942e2a24537890f13510af606186010bfe0af422d895f0596187a1d2cc7d256e31da185c74d07ea3fbc26042bd81861e1c3c280a3027a18042ff84911cda0ffc768845f017e0cd40428a3d025e1aa42808ea7057a1d34a2883568147030c736809b1ca60c2c7518e53074a030c2488ae7014537563a38dd495cf1d94300828b0b6a1d1c3a5800507b5028e3b286010bfe12444af80d50b6a1d1c3a585ab0b52414400280a307b60a1c01a43a588da12447368e5307fe026c06183a51d4a2b4c185878b15ce1c241a0833d247642b465c8ce3059a2ee2752c093012a380450b4ae79ca6026c736849101860ffc1d28ad30c0217fc304895f01aa035c7ba8fcb21b240cc79081651206118c5a68b2d1682011430543a586161aa4ae28ea30c0217fc573430b8c0217f42ff8435074a277c2da87430f160d0419e830a9ca7030c30085fd0bfe39b47528eb91d5e116c1d28ef30056025400c809112c609d47294ef388b62b9e57385b49d5f1aa41478eae9d733a9406186010bfe1244768845f017e0cd451e8eaf8f0e1e1435485b51d4f1d1c3a58efa861710d42da87470e9616a4aa881c1061602ac11f8a1c9d4b030c30085fd0bfe1244736809b07fe116c1d285b515ce3a8e54489a91c8f531c4b14ae792be03540539050874b10d44ef89e4867f092c5fd40c3892239b406192290f1a1e3c35493b10e861d941ff90d921fe43ac19f8fcb2796057c50c9365019e034410385b9037614d4573433f9e4216fc694843919b5030e19f8f5f01850cfe0618435086e0cfc3b287890dc20e94751833f818610d421b84911cda0ffc507833f2932033c06881df2a4a2b9c025856f1c8e2d745b9959d1629030e3c080c3086e1244736833f0eca1e2437091591d4a0e9651f8a85074a258a752c7810922030c736833f1d471d9474dcd7f0f110cfe1ff833e8187030c06780d103ca077c57385371fc90cfe40a845f22b602fc19f833514793a660f295269cdb52bc2e1c13f195616d204dc4911a5e371c6e28d6b16da39b404d8c74892341b409a820f044f16ec29a861e81370dfc6d2875314f6) (ReplayFast.packedGroup 6 0xbf60048d6b1b8e31d46d282fd06fa052ca3593db087234ba2fec76512d6218430085fd0dae163c67580a714563e8406a46cb986e2ee465c86cb04964fba17ec009081e29f46e38bf31b4a337c8a3876510c21b5c2c792c328d6135c479896b0c0217f4a138d2f1b86207c04c80a7059a0bf451593ba8f7b515400447959f3a1e2a37ac7631b451b2e673914719b51ace49985b48ce71d8c2eb874c800b00141e845cf8ade56ba218c59f0b9e1712137c51504bb0b3497f4023886216e401185ab0b5209bc12e80348ce334d46b8843919cd00de0ee815e8013002401b867120ce11249a991590aaa5854982861f1a0e17fc2c88a788ce308542aa435b83320d6a331c211040a458455881a11cfd17de3b28fa2806f0024a3380368bcf47142da85ab00f105ce0b99018867f0dfcad3418985a2062213cc475193900f60808a32806f002421787810da217dc097803d006e1d0c2d385b10bce1d0c10882792222457429e4279a8161e343c489ed08e628cc38590ce806f00f400485f7026a04bc331842f0f021b448ac8037067e1d943b1915b143216cc939904b224614cc296912d1fc603a433887850f0611fc24095112a560a7413c4671aa8e512c898433f801217dc09e813f22b249dc01e80371cc610bc9e6812f0f0216cc258852d006a08e411d818903ce477c30184e7067e1e2c240833706e2035219fca330f0e035c13c85d71f2909e63549129213a44cc793907b120a42ea0c4c33f0f1900de01e80090bee04d4097813d085e1e040d3817d03121d943b1915b13da28642d992731fc6405c75491231e4e12c42968e570116042c06c8037006a44a404e821f04f1130622594991465062600485f7027a04fc8ac9277034e00f40978663085e1e0436884610b6612c429685eb03124584069916d0ada08e43c5847301f623fa0c4c1890f1a113407d8ef12bd900f600485f7026a04bc331813d085e1e0436880910366029c29c8537009619c43a187470b5224cc339803d0f162bf424094f1066e3e7415b94ba807b0024230844b141e28cc3c3856909821aa482591171d523f8c0b481c9007a2522339d40b0f1229b450c870b0d52412caa38ea91fc605a45b54671885e1e04336c5390b65198e21787810da2085430b8e630a52229c8ef86630c0248a2294c5fd2b1a14a49944663914e477c06780d10c9b1804387878e8c2f3bdc053853723e217fc30080d514660d7c92445f78b6a10bc3c085a70b563a4403cc079038117d621785948bcf398c45382d10f1916f63c695210f1513061448f94867f4ca4453409fa3be398a004c0090aaa00242de8009122e027c19f86010eba00242148a7d022a115c3eb874b072616cc87884b1139104561658918813f04540048429013e089c0bd84971cca55b42148227234e1302113c135041e089c0e14115801210a404f813513be02c40e0819d235a16ec2d484c5022a2ddc0c045c3848208b204fc009013e245c6e2409f8012027c2dec9171ad5027e004809f0b7a05ec24b85e72ada170c26045e79b8e2db45f98db9069a07e482987531b49170e3b888f311660e1c09f93190482532432745bd8802026c48b961514fa29dc53d8dc716da2fcc6d28daf1b860d343a9914720a623f40f7886308ca10dc2de8c7500de0d348a388fd10c611944789197107a1d4c82981f703e2167c1be912f029610fc7d682430b8a0f0c2fb88ea8b7b10a41c3813f10e64c640e1822f153d137e47c84a506321ea41fbc5e70aed0f8e8f391a90482048411643a5894a4704795435791fa0904090833390c608b204fd3130011026e2d391a08013026ca3d809f01361d741998357001231746b4915917ba347c1bf8a3f0bda359c2d390f1074a569c6b7400986ae0ccc04f809b0eba00245428d3318f636fc1bf915917f2092c2f68db50b4e43c41d293fb1b9d0efe16686e32a6a4094aad43a5a682148c368819f07ea396a1abc333013e026c3ae83bf0eea0d5c68f8d651ace167ca078c5d06fe332c348875b1ada188c39f91f5107612947e1435781361d743ba83bf066600246998dab1b6a167ca078b7319ca1a4421c8dcb0c461ef2004c09b0666027ca07875d0eea0024348859d074a0d5c1bf915907c60d34125860b28e633821f1c3e316290d5e6948cb91a62188c6ba8356874b0e9462543e397ea2ee45f6862308721ef21d2cb2d18ee188c32640098b6612942da812122be1d743ba869105624564004834d1ec22f8ca4b8c7686af45645e5433fa41a186c0ab86e103de2a141b7915912c50cce04d8b6d1ad6027c63a8dc51b4a503c6978cdf0872458c41f88411066211c42e911b0242198a0abc75d1afe483204fc09b027e0f8c2198781013e055c199908305a252bc219813f21e253fc1c4936a86671d7479c8e991029055e1fb86b2813f10cc09f85b50b7614cc29c861705a2070204dc09b013e2a2453e9543295e26a421a8e46813f170c04d8157013e46b42d3956d0b4e16ac04d8135067e1302193c5230b79063665c8bcb24d2312a04fc1570b86027c04d818d0b4e55b416885a7098210d48418121066506362e1809b0b6a0484097818d0eca0c9c69a8d7118fa374c6e08b7503f20dac2f68345069a36dc5fd80b1063250e41ab4327831a1d942e181570b6a04f409785b3094a12c41ab8a07006a1bd411d83a50302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44f42ba8d4a9a63352c2f68d42932f3ddc0b84459829639f48d1445788b2115c4cb4d2f9f321e32130d4af04c10eae1f8842b0e9616ac2d483aa9a530854ab081131cc5347ea9f89e499b70a2466d4d07970e362c8878d4a99cf1d8c3c48afd090a1c2c1b884c093fb0dec4fe8cc0958f1d543b788f119322b0c5638e191bc20df48978f57008a337e091862e998f10bc1fc820d1d5518be41e814b23460f0c110832b050220243cb862f0b421e92655c763198d09ce1c0925a84c304fc655889a80bf04fc02f85b904e609821c4c3890755336e16c823e998f1c3433b4cc584324f3a658c381081531f6224922898eb570c24047d7885a0d943eb4c6f819e181a506c55f0ac21e2225fc12126ad12b63a9875519d9098e1be8cc6804704fc01184bf095a098c5064c4d897a555a61bc19d00692fee3aa87511a152fe692291e719812fd621a80ab20592fce8c0861297e30a7411f4bed9a762f348f78cba97c705b462f8c4d174a009c61c4b6d8ea22db25eec7472a7229fa09dd12f18c501ae09d826904b201aa1d9c16d049644bc9228cc4875b02b47a9413b88664b841d9813b071101ae219806b07120eb25e5cbb70496334a4efc58b096e4a4c8e889de96e7130c32e4b6d8ea61d546774b0ba34a0c62582cd37052d0986130893295cf05b45738bb096033d5c56b816d15cf31ac5558c58877b38bc6878c251ab22aac6ca43958efe083c1de839495b7466429a956091ff0d1437088fe95570b3453a4111822221d246fc59f112512ce31a84b2822f045ca9683da8907237c2414a9f8bfe0352544d58125b21e22259c4b3271d2a163b283d321ca502a541c05500b2070a0f5c1eb07b50b1e1668c5885830b1c1e482c094fb116c38187c284d709ac45c495d8db6257253dc4c3139929e62d48a778b562792257c34f025e12ba538d21f147f16a42d94a3d8b5e179250bc6dd22e52796136825b0069277e8bc850893930ba41988f3c938f158c29e49b39d1e3dcc0b5902e92bb130c9b4436daba20db4582895c8b27164c2c280d493530dcc9ae49a78eca1174300878c891f04d410784910b76123c30f487790ee527a4b1c6e10f85111e2118447229524e621792f2926f37b46008d3b2542320a497c23d0d8d249e499874c9233169c3a649058efe1cca2cbc9331501161e2c3859701a9240e22d80d491ff1dfc396445188a2114c06a48f791ee16d42d984b1161523de2d48933161619e626285ba8c7719e433b85690c75232e36b923690ef1b843578515252513962d384e48abb15747764873a81615b447643e787ba26ca096c3e702590ce647988f1096e1fa2161c3390585219e10d83e506e2120a0d2c3e5034920fe1c6842929c2115490340c988aa032241cc70d0e16035241ac12f006913969eb92768643243c2f68121064236021ebc12f00050ce619c84e3051e1d9c03e8081140e0f4c1eb845b25ad0ce6272870b0671204621389c68f7b0d143de4807926650623ebc3f927c91ef621b84248f6b05944814731848224da338c6d71bb50a0e10c828289af52bc655447786ca109610a95cc834b085477b8b012609061e10781bd034a061a0b4cfcf1d2e05a481b441b90ce4be20b0c38d03d6079c21083da80130024ac3816084072be436b8202874f10e43da42038eba1a8c69b82030e650c5e3028f3903ca1c9a0c6c6f90d9a4afc94a87450e820e9c20d416182c252cc0044161862e05846e3818d16ea002426b8c7d03b22a241ef84771b5a36dc21281210b3e1d943b1892e89af0c5c0b0818d234e2dd223bc5b50e86109218bc1611b8e06345ba800908ee1ef46e09159062e31f409a8d3506fe17b46db85a711a216e49d18dd088ef06340b0849116e9109610484d683b352f40ec4161884a058400481d9297a0022212c161044e19c40048161297a06344988b15084a11dc95b873116dd19c60b0818d044e2db226bc8cb15b508263008208844f10a4113416180121ef40b08d6b18ba347c51f8777102235b2101c5931505058633884d70f7a00248ac87d7100e080c3bb8a71026a47140b088118d1a1f6a101c203026a169c4688c6f0b7205b43a99456900f312ca638bca8fb71b5c3fa47d78922135a3bbc623107119c626b87bd031a31d48ac8bf31a5e29f40048491026a36e46d291470bda243c47988fd1b5e20cc42388630b4e234492290f10b7253fc6e18a4125420b3466f818f25621d9450383eb0bd610f4885852f0eee3be226bc7bd031a135c8ac8b1489af2cb4a638b6c85fb1be4395418d831a0024a2a840f05fa135c0ecc42903b1135e20784d71ae22fec18b8c7d1b8234d4922837f03f217b441b88351b6e231421b867111a21f0c6e886e10bfb0b34ad644d7881e135c2fe87d710b623cc8a3941111ee369c4218437236e35923ebc833118e4f5420782030b4e23448e286d70f0205b40d782cd25fe1f3e28a85ea8bfb312c6968d29049617b43a9867d27ee34aa26bcba317e22fb45e585ed121e4fdc5f742fd80120634a2a8db918ea17b46d785551a5e371c3e78da4831b1ef4004946b0bfa0ed417e8009081e06345fd8c7d0ce236b48f7837d27a506362fe83b505fa00242079143031a23cc4788847107a135c3658bdd24d23172365d10f22762fb41668da889af135c00445fd85fa002420789270d96135c0048a710bf9) (ReplayFast.packedGroup 6 0x51ac5f642698ed20ffc3158b6d0ed623e43d488c311e6211c3548433001e13544158669092609a40a58b90886710cc26bc021074a2f8a219cc01019637ba12cc19722b2041c5b6876b04b20e1c3b588f3106610cc26b87a1a3ce35fc8d444d791e220f459b910f29d63152219c8f3108e300c01394eb1a790e1e3b588f1107a23cc4238dbd061a00841d283ab221e3152186c981171a337c65142698ed623cc4598021281a0e9403387a084b323c441e88f3116652bc26b813f086609ac2dc84a5281a36ec1c389bf22fa0964134830c832f45640838b6d0ed61da473683ff02da44bc7ab832b0482048463b8da7032e3d2436a84c90d3218dc58280f6832f23c441e8b8f1bda052c88784d5032e10a46ab4da786fa064c478883d11f21ea45c78ded18461aa4717814b2ab6124c1e14c77832638a2288c98118ee2dbc2888da696c726046338b6319be35e26cccb6d0ed623c48cb8eb31af6366426a85c70b9216742cf85f11b0a17940cd907522d6056c7ea4dbd990a0e946f548ada3523ca495744939f9622b450c849309d51446479883311e2479c28891a89b772e346f5910f1aa936e61f1816c832f23c48cb88f31066171c2ce91c124e63f0408cc15d02be04640cb4db58d3219726d7c69921f536b65e194c71a1536ae59d800f165d36a65d2800f176135fe12089da9aeb130c68f4d718d32238268fc8f3106623c48e092ae99bf44bc2888f5699b704840b74a4b8c56392c3718a130592199c1a2830f04ee292a24ec4eb093a16ca643c6e3259257a20b0c45302c1130622484c080d310d40344c4d812a43f22eec5650bb9128e3a384a2946f1b5c51b405fa95e017a5cfc69718992dee2c794e489c3109c27040fb866a03ea580c0fd190d2bce0458ed2958f018c7bb4a2f821a28ba407c065101d01060208f5894b71dfcad14a59812a2bca100c0e70401128e251942c946f4f9ca3c4007865a001a470d4e311c126aea918a36801f1d5c00749979166531c312940d17762ed425288eb8ea61fa23ffc76907fe43ea083c1071cda1da41ff869321f51e9650c815d0de316ac2dc462f9482355a195c77111e220f4a63832b17d1030e50c80c287572c3c0138b28866723cc46388b30c4a5034112d3eb03a712940b8c2410251049668694c71789041e08387691cda0ffc6ba4107a11a04943b888fd10c623e43d488f31066041c0b88121044a074c6878cd313f233b43a983331782556c1a686e10f4e10dcab24333886a08b4058824104ca095c0e08bf9061b067454341d3824a00240838171044a1dc4478865f0eaa44bc18681d314a22d842888d7683a7197c0e9824306fa23f443188f1107a23e43d488f3103e0ccc1d5851117221d8c6b24511808a20f41be8a7319bd0eae9a78ae886672dec5498def2182461caad8f310dce07c40b288eb0785074e58e81d318010c368978755044a1dc4178830d16c2074c6bb430da25e09040908771066623f20e9c04511e220f41be8a7311e6231c091814b0c5e0f0c005932724ea074c129422582421dc447e886311e620cc45988f10c4a50349f594c7074a1294120839b23821e943a99513045a2eea0b8c107024a1dc447e886311e620cca668f571fe20e7c120837b0e6e05c488d8d0f19a627cc4fb822517823cc41a6806f0f4d08964fc8cd30ee223f4431822d027a04bc2808cdb075505c63b888f310660e7c39d94cd04823fc47ab88c711665034a6384a5025200845da4129a38e0602083ce6d024a00243b8953302e2019c653876318ca45646b28baa80cf0484478919711e6231c4598625281a4fac9848627094a01242dc859d0f4a089408381290faa1e4c03180670b8e26aa0b8ce6d2a660024092877111f61eac4789197107a23e43d488f311660c346358c65186a317c595940d029605c43b184f509f2172422c87150be21bc2186c009024a1dc447988b30a220c349f545119cda54cc3b888f1232e20f447c87a90cbe329c4e18c3f166a320c887814b02de314c0fc8ac70a22026c2f88a5b191d0c360928e6d0ee223f443188fb0f5623e43d488f3118e211c459940d2612189c024830d00422f8c3d08c45132a2e7459390c12ab644f412291870dce13e44cb47a18ee223cc4198b010f422ca45558b0e8f4323ec3d588f1107a23e43d4910f02962e7c0b884f922790c363b888f311660494a0684a527e904968468124850310a468f4125801239b40b6877111fa218c478883d11f21ea447988330cbe35c41868d931bda2b8c6868b8f1c5e1d4c1be912f0296461c09291a3078610fc220822b050223ac40485730ffe44f4129430d9cda00246b8812102da1dc447e886311e220f447988b30cbe531c4f0824f0482091c1cd8627061a08b4195cb2100422f14602910f17ad0c363b888f1107a544c7598b6519ae297452c93db0786048c3d0832b0619189e25386270c8d35c60b6877111e620cc4598d71299a3d5c1cf82411a1a346439d80210c8e129483c8318874b1dc44798833116618941d2940c9aeb1a3487d4d71a23205b26b6d0e321d613cc87a4d698e863a9a527c6df23d10eae3b183aa922b1c2c48a43f380e251221d5c5d7124d0e268fd85a30b8d04c61d585b321e216d409884b1071101ae1f994af00d612c45274d6591fa218c47c87a9069a43a4aad4d358eaa1dac47c87a91556)) (q (ReplayFast.packedGroup 6 0x20cc1f141dd83264cfc0e2c13d025e29fa0cbc577092a42920b8c3f706310526252812126a904962ba95e8820f1d54061404d809a13d474940f78b0e1cca03bcfe302be05dc55381dd1f263aa40b5904a80df01bc553957080df55c4032c15f143207744d9402380ca052401180771a1a041c689806f16da1dac47e886311e622cc092816d0ef203da092d22d09b503de6828b4703f23434195846b068a0ec49b7407780ee0984032407780ca0f84037802300ca041c5b6876b11f21ea4479883311e201dc07b817b132e1ffc6208b9d0d4a032c622407796da30fc5a18d0b1a024f8c9cb84370bda33dc03b8fad143e27f207bc10716da030e199876a81371894094406f8046041c5b6876b11e622cc66a8cd719a64e5ca0684a509b61dac47988b319a64fac120940d118e30d40928bca8047019408380f700ca09840e280c3020e01940cb802302f62db43b588f3118e23c45b1809b00de31946c583211a4901be31583a517423124afc806f18d5008e5b684352a86008c25b876b02e2319412c8d9082e31dac47988c7116605c2061c1c5032e01940838b6d0ed623cc4198d93018605ec5f484b709b60eca061cd7b14be2d943b484350046030c1ff9570838b065c032810716da1dac479884711661da40e281f702f609a413083ff070e12dc315817b11e220f447988471a3e0eac8878c512ae217b40ae8ad320ea313a134c24d281a135c25284da849b30040138d3a83ef07140cb8065020e2db421a9543004612dc0fb824c84b318ac68f41f78ed623cc46388b304b218ac68f81f7166a527464c935103f2336a12cc76b11e6231c45988f1061a05c69f5862502e1093625b876b11e6231c4598dbd0c56347c0fb8c82838b065c032810716da1dac47e886311e6211c41981c502f612dc26d816d0656479c115c62f184507160cb8065020e2db43b588fd10c623cc41984352a8636e4011c4350045065e1f0806481ef1a7c07b41498d3e041c07bc4bd14e2197415790fa80df1a9443b40678c561bb426c866480cb041c5b6876b11f21ea4461876900ce01946658ce119c6002413583ff00de2ee40658ce527ba1b5434c84291a6e50f41348cb880df10d413393dd14963392032c067020e2db43b588f911861da473683ff00de03dc0328149199a003c26a819719b105260838b6d0ed623e446180670ed239b41ff806f01ee01940a487a9049a13540cb806700de03dc315810716da1dac47c88c30ed21ea473683ff00ca052412684d50cd220ac37781c511e620cc115827f101a21448f986ed001e2f1c50484c3052d09365dd80cb19e64f7436a8699085234dca1e82691975071661c800f09aa31140cbc6d50d32482427590ea82932db421a826727ba292c5058cf3032e135493990e680cb1da41ff8b6d0ed645641268065176e531c66940658c562db43b588f91186096426a866900ca21f4479883311e220ac37686ef045609fc406880b23e6214413d89f716862f0414b84a524e644d427e80e50f9a07140a4815f1f810a5e41584d50ed623c48cb88f3106647043f491c90b8e5094a15834b0f4d09ee010899684b333b4a638bba849b18ac47c88c311e622cc61c8999132a30fc5ce84d510564fac0108627048a093433486ef186609fc40487970b460e0c47341f782e24faa094c1d328190496252812881ef01bc3b480671cda0ffc0838b6d0ed623e43d48cd702da03dc0928bc503ee36bc68c41f7a27a15d43bc8d04824b28140fb40f7940a2db43b588f3106622cc3b48125272e34348678bf506d20c6412082570746201c325406f8ed2019c73683ff020e2db43b588f3118e22cc6898c41168a335467780f704b22f0c0378d1527ba1b5434c84291a6e50f4661826985d257da037c9fb13021dac47e886311e2465c47c87a911e6211c419913d1e620d342b7857503de11940378d032b1a0dfc9508cf9249a10c212cc9ff03ef130c0cbc6dd04ce579cae795410c6a04f441a40f79a26342c6d680f727d6056631281d281ef342ca068d1280cf019c07b815918ba35bc8978f57074a090409081931ad505663b4810722b2019c07b83ff16da1dac0cb81f70c560024134825927ba1b5434c8429287a34dc625912f052e347c120815884b318ac47c87a91aea0962134c8f1107a23cc4238aab0d962c5212ccba3019631ea0fbcb6d0ed623cc4198bf702da531c89791a91afe370a0cbc5111b9103de135800880cf45640838b6d0ed623c40338d991cda2d8c04d8d990c562db496e84d50ed623c407b862b16da1dac47892af0b3a46fc7ab40f78dc2465c41e8b2b029611642e484370be21e3a04dc62b11e6211c62f84d71a3e130c6bb4067a2b2041c5b6876b11e6211c3b482591cda0ffc033809b27ba1b54264869908524824a1e8d3709d60a5c87580f709aa09048978be28137019c736819704b218ac8ac810716da1dac0fb8d7509aa23e4461800f11e2465c6d58ae7029605ec04d85c90b8e173464a41f78c562db43b588f91aea1ea44618c89019636a2033ce6d032e09643159159020e2db43b588f1107a23e446188f3106609a421984d5105619a437686ef00ca09ec033946b115a2cd48878c5280cf1dac478919711e6231c42388b3004250349848627074a019c1d584a902de052c0f881f7071110ce47988471066135c6008c83004e) (q (ReplayFast.packedGroup 6 0x1bbe17391890e121e2a313c6bb0c4d1bb6569878c8dbb2d6c21c8b488d9712dc4b2419b8c0a066a362d2c70f1119d62c9853a8cbb269c51545ef95461b121e9c76508b60a2c1e9409d813a17bc3e3463b8ea61d446f54635abd247847c5462f8c46199a14bc2970a7502863b187050c72504cab280a10c0219dc33f845f0d2645ac19d850e81431c143b180a11da21e2a313ce4f0f15144636887630e0a575428893c30c51184e352949e8bd30e0421c93da8baf3e5415286748b9b1b5c2c595f280db15bc0364587894a525a2a8c7cf1635144631c93891cc219da07fc0ff0a21107e20c81e5083d014602885b887070e0c722443b954607ea219d211087600cc2194511aa020de227ccf4109d913cea069497172913a66ad82cd184d136e3bf85430a8243cc07c8a9889b344942a0449f893e45b4abc44d78c4619949b6864887ef18fcadc83f6886718fc21944c9866e0de2254c993059a28ea249c9290e5511662c486d10a8510f68838e9709ee441221dc4e9110e4844069892e88671b3445786c2886313bc285442b8c7e0fde29092d087e317b471343e78aea184a098c3e702610b0e35482c282630fc4098438387063c8a1c3c3871cb90f0629d92110f810ef67ee92571cb10ece74190cd09ee43221d8cec32c0e3b821d7c0a70b350eae88b912d09f23aa21d2c56b0f110e265198c74870f3f7c27c8fd2870713dc78f43238646521a098ce7102610db687389091d1d0cce19e82e686631b14363809707e90cae73b907709ee41ca191cecf06d90c8673d909509ee4262181c3032a0d0c368fe93ea845717a411590df1d190b4e87b90ed0d5a42a2098c42b02610b3e1108fc926050b0e74990f509ee43aa13dd2bb27624832134c14b1a1108ae86e84f31d11089e5ca8d13029637ca112d4e309862f720c4d2e30ed904ee2d58188827322cc463940d2abe2c6a09bc58f19d64c6a05dd37f0bae2a02035c31903020cc4acf4069859e10ea033c28f0d260b0a02fc765051e505437f868d0c75008e011806700be01ac678806b00be01a468c8d0519ae008c3a9876b11e623e445987a90bda04d4ac78cfb19c64d442ba84a509861c7489e8d0d068a2f141d8864e80d3017c0358d05140a008c67887530ed623cc45985ed026a33ec9f485a726a243c425284c31a1a193c1208069178a092c05d816c825718847c040c384820bfa035c023091e01ac0118139018601aa094c1cb0f39030e02f877111e620cc011822501850416a718193267e04ac09b8a7e8187130c09a817b03264d4412080c30bda30f49228cbe818730ec9228cbc80d7008c03580c300be008c3b888f311e205ec09d8163026a0414094413b8b9617b4a4594e91c4504164238833044e30fc5e08cc122364a844a782cd020a4ac4093843d0275089e4598997281a154461d412999a6265c61a40c380be008c094877111fa218c4798833026a089c11680c3048230fca458eb517f1089e3a98135045a54cc676824113c104a63b888f3118e22cc669862502524972112c4c3026a52042bb84b526a2542a099c35123f5041e120819280bf041c011813900be05b43aa876d11e620cc8f3824106fa47540908193020f041c112813300be008c0b6826902c6089c11542698046058c02f8133044a05b40bd822ba25e1d543b688fd10c623cc423822b0eaa1db4479884711e220f41be91d5225e011453994c7048e261c5eb84391cbe44ecae987a7078246cc18e82d3119e205c3118a2f143d089602f8d93044a008c52f83ae844b017c0998be9298e05b2099c05f0eaa008c099876d11e623f4419886307c62ebc0b6413380be1d5401182251b1a083c099827b26e509360c984c327fa09c4001422580be08946ce87550ed623cc41980232b1e2ebc6b7816d0aea39bc1a28b0a844b017c0118135175e01a452a816c83ef1894112934c8267083c099405f80be041e035802280bf017c448802280bf008c02f8067844e1244011405f83ee017c03381070eaa1db4478883d11f21ea446188f3108e008c0bd83bd049a563c00490c11a6a003c4bd8c1717562f4c2ba837d225e431cae987df029e4ffa0fbc107004605ec190410780be008c08381f7193204d42f68c8f26e63ad40f790c718a507de0fb805e829f11040a783c083f72be4397406780be008c2478755061a45643b688f3108e05ec00481351166058c134832103f61b5c0338a370399019e1a2802302c60c8c555806717550c8e36b87550eda23e443e832a80cf44bc3aa876d11e620cc8d4804511e220f41be8a7311f2230c4238afb155610e472f90c714ea574c61093db236608a4315882b1f5a019c5178322865734c46aa93510c5620ac26a84a50dc23dac27d41fb8eaa1db447e886311f2230c43e905308ca072c21b843f0872210c6298d4b17a6289c6aa912f03f6184426a8067049247e427f4321826a1d543b688f30c4a4d341d284a50b664d442ce960f18a217b4627430dab1e008a174c0b9018a0de209cc13926910a5e2b1850a84ff10a4248405f8046123c02f413ba5661f5202fc0230eaa04d43b588f31166017c8e285bb094a5034a3f405f826a09fc261819300be090409d427f826a130c0c9805f26a20904897959884f705b40908f5484d7479c1208f1a84c344bc12088b884b339b462f41f78eaa1db447e886311e6) (ReplayFast.packedGroup 6 0x2f3a01ece6d007908de2c691d8844f2a1450e42238b4e07ca0c2d155085e04d410682851d3224e20afc6d101a6147449781458da214742b0853a823f440c8ef403da2b200f2080c6a9078103e607c808481f704f496940eb9266105201ec42f22aa486448b803d042a185c1c4852900ef180404f403d81d600f448b89ed13d603ec3b1891713da00f407589eb01f61d0c21792c3243208343b888f311661da42d98645094a12dca4b940d09e6456c867822700ed03ee2179219122e1dc447988c70f1a1e2c57e86e10ada22bc8e285a70242069c2a88bc481d700f4108891713da28cc217921923da4b0c07d8473089a0834102915508c2057c3b888f3116603ac3b18915141a04043c48569023e3c1c29e84a50c9e50341208222823f1d8c05681b3035214e408f8003051219fa075c42f258600f423987690c8a433c25b9363007a0814226891713da19143b4842f258611cc86789d5096e0844519810101d614f2080caed100d03ae01e915503663a4201ec917085e486401e84812a220d1423f89ed258603ac3b192290f161b8438589eb273a2b9c0f3952b053a06f4aff81210a021dc437788f306f620cc4638bc5073e2b5c16395ac81d7245c2179219007a27b4961915501d6033c06887950e1e1d0c3c781e70cda06fa075c42f09024864961915511320d7c16987950a724d8a01ec0eb0ec6245c0758145085e121422789ed22aa0614aa890f1063a070c169812f0a0213043399451072e08dc08085b329e614cc15d803c82030204080431d8a7252a20c2c44f089a10bc0de89550a021c2c3c485690bad03ae21792c30ee223cc4599155122e113c49c843724321184196949726de03ac09081bd2aa2516a075c0490c462db447c87a9118623cc5e284710dc6284c7258c872bd22efc332831d01d606141a9882f10d111c6478883d11e620cc56b939b176e31145828c88865b23c441e88f3065a2cdc6208c8522c63152196c84710664e6c4d58bd4828b455448b844f13da10bc3228ae708e228341698539028a0dc448a8a810ad2221411589ef0011051648b844f15ce0b4c50691551272057c5b6814485a710bc0e18e63025e55448ef81f38c0656820a2c471122e10bc90c91ed089e455496185390a620514aa894a8828b1dc447c87a911e6231c41988b3068a10bc3b481bd02422f147119309028a1b8438b95ad15ae4e6c1634145a81a0124312854508c219143c487c505a615a435482a1057213c48408145206a3f3478e8e94828b01242448bb9065a0514ac9888d03e640a249cc42f026a24e40de85392aa216e25e2c16d2736475c5eb4bbf918e4e6c17995ad02d92b2e2b4856b0f1d2526301870b28251226324864700922ee4aec87b110ca12247288acb129112268158489203d2ee673c81451d152ede463939b02da2ca459d95f9166d2ebe2858509857614221adc35b22dd03e607c91d8973b10449c482e50069040605383710b1a04021c4cef7042a10bc8f8941f0dca160c1c4434386864e224ffc2152482163c36b837324961e1c21249ad885e0fe44ff49aba2ee536c4dc46c58eee30a222bc6c50021107e3688909275902be5ce800881531b4421382dd25de02bc054842b012226b44d5841f08ae242428e86c686234bbc18880af13592e8e2cf927e97431be430949eb93d654ca5cec6f9293d2e562db92fe93d71d4c3aa89eb17752d9683180088e9330645df8bff0e92302a4f5c24b13d5098e1bf826295570e4c5554903934e1d9448487890f8617fc4814b638d9a4f2220dc7650e0a152c147869308352d1e8cf9410968b1d947a545498eca269c37c90a10a910c4698791cd0621152653e85490f111d26311945285170a3c04190d4800b112c3b2940b161623b41f2870905161d240024b0b87ca0a3c868909f10e92c168b18c5895cf0dc41af8e4101a92aae32096189547400c9fc42938c7a0a4a54cc639196517763a385dc8947159c2514a858b5239d2540cc7d19cd152636c854894ff11c472446638ada198a48ac763122929ce7369276907f112c54246278eca20fa287cf650c4e143a270d37717510d6e16e84e11cfe20442b3835a94e30d0c2404a5fa8a24792525d3e70b4e2a0251ec42919a128de21494dc892b125451e4a2f850e5862505c59f143d28161f590fa93ff083424241c58e8e07142dc46f18de2056a149c38f0525027e10a8d29013d1d261f287410e92112c1e9879493fb112c3b28afc82771d0c09d49fbab8e20da409c6f9076d063621184490319088e99690ab20d6430c1118812937f0be478f49b38ea64a7a482c59312091bbe4d9874c85db1bbc17649b3847e24ca4cbc45d1205265643a83da883718e420d496592121b1a494c23125d12426384870701a9239e22695c48f5b1d541c087ac823f1d2408f47598eb233d43ab8d168eb31d643ad8df6919f1be436692cd0d861d04362403d807a1202326c0cf01a2113c32648af88e645843c648ada40a443a454cc0d0bda305a399c5930e6507ee36b86f92142164c0fd404da1d6438c0268d6c910f131c32d487782d63cc2362c7cf11521b12428ca010e1d0b0e1618008901b135426b46c58df21b1495f44e989d238c2405c6e126c1201e2b387888fff1b24361870927211f5697287ea86df1b8c1b747cfa2a247b43c547cd88be1e523e3c1df0f19)))) (q (q (ReplayFast.packedGroup 6 0x8f49c68ed88a8b08341fc902a83fb071caa9816300f61eec44787b10fda08345db8bb906e2024444c89410a8a15a40fe90411fd63e942bd81cf24f507f61b283f9041a058c03d87bb111e1ec4432886d06be0dcc8149035091a38ec28c86ab0dc61ab44f3857d20464f3c0aa41c782c601ec3db87fb07f211840fe9239038e3e6c0b1807b0f6e1fec23092392aa61ecc3df820d07f201c40c18bb706e2024c0d68899128215a49c68ec71d82001c75e82a11d892f169c68eba977f4e347724bb787f22eda5dcc3f9012e159444c8bb783da0a125bbc0e101ca3e9a4aac093018e2552551d4210be9104e01a8a0708251bce211838d294a16522acc32f0ab21bcca15436386c6084406a4a83827a24ca4f3c8711ba639b463d8a7b1a66279c12092450b2720ec47e876d0ea6164a4f3c8711ba600247368c7b14f634cc1bf92eb1b961d444f34a7ba9d60022537c633267d276e9008008939b2a8c0bd44c7898e575c77449c995421db2457cf9f22ed21c6a8280088f931dec00443e987d222ba241c3e509051bf6166942322ed164e2c98da514de20fa37dc02329be392a346c9db22ed195634c8a7a8ca7149c4e64487a736121a2dfd21d2415164e32280088b0b11543c545018b7e3f8a175d3c7134e3efc06a42e7878a0ffa16dc5890c3e0f849ab81b5243109c6138825f0069017618f804280ab015402c876700b905e64f0830a82ab05ec175405d80aa016436b805d0e8e055443c85010b710556252805500b20174310948e80bb1a3414786ff0ced016601e802280ab0ebc144401b8dfa2ee43668593045e05e4582805d00aa0b6ca0285410e3e006c0aa82e68037015402c801b150657f403c88710f910b9e2c2940508520b9a0bcc6fd1772164c117865527ba194ca3586f90ffe05e40aa86fb05cf0b9c637878e8dfb164c36b858f05b62dda2c9c5930dfa10a49ee8b0500ba01545bd4593845e2ee436685931a6e0b9a2c9cbb910e210a411780951392164c5db81992bfa2c125dcc17b1e7d2ede9ee81790199272636b822f05fa272237ec22f05ce4ebc79f86fd0d9a1cb25bbc699160b08bc736827486b711241ad4b01892e456446847ff892e148ca4087fe95af092c56b40a38146139a57ec24b06fe4d62576c13504fe083c0e14ad79cda311a540c5892be529de59282cd16b5299e05f80bd08bd15760ef81e11e710f561d5855d07a928be74090b109ea42ba516c7eb1da248324fec72314cd076e0e181db038112e63ae84b90f9927be5808e9a8973034430084b893d713b427580c12b6d26ae95d93b10f1124e61c89192922b2f94ac18c1691af4bec59241e98e8607a2428c5b10a1512a62548b088973214490643bb8e8e3d4449941db83b60eea259c9a71f7e4f1c16588d701a911a634f858908d212e495184b318f228b40db958d22d218722b1c5631ece49cc29d47ff8db618ccaeb85230ffd235e053942689071a6453e83730896502c241935c915f10bc4fe488d894a44d2442c7530ea2378a434c6870c6212ccaa7450f851e1c148f594130ad2143a433c3f7006a279426395d6907f2a1445c882f94ee295a328c6510389201e63281f916691fe613a89c5277d1f162c994e48f2b109ca704629a46a17be37088a3256115863828628885b10b44fe426f84de296a2a7c54f2ab5114e3a5838f0ac102ae1c683690db245bc987933b05ba029422980ab0bdd18fe01280e2815718fc0ce83f516ee02ac97744858efe121207bc6a501ed19fe1c7867e8f070e3c143823104761fe21d0c62307411d26125880c8d97092c8de41e98e8e1d2c0f4450f851e1d942a5841b23d61c1434986d322d635a42874561a1e21b2a163ca85058e28721d7c767051e1582092c7490249057ea02815f075e460a3a4c8d7001d12263b284888def0e3422a930e8cff095c7ec465d84fe4f42002c8ed089621cc4d388670cba001406a4679851e4a1a141c44b10e6269c44c828284730e3c0178765047220fa339c51d125d19b60af80d48b33166436b80a719d5153e370854e886303042c684308baf0e3451745618d1a1bda2a8c76514fa4afc17e852988ba164a183c42b09621484183854089c31be45b192bf0f1207b42c9448988aa22021e0c02f071e0a1ca654289a2b20a24a358289078200f401188cf0a4e115e2d984118e861d1c22b4207840e084c20844718da212c4290853a878300f4011828908e20f02239c641271111c6144803d08772e8401144118da206dc29f80970a3a10ea1e0c6d116c61be485084110e56124c0e682b7054213ac00b42db815a3d8a144c03d00461b448ab828881f72a1421a917526e603ec0978a1d16ee0b6c0c04289807a008c36892fd007a008c3b483c10512144473683ff0c8a433a20ac275045e4a42144c289007a008c36883d7896e4d5cafa81b90f010f0624782899cda0a221cbc52100690a2601e828900460d4e3689156865b095c13283d716ed0a2601e802305120c769f3829c85130a2401e82d3ac2a008a163c13d0cf10a2601e877100461444144429d8da2169c24b852321e24d0499b819f07ea39543c18e5a851323f443188f90f5223c401e8289298e0a7495b8c6719363eac656429d91fa218c4798847053a17b461d8c4f1482318214ec8fd10c623cc4238c63187a2904628428989c21d242f68c0f0eee) (ReplayFast.packedGroup 6 0x157c370878b08b6117421b87890be231ac4e883e1154212442ff8c7b191240449a68b3b01aa129c1d4859f1126012412280d7068e26cc2ab8ac68abf17f446485ed11ea272464f454798f632243b48cad09d6146e35484d52245122e24584c30a8e146c64f448b8a8e327c261877111e6207c4e981c5267e09040098bb102da05ec62c82cd0bda325417f9351013204bc24589e48a8f1b6c261854511222a843b588f1107a2cec4e981c5267e41fc0098bb11912480497e8c6b18b20b6c8878c7b188a1d941758903195a158c0b684d505620b343e790a68a8b16448ec45298bda327a28dc7ff2a610db6912940c862f1dfc217915925fa2cac5878b290bfa231c46c955b019b2cec06688dd019a249418b84cb0dfe2cdc370836c899729f436b872f0a521f0a1b6c0cd0eca249418b8a7d09c205b43158b3d165e20ac7588b2c819b033459e8289166a48040668b3d05122cd434c851a819b2c9c18b86d7124a1d745708b370d4619c4066816d280e2cac2aa915925862ca41b68b0e862f0c5c35184cb062e2cf414486991669132e18b8721068a237447687c3167a2cac21b83a8862f0c5c46e854516790c5e1b9851b167a132c18b451b8dae0a240118b3505fa194c28d431796661b5c49289fd0e561c0457c83170d15151636b89250fea2cdc3a8876d11e623f4431837316561b5c492855102da0d1423284370f861b84391813911c22cd2265c58f0dae497c46589250f021c040df855d1919080e8ac85ed166218242d3819b044624940fe829d099605b459e91c3165e15145958b29161e24942a38b37077e080c59d4547a41a1facb0180a32c0915162d391c3165a52cc59d8125109e2cda265c5ed1662249414e84cb240223b402c8b34899717b45988925053a132c59a80df0ea62cba265c5ed28822cc2094cb2f0ea6456406fc76d11e6231c0b6862500461d9458784cb0dc2037c35a82cd0b0a2ca206fcb2b02da008c9a6876d11e6231c47c87a911fa218c58784cb0dc2207c2528923123e249428a85530d5a146459d939f262e3cc489e8fab0dce037c094451994fa1f0c36b845d0ce9132e31285fd0d622ca41648a36838310d405881c1030106263a881890ccd007e019801f04e9132688793d9004d125e40a845b0f19049e09385fb0cf51236360915088ef023c2a3888a877b1d7490692c70f150e1e421949903990db61c082cd0c563b3447f83a686d7092c1a043658f864734396435784823cca194c2fb27e220820e0c1c10592422218ac9e10e620a8215cc37f0ee23fc41ab8f7e85431f7c30888e4850b45dc418923506fe10d40c0831905920d14205836b031e07bc976423d887201ca10bc5af24a200d2106c4c90fa907f624b817a838f157410e41bf95f224120c1c52f0bd504b64cd8ab10f1503860118d9f1a3610e46b04017856e0a8400b406d825a01b46af842924320382096c06d2626357a036d15900d901ce039812122ee20c4419923510b60c549584073816210d49b981c103de01ca05ac217285101b67368caf016a366c616806d1c5a2a74922883710661ea442d812d1c6e0d3430584651a2e10dc53087c2825b39b4657806d1c5a2a749228831246a30b40c181bf1c6a0b342f7812c837f060c53e876508021be436692bf032f24bc3c4845d0aca07ea0c1ce6d195e01b47168a9d248a20c491a8837116e30b405a8d9b1a2e44ec01382c91c6a0044310864880db01b46b88e3680db30b405a8d9b069a130c7368caf15fe071499f8241248a20dc41187a9060244f404c806c82ef1b7c4ea83ad032d05ae34b84ae816b456405a40e588464a8a05ac0e5185a05ac4189235031605dc6168e3501c202d46af416ba40238b40b591ef1a2d05de7108aff0bda383c14e81311c4217b4707816b1a2e38d40bd8d5f02ee48047164177985a0b34657837d0b4e189454e945f109223245ca827282d72bfc2fa412d985a0b346578a9d20d103967368cae816b0dfc16692a1080a063c21b80b481c353ac0108e2c816b109410a842f037a04840df8099068a11dc61692a31c5a092c4fd83a2806f0ed40b1814b016a03647ea82bb006e05dc74e903d02d63e1206cc4f113d649cc2758f67006205741de40b582c613c405a89eb24e613ac7b3803102ba0e1a05ac1631faa00dc0bb8aa7207e3e1c0b58e9e80f7318c64f834d175101866338b3703f2326a003c3f900f60184003837306be0fe410684f101b20a7c05a83f901c10186030800707f20dcc1af820d09e20db406cc55f01b24ce485a4007841a0fe41af8007050a03660f689551279001e00383f901b203947458061a09e0182072c0d905720fe487580e18ad20a140f6904f113103661fc807b0996001c747829f016b0aac00b407b8f0e0a12030c20d07f215a49788898800f2edc0038071025a4af46634007976e01c45dc820d07f20d940c18007016a038406c80e516ee410476f8091035a22647f685690ada40ec823848d00c221bc3f788832726146420086ab0d5a54448114061a96e406c1509044800f08341fc807103062edc0b1837100f61ecc3df9553038e018404981ad113225045df8569271a3b6c0038ed705423b8a030c1c72aa6058c03d87b30f7e1ec45dc820d06ca0d7c0fe8fe50f0e151411e8061178908f69c68ec880c32efc3f68061039e4e4c94584010652)) (q (ReplayFast.packedGroup 6 0x99c58a834d0c1629ec5a6465389664d6c0044651896619264868008896712cc4f38d71001112ce00486ab16ea24c4a208b690bda2dac90092a3002653ac5ae802309662c545a683bf16dd06360c6817a8c6b116c401433b867601ea314ceb503f917bea76886885170fac14543078dbe0c1a2ebc6410bad173ea3588d0839f1a644d44195839e06522c2c7650b090936a71824c8af7538c41f42fd8d9a0bf22a9cb6d0eb112560248cb4809b13c40264433842a198a1b2d3ed092907863668432829f1d6c0a741378dae04da0cbc4291e1a30dca51410192660e8c090934a81f328b4566407ba57e47342704059a2b20164650807b2af631ca03dc4f10202065c03d80f919360164650875d22be49b464089ab09aa3d6a0cbc05919420fec02c915f1941040602c8ca10d4601649368ca081f3016486b8ca080b3154c64d8ba9137a0d9464c81e100ea504463184a511e623e446387a901f205b402c817b019605c464f82cd0bfa4bfc37085150a3103e62a98c9b06ca3264a0888fd10c623cc42392b703c2318c5d480f90df21b340ec8171148230f453e87c30eca065a07ccc9b1932504447e886311f21ea403a84a50ea21da44db89bb193e4e7c375955b227a3cc4374856f03961f4c074888f0f3a1b44a56857b02c613c407c810086cb154c64d875117520d9431986cf267e45541208c630036327c2e1c76d11e623e440f87a9058b44dc162955a8037006c40943658aa6326c3a88ba902da05ec315876d02e223cc47e82cd118e218c72586b1193e1b84a2386d518c6008c34c836483c3154c01e86f303c1154e8468c990512423464c80550aa5159628784550a19154e64f8ba90aa6318c3b38d650ee1154e4de85f4895f1c14a7b43b9954605b20f0c17119361d4447686e115ba2ea40f0960102da20042fe41e19752188c3a88c9f03164adc7cb816c83a310bc649848103c220e2023c24b0c4a0dfc16692451ee24d6441b8831008e208c462923513960bec35886b525620374197855303a21e8a191c2cd22ee1bf4314883084d717f486d94f482e305c41a7826b2406352c324856484d70d3c191826b1a950c8e0b880590bde354a135c32302e232fc7368c51069e1d543b688f3106609aa191d5751aa505c61a781710d4a0d3c0b88a210646352c36a84ae86470d3c0b883b91a46170c6a98e6d18a227841dc8d2302e239b4628824b17a20f9419145c38d4251321dcce6d18a20d3c0b883b91aa6170c31a85cf1a9518d61a781710772354c7368c511f062e7c6a682410ea219f22e1c171069e28842e1816b1a95170e090834f02e20ee46a98e6d18a2278412085c287731d848cd417182e218d46a941719aa239b4628834f077212dc69c87530eda23cc47c88330f520e8c1208f1b1a96531c0b88bd08b8734e43a9876d11fa218c0c98d4b1cda3144a6389e10b862f421dcc12126ae0d3e3248d530bf639b4628834f04c232fa1a7c5fb211a17ec6a683b91aa21a643248d530ea21dac479883316e609047368c51074604841a743b99a7219246a987510ed623f443188f1232e23e446188f31066207c1da8e6d18a217ec69684d5001e353c3198aa3267e348c1208267073a0e8c5e8873d069a3cc42e383b906011926a8285fa8c6b523434e85fa8c2b2784120814982e2052411645fb9a9639b462885fb1aa6173ea6385ce8bf7352ca0785efa1ae35347368c5120fa1df42e7d15917a115961448d528aaf30bc3718c3083af075c65a44738d3e2572238c5fd1c2509a61348de887530ea45e4416b8daa05aa077c803114e03ba1d2ce6d01990c5e2b483a481bf24ec7b0891c819b03340948b3d01be155c59a412982522cd44ae8317025304a406643178d3a2cd2101c69512b904a606f8b3d124a1d74a3382030252055c2ff8601022a02fc38482c7025a11ca101c1292432080c2148b288407037c59e8b3304062c9c3ae8b2b08721dd43538b2d22b215d4ace8b0e825305b45958129166e1b8c18b87810dbe2c3c1df8917165104a606f90d71679037e06f8129085e11c206fc0df064e173c59b40df96620a242f680de88e300f4492859481bf2ccc238876901be2cdc3b3856508962c2ca054471924a1d9448180c10b221b4497e82db22ae11c42e784e70ac22cda2e7c6d10512249403a84a507d22cc42f68b330afb151448143e9a80a169c9a881ad2681080e4928609040605b42f68b3122b20a72101cb330eca1aac62b83e90dc2080a1f4cb3316520fa4595857d2b5a2334463886311b203348ac8fab161d15f61669159161d0fa649283e88acb04a459e40df967a15940b686250ea2453412080df019a284c72586e3068a0b2418b92968acb2cf40b6862500b2504447988c711da1b8435882c926ea2ca42fe8add161d157e379803c8aaf1dc447c87a900261b6c492908d098625743288b370c6a196caa0816d04da000c097886713ca2e742e784708a8f185469745299ba213546fd44a789aa00da245c60114fa25121d4cad71a21086e26293308417086c10588e7278e03521a3c60115cd091650786ec82332864ab381188093122c65380490da2456448b828907ee091464f82db0836151a122c04913a6456414e95308093012464a848b194e05b43b888f31166035e49f940c809314a42458ca700b21d940b691591762245c62c89d30bea) (q (ReplayFast.packedGroup 6 0x55448d685b90c7e393c29a8fb91eba13e481046eb811e022c80a4333a2b20f5c3ae8e6d0116023c04687eb0dd63ffc80787cf0666454c35f92bf045e1f642508ff51fd64024231895b1346092c528869d1f211bae3f58f3922b20f5c0598001011e02340d881ad0352079c168878122a63d7481091ad0b7218fc29a8fb909f342cc30887b487af1d740478089011a3bfc57987cf07ae3ce43f582d122a61afc72d43d78112023c0468eff15e60f5c9bd43ef811202341f78ef887af0fb478941a19cda268a087d159025639b408781a10da20f820d0c3d7021f0224046810f13460a344a58781085226740d089d1262e20842488841019a26bc887940f133106860458089283606ac3ec8ed4821f0684087878109f24a8c48b8a511526021c045808f0112023436b8ae9262e2bdc40e8aad113a4c542f8815689f34a8c48b897a821f068427c8781021e284437588251046238c42f8f2f0dae28d2375c089011a272c51393171ae228d20d0c429034213e6043808b011e259c4ab8afb0dd6213409088a1238a16d44b68743262a17c474d41a1821e435c2148a151436022c044898109f2135478f81b12025043e0458089011a2bec3758f71109604841258823021e068498b869d14a10686351869d15d104aea33873113221c8c583872d15de1cac045808f011202349a2941713ae28e4950884b104623140d082ff02561ad2398c72b22e51cb63958723160e1cb48b989908e5b1c24219472b8e462c1c3bf8e6d13ae452495189910e122bba391c4331e6a2644044808d0da21e042118a3915f6212c41189cb15de068406195d68e130224046890a8ddb2bec21946eba67a2bea219ce6d13ad0686044808d1396130c57740398846112473481a1156e00e499a819b083a1e2c55884330d822252373c28d22a91a9e1258f708d43052c2f44519a98e1a84736877111e623e447e88b3118e1ea443185ed0d4e3eac02481d905121d9453e8519214201ea28cc2891cda05b4186940d094a146428a92ff16360bcc37085fd9146119228cc6d710f24b0c73685192a321b842fe8c4e8d4f1a842f686a71cda0bc44d28c610b4e0a74356c36d02d90e5e368853b0a8602b41cb46a78ee200f44768e6d0dc2531c47988b3118e1da4a59849511f21ea438b818b02da4f1418646a19cda531c02c4363840a0d8a34dc6d7248d1a5e066917701f116b62d680588d2b00ac0148694872f025c1cb4695aa3e00d2347c37119251a2e2dd85b3285e2a0a102c2052b991a0e34192b48d130b7c07c45038a06271a341c56925b21a3c8b3467da2d64ab429e467b817e498a33ac0cd115e03e21d5d17723522ed212ac25524e60eaa06cc1630296135406c8fd514323e12338c69d1bc1199e7368c848cc7263c64e405182fa03d4028808484571f0415b822a8cbf19dc90f4659a2363bc45d546379cda12522f0d4971ab916be2fb87808b5b45dc0b841838b4e060c9a845938c021f1c646451f945603543c583350e5d0e9e92281708717480c011430da7d605b210dcedd1d05057e9cd885b11b23eaa07cc6490eba03e48308b5881f3057c13380f902e219244958b4f1cda055c0668601150a4ad42bd8b53074a086c9cd824b16ae22fc9fd800f06fa2d5408a8fbf167d086e36880f902e219243ae83a505e215845aa940f0efa0df459f415faaf6192207cc6492b0e086c5ab8353169e0c3407c8b5504362d5c5ac8b1304ce15d4304818b169654342f688db16a221ec446815e861b2d6407c8b5504362d5c324818b0d3645645a58e6d16a62c4c066834d0496248207cc21b16ae03e4b01864881f319243828691109e03e210dc30d04362d52186c30d16a61a0c324430d8c920c345ac915916260e9c45988d90716476c13343a7a7d639b412580cc87171924a86884f16950c36324892b0d121f6a10dc3a7169e086c18685ad006200cc495851f0bd62a1c8e181af04ce4b0c2c9430d87160c3431b86490eba169caba823104ce1f942c9c12516b10c362c98b530c921d7432f8a890eae1aac17887cf061a39b4066824b0b4e13948e18267101a135483886ad20b10c36324875d0cbe2a24736851505e22d4c3ab86490eba033412593eb061a22c445d86e10b4e470c272919710ae22f441d920d04ce4bfc2f885e109aa172477e8ff323de1f8a1c5c65f0d5619243ae892b006a16bc10b851522b22c4c32c8b530c8624e46fc8b3f2b520e2c06646598c92456458992011696080c5ac80cb204a42421ffce6d07fd194e3aa95bc8ca317b40b8464996b639b40668b4f0ea619245a98d7116b219443b2876d002648045898d651695194659f9201004618cc52a933e8c932d6c73680cd298e164e8ac8b12874f17b45a843a5a2b22c5c86b940f163e2c441be83a5116220c4a4b84a5288616ea1d2c7570c460f7c8bf8b1884cf0e944f3826716e2195400443a5874a00241338b710c660e9c259c241267d0e9e1338b710d9e1e041d38b750b260e9c5ba912f1682099c5b89245073a2d3439b86f3084e2d742e18b14874f19241d38b5d1cda03341338b7100121b3c32c869d162a1f9c1a682410c16194a1d3c7c91681099e25989311cda0334004865116ba1dec5a0837d04ce279c36a8a470d02004c3708b6f162a18ac1d38653a5fa2d32133c65116ba12cc004877b168239b406686530482) (ReplayFast.packedGroup 6 0x52f44c340ed816602ac23080230116023c73680f1159e0f7c0a88ab511e6211c44f810f153603b48bd40f1816602ec736816d298e261c05980bb062a02aa05dc0f1017626040a888f3118e207c05980ab0112023408293171c96004c4c341059ae2023c0468b030c561ad2078c0bb1302054447988c7108e39b405980ab08c2008c047808d15c60694315845512c61ada05dc15111e6231c44f8847016602ac23080230eca39b4045808f011a03c40828ae3034a0e3422a93270dc21ad409587910e7202ec5564105816602ac2308023020a04741c68131023e28dc1c6876508420bbc1ed802f10ea48a208fc0b301561184011838d242e28dc2ce80870d02227c40f808b011e0224046811f0be2177c2ed8ab9262e25b416c83ba823f02cc055846122e2008a08ec0b301561184011808f011a047c90b94f725d61a1c136825b1ef242dc08e8fba826318c43b280d30e1a0a546558f950d0a3bb208fc11f0d0e08d208fc0b3015611840118391010e023c046811f078e4bac34389e50fe2126c85b411f811a047a082c0b30156118401187651cda1da4046845508b6041490b959f05ce047e34390ac820b18c40438a79267d03c60a888f3118e211c40f8e6d016602ac2308023010e047c22a81a5021e1a040789217020a16ac2d4824104e2067c098898a833f02cc055808f0112023498b894b130e44547bf412b82a223cc46380b3015611840118765011e02342d38919242e188435a8ae2823f02cc055846100464874078c0b302a223cc4238e6d01561184011808b011a0dec1c681a5020a09047bf840b133902ee2f885da815702cc3b880ab11e6211c05d811f033e39b4423892d0356211c059803d025603c20d5d465034906a64fb91e71381069672189c0833f02cc3b48ae90abe28d457d8636823f39b408f88f3118e20cc40f819f1c7e27443d08a08833f2a8c2238b030262004c4c54131811e022404686b505fe18ac12092eb1301047e479811f026228d404384828187255c40f8089011a030a098ce6d11e6211c57d86e6823f211c419808b011a39b408f8afb1962266208fce6d011e023451a899d13ba1b548f382410d3236d40e78d371e6654f429390b6817723cc05580b3017600f408f813105e226148b94131918e023c04686b52a6a4c9c39d89810dc202cc01e8847011602343b1878b086e11242068013144d047e059803d11e6231c423808b011a047ca9a932713021b8409889f712f609cc3b18907144d04c6463808d2a6a260436d8131298a20cc40f81a1033e25420d0c089011a0bfa08fc0b3007a23cc419881f0112023408f8a0315c6261c736816d235235fc17f411f816600f408f897b130a2544319933f11e620cc1209345033f479c4a5411f833e39b408f419f816600f44798847103e02240468afb05fe0904537835d144d047e059803d11e6207c044808d1382030c53740bb816602ac05d811f0257069428c411f81560f9405588f3108e02ec07880870859043e0b68afb146103c632280b301160224046855f12ae2bec4a5893507ba24449ca8b051df206b47fd40bb9cda23cc05d80f1077223cc05d884715f6043c5518a30821f021c211859481e3231c059808d1c964c9c44b89808177211c73689c115f61bcc51340ab834202ac53180bb12b602cc044808d298e294408788f3103e0bfc12092eb1302392c5378a5c8177043c47988c7108e10d407880ab14c602cc0438e6d01760e3437b8a3714ba1bec16c9309130229441dd9216821f02cc3b68753148503c60d089e30166008c044808d021e256c0788a510c66194c41084b305fd043e087801314a1043e14480b2815702cc6b88a510512043c73689a3015635c4528808b011a2d142a48a110d4e256a087ce6d134635c45288a5d0e12103c4ad40ab8166047c095835714a20a2428c895b1cda02cc04380ab075e043a095ca5d02a223cc42388c72612067c528411f823e29740958a5102a223cc423819f939a39b405d41518ee202ca095d3eb26be4c2208fc0b30116023408f8a51051239b44d18f71168a284208fc1a1011602347b88a1108524f72087c981168e02ea078c089011a5642076c5f1262902ee4d18afb142102ce05980bb103a48d43768a3908524a8c48b8aee817702cc8ac8991025629a4044808d262e2c346b88aef139610ca059c12b021e15548ac808701160234736875d035254dc05980bb1e72483450084a301e240140768a6714be2a447f3811f224e0f3208fc1e30116023435c86f90a5612848008ff90c1e29344b9834d15a903b622e80ec81e31b043e740ed810e03541da808b011a078c7fd897901da03c41e583c911a502ee05981a922b21d7405d81510fd6047c046808b1ffa078c35c92bf0d7a1f6429584a11fce40047fc84630c22293208fc1e32222047a0a8c0b322b206a405d81e30f0e177408fc5310a5e1e040dc85b8817754dc3ae87cf0d821fac0f691b91c9d02ce0d4875d22b202cc3e786c1241a1faca0e8e4e816702ec0d481b10eba02cc0008089011a1e040d781ab1d6e3b642bf8f391e06054430683ef0f6a3be423c8ebe817706a40d8857f0efe54dc0438089011a3ce49068a0103ca1ae422f8571023e067c77c83c5258643c405d870e836306c4a4241a98eba45640598001011e02341eb83330dd606c40d681a903ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2076ce6d18d2323c34984e30a9605b43b888f3116650342528ff681cb39b46348c8f04824adc64886930512152c18540c3816639b464b80c30ea631fa061c0011cda02cc64b876d11fa218c737939d0a9a31844d8846b08ca03a40e5832f0c22222a05dc7c3051102ceabd8870815715d40fc92828153131c112933e814b0bd417c9058811b1e3c54a861c8113239c4a480d4810f55ec1ff405389764d5c029850280e70f7c70e404780e62d9c9008e6d019a4564592800d01122e645c98555067e03e2006c001001a01cc5b38089173239b406689430b4a2c940468b93008e39b4066807316ce022400685a5164a2e645c988d700420e8c07c8a77106e20c41bf8823246a0bec3de8404801b01cc5b387e11cda00345928b9300e62d9c0448b99019a251c2fa95a91691011e010804701f10036120807316ce003404388371062208c91a80a501e239b4066837f01122e640398b67164a0bec3de94f4810f090473680cd010e39b4066824100e62d9c8f386f3169100361208e6d019a3dec0398b67142e01cc5b3800d014b0394324400d964a23240448b991ae22e6cafc800c811302245c9808d80e648045b3408980e62d9c4a3842f0b2a02241a98b2481132d2473680cd011203e41bf91ef0efa20c403692350e0a1d8c3c5843725620b2454c408980e62d9c3228e6d019a251c22486f316920df404488d701510226224842f06b60b744f88811014a10740f38908810f491407c407380e610d40438e85173501ce0438b9b00e635c45c9407380e600840008b251cda03340398b990c4a250c07c8a77008e19d437e86e10111021e0398b991cda03340438b9322b22c9446b834d065200843244087802601cc5cc8e6d019a2c941a694eb01f20ca436d8073173209045478f1b00da099c06588db1182003c5bf4073ac2a03e40468e6d019a11844a380730dba021c058843501560904142831902420d9c48181da81570234043801317265854039843701f239b4066837f015351cc0544087ac2a0234039843701f239b4066837f164a021c5c9877d015314340364087811a585403986dd010e2e143688947098617b42be8b8a80e72e6c07c8e6d019a01cc592834d08ca216c4198697248a0484120819311ad023632a961501f21b4473680cd128e2e4c8ac88d7248a20dc0e6808b916e4dbc0364089886e1f0c36e4087810e51045c940879cda033400d80f9128e4cc42529159164a0a7457e8b9880370f7c2aa401182420702006d08d00d9002e0488fe510f1000605980bb000223cc005876d0ea22604257800d01660004479876d0ea639b454994c7135d0036059800111e61db43a9896701660004479800b0eda1d444c080bb0dee143a005c00111e602cc8a1800111e602cc3b6875313d10006736800b0482003400080a901750006000884701661db43a989af15f6286a005c011003602ec00688332006002a00dc00d0dee02ea008c001016600443b6400d9cda021c0068001103e02cc00d80890eda1d4c4b3408981560224046931713a2092c574401b903e006a043c81f017618cc99f82411cda006e0d08001106602cc89f894a8023211c419808b011a1cdc205839d133900360068001108e02ec00880ed08524d9a008c0b3282201544c0400d817618cc00d933e801702cc14481a8800339b40008011051a4bf2000ce6d0186004442380bb0156021c045808d133a397c205899906f61d9400080ed0c664cfc7a8874d04be24ca000c08b011a211c05584091cbe102c39b873b0022266405980bb229a22cc32389af0da60bc447c88c3001a002c000841b04a226043fe880523fe21ac3cf866909aa12aa061c011108e207c05d80ab011602240468e6d1296267498b8e5f081227444cc84370eca4afa008c847103e02ec044808d07322bec008810512ae272c0d2863301864cfa082c0110732211c05d81050482043c53781a4821f02cc14480bb0cfe021c1634105908e02cc1cc883307460e74090873b0e6e09348a681a4802304141cc80bb011202343688011021e13142618415160a14bc78282b11df1043e41980110482023e45283a2806b1b4428e81450d8500460438011003a0b1a008ca85010e02ac082884715f6227c40f88b301761aac045808f01120234008873b0e7a0df401a82e51266044c0c98003094a068c0878eb70736192c7778ecb12f62ab43608417262e176c77a85591dd5043e04380bb006a0b94001808b011e043c2978f3707363fd2089c087017600d41728834806b0df439d80bb010e047c0a8813103c6044c1fa8035267e047409541518176021c045808f011a3ffc968811307e904c605d80870a5e575c095811d106904ae09880b2823f0df439d80b3010e064c08f812b0a5e000c08e8131851227da095c08f011a416c1cd8f5c823f02240468ee707363ada08ec0b30176021c0178aab0c820a4c5ce827713021b840c44011820a20cc40f80bb010e0e7c0908193023a1d1c49982e50bae02ec05580b301120234144897b262e0044574411d906646fc1cf410f810e02ec1728c36820b02ac47e8863106602ec04382dd08560c4405d80ab04820e8c1ce812106f64c3c21b838508cd03c6090824c81db39b40d240bb817602cc0769309119223d43b840ed81da23cc0a840ed9cda211c0768b03017602cc0b6810f298e) (ReplayFast.packedGroup 6 0xbfc04c822f0eca18cca10826d00622794503874d05da046c22a829880631d9436780310287479424c8540806300c4a10838d10cd04e695c82f10eca18cc367942104b609b409c865705620a6c244896110cd04e64748391124d04ce1bb93aa800300043ce413180025702095c001101d02de00080b6802b000400a411f80021e5a08ec0010f25045e00087d0822700043cd4107a482250434d41059cce409a07bc5ff025900de3ae9061006d03963ab87488187092c78491e6815f4ecca0a40758dae1cca01bd159015e00dc03a947b1632519c5af80bb869a4e6c243885b237502be01b8e6d28f6033201bd46700ce02bc7368075017626d43ae8e9b0bfe457c3ba8c6122b22e9c1a680370ade187c3318a850d060aec1d940379cda31845d3834d136a1d7474d86011c3e457c3ba80372b3a07bc21b861f0fd6310c15d8e66806f39b44da875d1d36180470f806718fe457c3ba8c6125060d4486b83ed05620a9461d80e5006d02ee7368c6100ce0164055834d22b22e9a057d15f07f60fb4057806702c61d74122807509e249b486b82b704f6030c8ac80ba81cb00040b1806709a2135467c814b1f663ed47ee943113de07c47d440c39ae6333c2538d82817702ec1a68bfd177a129c60740bb80e2432473384f7250502be1f6875d27020fec0b180750eba019c278926d21ae0a9415b824504f602bc6ec8ce91ae60df4a39824f048e000472b8e591d3a39ec7418143028e134c267827d026502be72c8e9d0296135467c4075a4da457c0338ddd28f62e0c1f6869119fa129c706406780ce01d40578e152af6279a057c06700ea030c05d80090d4a02ec05740c380ce01d405d80090d4a019c03a80bb13be002205dc0bb040636da05dc16b144a2b0203ac0bb00ea35c45b240bb80ea02ec55d85f4817739b464a803d19fa0984704407580ea39b4061800901761b5c2c580e5136a318464781ff087632443b28a7d282223cc47e886300f605b409c86e10c2503962c586d724fa07fc0728d430c760dfc25f91d481cb1b5c2c5927d05b614640ff87812526173407b810506120392082c6d716c646142928ff102424fa207bc51922b22f3a05dce6d192a351c05d8ddc818701d47368d71192a351c4f3837f29da38343a891d50eda04844798833020e491203ac0f7084e3a1407b807518d2279a03ac0f7084e00240618e09157601d414440c39742030c01140f79cda53ac00480db1742008c3b2845528c61f0c8b8870102c203c657c8eb081b7325460994c71c11030e21394dd05ae518c1c684550db21f0c8b887011e0225fc07b40bb897e243a03ad4dd071a1e5416c82d700e9019e8ac806681670704422822c80eb2b440ce817680cf02cc03380f100ea36dc05d920308d205ea05dc0b3182a36241a68abd01e2030c705824b017633fc1be91ef299e1df441b8833086e110421f806d104623143d4885b06023cc406d95650dc21c1438c8e130c4a1abc30884768177161460a86e1090d01d603380f1018601d4a6380bb020a1b8408980831b01044e34f8f1b0226174401141138d3e1d941c68455053228dc35f833d0e9a4c2c08d8a58820b1614a6380230d560e2c6c08cf701db00043aa834d298e2aa4200912f0f4e3d5c3b6939d1cde090c1978441024223cc47e854d103e218c79881ef01d21f4440d82d5262e026441440bb9ace0d3400480830dc202ec3d384370f86008c36792fc81771d543a88cdd29ee36c2041c34d020a4e7203ac0c317de01d46068f1b04da096c12081130eda23cc41983a3024225bc076407580ce2f8407880bb0512044c3b688f911861d941c6845500ea269c3e186e1010622041ed9281022e056c9d286bf079d020e13b828f0c5e303a03ac00108aa0e343b28bef02261db447c87a906920d4406189e1049e0904605811d181e01d4252817b0bae27d40ce811f0dd204ac23181f503f21ee458c808307d63a1a095c6e10f2217c43898bf2823f1c542b78396823b1a4c2a5817a82271d4c5fe40bb85422a2c3d3939d086e1b8405d40f18166030c078811d022630547058d491b12092c1bf834d0c160ca4a398cff1c26143c036411d8166030c0788113023a531c6c0834d1b020a8416d8dfe823b30345e7811d0da20a243bb841b181d0476608862517fa1dc43a9833882273c6c1208113182a35246c4834d0652480c7094113848204740898bce823b04749018d21069a008c3b282a11516444a08ec2410227443492240f18166030c6db800917de359c695834d01e209041948db3021f170c082c2a1151503c6054800880cf030c05989db2402019a076c4bd0005019e0338e0b155e17d407680f12b1e2e02078ccf706fa1d547ab876d024223c441e91971bae052c8d184370f1a17c42e2859d113503b63a1874f0eca33dc1be897123a9019e033803d19fe0df460a824b158247bca398837106201b446292350ec61a4c0768e1304d6352422486f529fa1e643c5856d03ce29fc0e840ed8ec61c14566878b2afe1124730406780ce25bca638ac080cf23b437083e50eca368c0338c151a92092c1bf924528e620dc03688c5209211c2033c9e1298e09045e7806701cb1ddc60740c3816639b464b89b50186480464785f50079030e73680b3192e31c463080c3069a2e9c6348c8f051203947368c69191e03b4648941109be)) (q (ReplayFast.packedGroup 6 0x99c011877111e620cc922811711f21ea438e8a1329ae15e401f85ef181d00fe419881f06020e8c01f809c822f003413380230ee223f443188f3103e36146088d452a1244dc214838d26f1043e059800d04ce00c43b888fd10c623e43d48e6d18c205b45d395090196556c21b8c9101db1b84ab240db861a323a059c0b31cda3252059c00d0732036c1288267001a00c470880230ee223cc4638833073a491439d8d47085216ba018c00d1cda00c405980db1cda02cc64a82671b0e003407687710dee23cc6a3883302d503b605980311c120a2400640b3816600340188e6d04ce03b46308353174e082403f876d1aca1d9414440ed801a02cc13394c701da2f84369846f1a420a243bb841b1b0503b600680b3298e043c0a49615001a2f3c3bb80ed181d028628780a081db143c14440b3821e00340188e6d04ce3604647806701da350c0598c0d069a045c67b875508721e9a08bc76529ae078c6ff40ed9cda323c1338d810d560034200846f181a03b467b876503c6045a087c241001a00c4133810f026627846c04133801a00c489789e119ee1dc409988f3104221744199245073a350c1bd84290dee303489b93792a11043e120800d006239b41338c8f18c226d495b8c910c721b44087877111f207fc12b8265060e165a0ffc7a9191e153c5d3410f801a0a2467b912f191d00c67368267001a004c0878c6117c202a41208031225e333a087c0a9001a043c3b888f3106639b464a86cf0c6607fca10825e821f09c400686cf0c6607fca10801304fa02a4120825b1266043c5de87710eca23cc85e874c821f00341a6810e84fb004c7368ba70ee223cc47c881f0f5209441624271801a004c73687550152090413885c3225e2e9a138c00d015209048978c9484cf001c006425f8482040612d810084a30904054419988520e34228841913ea0b8c0cc80d4846b0fdc101415f8b024ed2006c2511cda325c6a4837f001a38546b891590dae382c60a9155049636249228837106220cc45b88c5246a216c9b7806d0ec608d41358e12801b00348ac8c14816702cc142400d84be382c0068e031cda325c6a4837f02be569c6c4818b1c25097e0068e031a9239b464b80671582004c26186db2402071460a865b1b120904a86960b248900366a48e6d192e2b048ac8491182a00341338e1504e2130c36d9201038a196c2a28d890482097c1a68cff0652240c70942719a9239b48ac8c15192e0dfc705877d2b4e01b42888e1284cf39b48ac8c151bbe325c5608d710dae382c8aa824b1b12491441b8831116e20f49b7910f00da33fc9e3941503b60baa130c3bf00d9097e1a6843929423b34a6784651c260b24705885f29aa0eda128c91729d6382a05ac3eb0eca269c05a88f71d360e3c2ff83d301a909362bd8cf68397375c28c8bfc822f019c3b888fd10c623e43d483b5227a556c79895092a1a15342bc832f03961114552811684132e9c28c8c8e834b23dc320802f003a1b4410480b5083e24240d280d4846b2a643b186d1210e0cec421422f9c2e146460c422d8ad61c92112c1431fed08164d382c7022a0a4431a41498ee223cc47e886311f21ea441988b30291080e417933e801315ec004406582c601920ffc26d110d07d604a809725a107c61c991ca83d711bc0d841e78da21c1c33941e597a635641a68d2483c7001c1ef807f0eda531c6b28d8083b729f44d383df03f616620e8c6d10df2163c34d859306ea147a0e7d197107a0df4a29814b078619842e341b1800e008a0d5c6230c5638c20d4ccf5181256fc6f841a585c20cc209cce1d02e20e8402c409f9ab6092c62d403d8ace00e2003c57b1cda04e401e809f000e06a409081a48353456404f842f031645540bd85bb0a72179a0d2d48b1eae52720d0c78d0ada1e2a04fc2151dee10bc04f80bd089e08143008c8d0dca1e3c90c92f6811b085477b8425034617fc046409f842a001c0d0809f0f1e17fc0d1409f9dee113422482cb013e47c40538a9e8343085421781a11dee0b2c8f885ff0f0e1a3c06a41398ee223e43d488ed0dc2112c217800715ba0f942ca929d08fa4ce409c83450e2e17b455d41a1866e29c20b7d253278e239c3b185910596180453640399cda297c292400780725104736842f000e4f9c2ca803d095a1dac4798833034207bc8e281210d2e446c61f816f1905068621793e70b2a0684302860315ce57348ac81a10c06130401c818b23da1e14736842f27ce165401e9441095a1dac47988330c0a2b9c27291c5014e048432c40078342001c4d641a3885e573423f899f113106868aa85a7157e17920cfc4b70a7906761d3805883271d9422e81eb0f190626394871f099505de302917082d749148bb82410167048405940bba2b2199c0c48df502d637ac60181771af2531c05d806c8313561c0b58deb180601b473694c7190905ae601950500da05ac3334177a8ce199c03681771bd600f43b888f327362b74601417780da39b4642816b142e300a0b5c26119de1dc4479883305e22a5c0b5839d248a0e8c1bd8d3d024212d40c98031050105ae54b824103b90016141800482c32eec9578ba482a301647128c1f065205c20a3c0cf01a611343819568828b557490540e9839615340748445022f214c08b413992ea1464564411b8db65452018c2410266208417881390592) (q (ReplayFast.packedGroup 6 0xac04a8019105a12a413a905480c71b7c3bf8ab31326018c2ca8bea80c71b7c3688ab30d2601b41da84f12c121d5c1f08c1f1cda2ecc36d81ab096e018ca608555008e2f6c8db885b0fd22162031c6d10dbe0f840bd84370dbe1b445598c2f13261b5c36d8c271cda2ecc25b8bdb06fe1d940d087cf0f864fec78882410d15015e63695a706fe155469340358db61b441f080cb11b200d4029c5ed23a2003201ace1d27360162005c7430e9616ac005806329960a9c87d400b8b5201bc3a587470e8612dc01280530b02162401a921f051e19e4401865f07ca266c10e8a3710725544005403580a616042d385890c0e16a403780350b561d0c25b8025027a3fdc0bd955128160874005841305620a9402b880280a700d42d585a90e961d0c25b80250a26214434992d9045a014cabc849f052e0f8406380d3050e42e42fa84cd100501be25b80810b1a45142184035896e1b4411b84b7004a1d1c0fa80351506035414382e10686200a031c74b0e8e1d0c25b83eb004a0f94157807d01020ad415188030632015c01a81f513361bba02bc4b707c208740bd955123da002c3454025804a1bc201fc5ed0b5900062bd8000806f04d4011d1ad15da083ca60827f27a20e543a3852f00ae14d40de86c90d66186417282d080030a2400380011aee001c0008cd30eaa002401b8d8b0ede23e443e8023007e2d8409a85ed001a4d4425283271b2224045808d94807f1da40b183ff00dd00de003800119a639b4632837d00460f7c247800d1aee2d840a580371b2252e428640378b3e1d540e791ce8003001c73680230012000401b835319da12b4011848f168658545e08c3f228e23c48cb88f9118621f4479883307be00342cf89f3004633045fc911b06fe287c4a782430246028468584d5239218b42e385f90226047c92681671012569482984ff0f3e0d2c098866a806f39b40008c3f0012340401b8bc129b2343c01f81d9198100fe0048007004639b40008c3f006e10046808bc129b2343c20888cf0d9a27e43b88ff111fa048443185b9039a14bc5fd803f068a149c5b1403f8df21194829843703de1e3c2bf81ba806f07ac15c8cc08003001c01186ab00121d5401b8001007e10e43b78a750bd2431c47988f111fa018c0e48847107a218c20395d308ca042c18f8229064a039c40b8819029a483c3f9819500fe058c0a980b709a2237a03fd159122900fe00080370eaa001c3b48e6d0ede23cc419803f024204bc09a91a902ba0ffc6419571019900fe3aa876f11fa218c4798833007e2f4c1f18c52807f07ac31488a8800300dc3aa800700460bc401f81350ede23cc42380012142076446784110b6614bc03f8171010717b414e800c80ff10e48639065080d00060038e6d006e00fc0b1802300121d543b788f90f5223c441e88fd10c60bc400085ed063a0032000cde100b22b0c70d837d2a1244f4798814f087e15cc2bc8000807f00dc3aa8e6d0ede23cc47e884710c600fc0668b871eae44bc0908a4101f218a401840678df21e22032d3c114e500fe3aa80070ed239b401b876f11fa218c479884707fe00fcab88c831bc244bcad88a411bde51ac69d403f954e019201bce6d091e00dc64180cd0d4200fc62940378eaa001c0118353091e1dbc478883d07be00341be8037163a30042cf91a3039e10dc2868c20806f001c011848f225e1d543b788fd10c623cc42388f107be00345208037007e34ec050859f039e355201fc00705a500deb0a80f8806317b4006c03128f60032018c00d006e00c4126803f00fe003401b80671bae003401b915f21ae129c702407f801a00dc2bd8b80807f257434e800c8063503c006c00d007e00c46b8807f19ee1dc447e886311e6231c423876514fa099c6c09159181a2abc7368c8f01061b5c97e807b1a86381c166862b25623e3c358407f801a4564736826700fe2f84a638c60813b23cc3b8407f801a00fc01891591ae239b403f8209187626d404dc9a710c2122c2ff86d703b61d9428f407f810600343a8876d11fa218c01f803122b235c4a63896f177a01fc53e876500f5020e018800d22b239b40418055181e531c6484083807e00c400691591ae239b41338c8f1b0233dc6068e050ee2210c47988fd086e1154419884710c6119482e8d42807f00341da82890062003413383b500464d9c214875522b235c47368c8f1b0230346a1837f225e10e43d691d504921ebcad281650206049a018c03f0026020c01f800d00621dc447988c7116639b40b680db0136323a041c03f001a099c018877111e6231c45980831b0236146b9875303ed020e00680a9007e00c43b888fd10c623e43d488f3106622cc04e800d015200c401f8067086a099c011877111f2230c0598dd7001e381415c80831a8502ce006803f0ee223f443188f90f5223cc41988b30c29020e22a808281530034018803f0ee223cc4638e111c123774a1d81591c45027630a8e0681070a3c3b3838d0b7d004692291770482004201fc0310166043c01f808300ff3044006877111e622cc606940d094a189441988f1238200845e78a1f0ea601fc0e54083801a099c3b888fd10c623e43d494c71b02381ca8480cb010610dc0768e04807f043c0598031001a099c3b888f31066094403380a9007e09b404e834d1492040204ec0a904da25bc080403f801a) (ReplayFast.packedGroup 6 0xa9419082b700c604a2054d2fd24aa1d7497e8041042615740f7915f24da519c15882b7010e435c83095050bfe04b48ac80a9122e58545b08b8d17222c741b78b8e815300248af89170a723bc4052cc211802129c5e04081874a2c72031c22100120ecc1c182f9074a0f62020d46722be021c73695050c3e14d493682b705620f7c3ae85910b06186c300812d061e14cc3c08ad30a4e15bc00490d724e64184252800d0c124bf40548f2d0242010421b80631de202041d58837116e230c0528779180a036461440a5a81a3094610800f180102060b68bab17622eb437189a080c704a407c869706fe20c402b92351ec253d45c740418fd61b84736950524da457c15b82b1061e1d7483082bb21ae04840d781d50082020420181290d2e03e441b837f116e1ea402b84f3014a1c6c5c840418fd61b84936915f28ce39b415b82b1061e021c00482bb054a435c3ae90612a0a0104094806306fe03e2020c16902e604147788201203a01041d840a9a4da457ca338e6d056e0ac4187861b15a6180404380090576435ca8286090d8e4b443c389090e8e16d409080a91de2020462684d5130502a606f812880af2c5c58e8b1f1622167c02b408182d2041477882012079018e0048129073e20dc3d4871516462df45c880e5172d015e3ad850480a741d41b24039807239b462f857b1aee014c34880bb22b22f7cadf940f1999014e93680399afa014c6bb87690071014e3b888f3106629147368c5f03ba09041d184c30242071401ec4b5040500e612c8d7d007235ec3b8862511e622cc463939b281a4fac0e98bde807335f4a63835317bd00d61ef800c801755ec00540198bda0162005c2db096e16ec00584b72982006436891550f4a4744006803507fe015c7e34035806a04fc09091d1001a002c1448473095a1dbc02988f28033002c8e8803500c600cc25b94c11fee06c42d98743003200e40dc81b3035a029c3e7874b0e8e011c01587a5001a020429b803d015202b42408a33062e2eba056c2a917e102a624295eb05560a7c11f403d87fe00f402bc057008d020600591d1006a018c01984b7298206c42d98743003200e40d980470f4a455429d83ff2bd6141c87d403d8baa3e6a01cc531007245a401e915501a6034465240198e8600cc015803523a2002c25b91090032067c8b4803d0f1100663bf8743006a47442c6858100321f2c2de8a910f11018e25b806310f20b1a031c13d096e530401a800b0efe0b1c01689ed0d29015e2f6826880a717b441985ac806b155421484b707c24d5c2c48459025e0e5c0d681f0804b06a464540198f023a8429b813b1fc9002e25b94c1006a0f8425b801900161dc447988471066014c43c8e6d00b200fc2d6819d02e2048412093510b724fa40e087430e8e1d2c88480ad00060a1c11f815523da033c01283da807f0e340bd80b10eca03241124035806a16042c684b7003221e40cc8e6d096e0fa4006800b006a16243b888f31066229401f4035896e006443c8237120639b425b801910f217d42bb853b0a3a08dc0cc80632be6148402b80350132480c005877111e620cc40f88f10102016444285ad033a08bc0b891c10242090450f85b9000618843118743050e305c6c586ef0592123498b86131c35020625b91830061018e00c83ac80af1d2c26e8a06806b006420d400b896e006443c80352982057c03193570b122a042d982c708a606cc3a1800b050e0f0430c8057022207b49534063806a12dc1f4800d1566006443c815f046e06649019357058e048433f841b00da39b42f68139183d015e54284b709de142414b4035896e47445428ff715660f848e8800d1cda00d42bd85ed2962389460f8059067e05c201ac4b727ea0f840bd4019a3a21b4455983e100321b6ca5880190da22acc0068e6d0dbe0f8436b83f10bda307c02c8ad90aaa092c2fa8151069a363a00cc0190db61b441f086d7096e1dc447c87a9006a1d9c147806300ae146404093510b7200343a385ed0cee386c5308d8a81031b441f080570a3239b43b888f310661b6c09091d100ff0034a4e85ed22ee15540b840578dbe1b441f08e6d006a1dc447888f300321b6c25b805723a201f600685ed0aaa016460b8bff02e21894475406380320f9487d40579312308c2fa8c1b051e1dc447e886311f61eac7368be902f217b4120800d05164d44590812103f255541f98174806b1b7c36883e11cda1b6c01a800700ad00d636886df07c21b5c36d8ab31cda12dc00380348033006400380190dae1b7c36883e10d262acc73686db096e00d402bc05702da30a4611877702f62f5a02bc6db0dbe1b4436b83e10ee223c447988c70efe12dc02b80bb18422eb43a986250fd217dc5ea40578ee223c447984b70ea218ac02b8c251756392c3f482c9146e2f4a02bc05300b230743bb86fb02e100d63b888f111e6146431d80351b2231946c9862b0fd205ec69240358a3218ec3b888fd10c623e43d488f111e600d402b822f1f5638aa02bc62b019612543f485551ab100d628c877111fa218c47c87a91c5e3eac70c40198d261b7c36883e10dae1b6c5598e6d00da018c00c805700de05ec01a406f80de05b41df849480df0dfc037877d1c6101be1bf83bf2b4e38ca01ac6d70da2358401a8d6280af365c02b8d9e80331b4436f86db156639b41f285f50de6)))) (q (q (ReplayFast.packedGroup 6 0x15ec0058001001239b443c808f0a8a530402780e5003e02ec3a1874b0b4e039c8848e4d07820ac41ea40e7801602a400040bb9cda15ec072801f001621e400090f10ff2281c11980ba81cb21e451f832c811f09043b888f3106639b4998800d011e0062044c4290111037e1da877111f223f43d488632ab644f47989509065e03a206dc6cd0aa103660bd8bd281ab265c0bb80d4814726e4233818f03de028a064c5412256150a063c18105b20b1a05dc7650e9902de53e876509c101f62c88902805b4564003802c80ab1794006402d9cda01f402a802d05121dc4a6388f911fa01243d488630103556c7c7950880fb01f4144877111e6231c459802d00aa146448b8e6d0092269462480810c8e1294054809d02da57e463340a98da215f2040c6250c4605b42b28c6680fb531c02ac28900aa01f4736802d02f209043b888f90f52230c47988b311e20f7c00689170016002404080a9013a031c05b80c90ea21ddc6438048816f1dc44788c29175a02ec31280a0815339b401682e9131225343128c4d01431d4c505409da78e3efc4d383df05d6257c16580a88103002c00487650f9e25645ec8bcd17ae003ca068bd5094a0a3c345407d80aa00b43228769122e0284040807d179a02b45ea40818ed2245c322802d1cda02845d280ad175901f63b888f3106623c44d3876507be00348bb8777024202ec4c187530b3e240c50f8213014e18840dd90512a5a1d3202ac91700aa05c42f6800d063a245c0b887710bda00342d388f311660db45eb405585121d943b888f3116639b402a800d0b4e0c7403e81211fe21ab203ec5a727ce4d449f48a8d094a281c052864680ab17b4144877111e620cc45988f11cda245c02c819d0eee30642878c1b0102189425287e90ea62ffa016c0b7013a22cc02a93e7012200b47db86d722121464252940d131101561448a7d016e027445989170c8a026c28c80550bf62f5ca0685ed094a032c0064055816e0a2404e809b0a32015453e8e6d0ee223c44598645018e1294064807d01974b0c2d39351033606e43e240c98d8a05b2063d40d29a502de14489170df229f43e181e708ba07ea059cfb7013502363b888f3106639b49fb85ac81131e04a6e84550c4e170435d87c28103092ca068c1a80e7305c6c58d651c35006e7368ca90036356cb0a808100e60224214817b016628f4688837d1b2e309c0468e33069a011c5788df10232052c7de80c7086e02dc3a187450ec643c420c800b0b820c0c15e40c7a362468a05bc78b193a310c30f40b387fe1d941c684550289023600d946b1ab5020600d93131ab5006e8ac8081080201cc6f8808d0036028403680ad80161b442b1851b0011006e0468e33010237c461384010036022402380731b2e2bc471884c91a22269c13093c705d6164410980a9814e509c57a408d810237c46138089008e01cc6cb8af1011a38c4264809b1a21023604084010df24d9c2c7869b040e0d8464681e703f502262478081803652c2039c42f24321e04044808d00e608541c486170c022bd2039c0892961006e056801b1ab602246cb8073015210e48b88d1080e74564056801b1ab602246cb80730b962bc461380b71c6213a405992c3010102de578829c816701cc00d8d5b184e02b40448d970b962bc471884e9016602067198081069a169c2d990f11d9a55542588d1117260984503921c8167309c0448d970036356c7368ca91c621dfc30286031be22bc40e680f100da13b400481ab09aa02cc21c8d1127ee0c8a059d105015b39b4654801b1ab62bc421b9159053a13a49fb88ae8153006c6ad8e6d19521c9c0c793f70cdd022673680a922b20222054c60900e5022604481fd1ab5022657880890b4e43c411c8226811338740058009296638cc20085a7085e32a4578829d033607cc5738e3109d202241088c93014e10dc0e18121115d0226578808900da04946f8408da8ca1554578844908464864054864d011902a62248c7d278e082c30081a2814b188448c40a3830606ea040c00d010239b4654408190b620cc6ad93f722ed00fe213876529ba0b6436f8e73071a02c401f8143098a2872031c5ed1bc10106020947b014a028c936915f22b21d74031957b0012418434883ed056e02cc0438081015203cc056408198562f1c60384a71645018e052926d016e49b4059915928ce1c442c8820d0b120024a3d926d22be503ca8290d7054a02b4040806312a6260c253896880c7164403180a30d1502068ac8e6d01020332031c75d012a018a056c0a50436028c3ae80a9015a0244031c06302ad02de04380b3aaf61a4413d40ad815a28bc179906e815b02b427a8a2f05e641ca056ce7705e63a02054c21b015239dc17c8e448153379427a89bf20e5029693682bb22bd028e8af82b124d9021e2f9850b0011018e30080f680bb1d74736827b2c06028a020d15f07da0ff402094670eba02a42a383df0aba20542ff8213025a01743c0927d0fb2509c0da853f121217742da405da4da457ca338e6d05620adc18c8041010e435c939875d0152151c1ef855d102a17fc109812d0576002419582a506424184a8284a5001a1b4429c84b90636018c77880a507660e0c16788ef1f920d54311949700ba22c42539235117a05845e68c051cbe17648484063a4da457ca338e6d05620aec04380090656) (q (ReplayFast.packedGroup 6 0x31945d5801f01660122001c00b0022003c20080290002008c0678003058e16d4017804a8053002c00083eb026a471413f81868047002c00080030022269c08a4003801e004400184c50af6002c3b888fd10c623cc41980071cda00b40158095012202e40628a53138625f432e8fb7138a0de4042917712762bac43b8e3c801f15ec0058001005a003c04a8a371451003e0078003096213140058001140e008c0cb828708520044014800b000202d49094023802215ec0058001000e00b45e98d251446037c0598d58802300a40078003096213142bd800b00020024003802d00760044178817b007e17b400693e7140e246431080231a4a53646ac86d70af600b49f3800b000200243028603039a34ec57c8d5500c620aa011c029004600442bd802d001600043b8803f0bda003400184c509624f9c50389190c42169c004803b0be223c48cb88f3118e211c73682cd0d6a14542f58217031e178c986840b19461cf48e48c82807f008c3b888f3000e15ec0168011001e0bc40bd8029108e39b456480590bf64a841bf8073011a1b5c0e6800d009a385a008c0070af600b4007800b000239b40088d8b00b2305c15c803f069d00462bd877111e6211c41980071cda00b4029804318ca00445f2404380a6002c00480230af600b4014800f000612c426280010ee223e446188f3108e20cc1da8e6d22b225f45d58977140e49141bf8ff100d2011403286d7039a30843a8862b1f5a1674084874d0c86087c12987fd23fe047402184cf0cd101962bd802d00a6002c0048e6d22b22eac7f88121007617c43b888fd10c623ec45588f3108e30942f683e70542003423180a280a7003c2bd802d22b20362011c0070af600b40078003096213147368d9302da2b940118c230572355c50e8257018d008e00580090af600b40078e1915ca39b40b680071b2600ec2f8800309621294000877111fa218c479884705e253640bd8e2f1aae1b5c7f88121039a4b0c53e94831c521d44029800d0c0a028c3018ded037e10dc01140538af6003c01685ed1c3101362e98fac807700ec026800c807700ec014800f000613142bd877111e6211c736802d0b4e246c3938053031e08c4035893680c71b84265404d807615ec01680628077001c2bd802d0052000c25884c5001600043b888f3108e20cc01d805f009a292c00680190bda01940088072809b00ec00184c50c4218f4029804d00cb15ec016800f00160004698803f02f500667368018809b00342bd802d0ee223c473680a1293900ee016857b0076385c018800b0002000c26284b1005a15ec56f8a07001e38a47368ca300521dc447988470b4e246c39389291aaa063c03592a1184100ee005800324e600242bd8029001e12c426284a500021dc447c887d0ed244d426a856f22461aa436b927d140e4b0c96f91710f12265c37080a710560294a13402980161d94000402380021dc4478919711f2230c43e83b5001244d426a91c90ade3bf427e85c9021a168413b807102820f44158832b087a00ec095400f801600043b2800300160004007874703ea00a403e85b100461d1c0fa85ab001600048ce804b82b60812014c00b0002003c3a58003098a1d1c0fa85ab01d60a1c33f86d1005251ac37c80b714fa064c3398af88053003c00580010e96000c262874703ea16ac07582870cfe16c401484290a22002c0008003001e15ec01687690d52281493991230e9613143a381f50b5603ac33f85a7001a16c414380290852064c0ad880308b6079c30391310a02018a014c00b0af6169c2d586d10002001c3b4841b0d522814071862701dd003e1a9800b00021e0c00184c50af639b44e2800f058d007e00580010ee223f443188f90f520202007c6d10af61dc447c87a9000e00b404a80290122294c4be927d066215bc621913d05ee1c7c5754003803e002c00080030b661d0c2d3800d001e012ca49804d295a24cc143942f292614ec8ec800b000216cca568933050e002c2d985a70e961d0c00092fd1f1a1f3c0c98fa10cd90136003857b005a1dc436b85ed00e5012e00185b30b4e16ac2bd802d003e1dc447988331cda012c3bf8537217201e4090807e8097002c2d985a90b4e1d0c000878100964424026845d257e43ca026c7810852002c00087690b66169c2d4804b22121504287855b001e1d1c3a1857b000e181c033878d092e03fc26d86a90581012e0dc85ba801f10d436f80b1063215dc527836909b1000e00f80030dbe02c418c857710f20d642c1895f01f60322001d4c100160004004804d001e1b5c2c78b7b16724b0c2a294ad009606e40db916b000608ac2dc8107248200bc143838f0e862652007c04d0af6002c01694c100021dc447888f31cda003c0248aa101520224717809d1ab21fa43158e2a801f15ec016800b298200040328c01011215ec016804d001600043b888f911860024054809d1846003c61040658af6001c016804d001600043b8800900ca1d94054809d1aca364401c954b1b25019600594c101120002027c5a7001901362bd877111f21ea4003802d2926294c4be8fb70ade44f4575401f9cda15ec02786df003e002c00094c1009a023c3b28064809b53040058009055e012c15985bb0cfa0132047c00b0002023c1478dd5056207a2047c74b0e861b5c2bd800b00121da435483d4809f) (ReplayFast.packedGroup 6 0xd7c1b9946722aa3bdc36d86d10142226416585ff0c3a11d413c847b15961d0c028800b058503260908adb0b7501560278054801313ec00440c789ee0022062c575001102ee26a8008801b17ac00640b78a46003205ac605001901de33880768167034c0f3405180160142058c041038d028600b864c811f01042aa407b8ece2c2a024c7630ac100c601882f100b202240414031892a01a402c800700621b84371806d0ec60124476878b00ce10dc1c094f5109222d42f69201001a035c000404980d6125400380310dc601b4178808f00d201642f6800b001a002402480a12a1900c6178808f000e1254034805900f601ac2f6800d2ab600c4050c8d91e8e019a03dc0592402002c00080091efa56b2018c00700d2005c24a806b0b4e0efc018806c80bf4bac03640498b4e00c62f18089058d005e00b801b8d46006673680a1002e006402f806d28d6006c8ac857b00024b0c53e87650092016403480890022062401884a5292e22c445d85ed117a218c006807b0b4e09bc0034031802e51ac00d8e6d0112028402c8a7d019600c2024d2c30dae005ca35801b22b215ec000805f00da39b4024808b0496062402280b1024206e48bb8543106e12943fb40b1a2b215ec02480a10002092c03185ed00eb471400640499cda005c02f806d28d6006c2bd80a10032000496186d714fa1d949b788bb10c620ec922819d007617b40c4807b001a001c06585a70162129452d83750a2a202c3974019a8d64564ac3801900e239b4035805f00da014c2bd836b0001006600b80a1125a063400d876514fa15ec22588ed10e65804057872106c5005ea35801711ba01d4006946b01421944050946b002e1d9405980070af600048ac801900ea003402485ed00c5006603a8019001902cea3580172142036a03ad46b002e1d94af893e7016202f457c946b002e4f9c05880bd14fa01d2058c7652be229f406a40af9cda001c000804d0076012404440ab84aa002200bd587002d02063ab927e80371a8c00bc01b000e45642e791590036001c85086f90d9a028400b83732496051c49784e10a4e4d8a00bd1590036001c02f8ba103c21be4366808105fa1cbc24980168103456400d8007119e149c8ac801b08ae001a00cc0a10031006ea59801a8093092c92288371062231491a802786fe09aa00dd159014202bc2bd80010162009c0168afd094a01242f6801a804f02bc058857b0002456402f806d0c560284388802700c601342f6800d00461b5c00587810446169c0cd80090b662be425280aa804f00040138081000218ac059800d277a009c12582cd06fe208442488c913960bec13994f52b5a097406e81910886209a059c24b06fe169ca2f8849119209cc2db825c804f244c01340b19cda15ec00080af22b2017c03686ab014201640338011011e01ac89d8849109622d446285ed04ba4b0c00685150b0e5462057d1591cda017c0368069008a02bc2bd8000815f00fc31580c2815721fc32340a786fe0df401f40a5a3ce00fa02fc843015e4654052833506e651ac02f845e814b1b5c37f928e81430f7c05086f90d9a163c05287410d861f7428e81fb0c0232340ef878e814b42844b581d081471d6c45640a1a586506c0db813680374cc400640018002006a012c0010049027e000809e813700042ab40478002011a04ac0010751024600081d680db0004036408f80024c8a046c0011f61022e000882c811300044ec408580022632040c00114c901fe0008a6a80fb00046fe40798002350203bc0011bd101ce0008c8a80e30004693406f80023682035c00118d901a60008c5a80cf00046234065800230c2031c001183d014e0008bea809b00044c9404b8002389a024c0011a1101160008bda808700046b1403f8002332201dc001147500b60008bc88053000468e402380023022008c0011765003e000802129d6006a003c001005a00440118d9f1cda05b40018007001e00a468d801b185e092c8f786d7106e0e1c045402d800200440118d9f000639b40b68e39005230bc003800f1a360384a67801a805300040118d9f00063584736816d000e08f468d40238002004471280031ac239b40b6920122b2006c617824b248a20dc2f688b7001a24fc32740118002008c00892011b3d004600080231ae238e48ac8c2f1cda05b40018d6108c20d340088d1b01c2182c232824110b620cc34640238002456461780031ac239b40b6801b04964914418883b107a00a4011820f042600b402340238002008c2c786d725860f7c5849241191a17fc2cc8ceb0a3e06e4236402d80020f7c0068e6d02da35841bf8b091bf6167c887873f1a360bac03640298002008c4ff8d9e804700040018e6d02da4564617801b04960f7c71c80231b3e45541c4861700ed008e0008e6d02da000c6b0834d0c16001c68d401f87be029c57a40118006001e00087651612001c00780131ae230bc71c834d0016027436d84c312ba01b44d581c50cb614a415682b1217d003e0008e250bda35c40068e390b4e002c009934b001230bc09a834d0156011a003c0011ac2001c71285ed001a00042d3801b1cda05b48ac85b3185e129412582de800f00046b08e6d1612456404e809b185e01bc0364003800210a49518917003500068ac8011001e002c000857b0ee223cc41980071cda00b4001812122ee))) (q (ReplayFast.packedGroup 6 0x8400d801d004a0c64013800d019e034402980650e1e1aac008800f003e092c0b98688803f015c42a8121073e500c41b8831109222dc41e8647292e1cd45ea8029245e2f0a007c00b002e005400e801b00420c6400680530082033c03280d10e1e00443708025004e00ec122801f2236048442a800e803f20c441e85ed00ee012c6804011816a0152006c025002e0104005801b00420c64013801d0032000c043803b002a0914003804f003e01d41638121001a001411d802b073e20dc4188833116e23143d4883d10b600f401f802d002200d460b805f018a410a01ad5f900723862008c011172200d48878d0e80730314af48fab007100b600b80251c2e38ac6108fab005900fea069497009100f607c810500da50342f0402786fa0dfc83e82631982009c5da80c5292900ae36880b712c9000e0208017004a00ec879867b00a21b44001402185620082006c1a70b6200ac006852d295500ae010804702fa00f4055803f02fe0104012806900a600ac2aa8062807b00840bf80fd00d100ce0199042805f1c2c2b4804480570094033804280130024add9496803b0aec010400580d6001200dc2b700410016011804100ba50a400d80bd017e0014017802b003a00ec00391590079000e01d80070f0201d40d78002806739ac063903c800b030401984e70009017607e80f5018202f405f8033005e00ac00e84e7000a02ac00d803b004a01048ac8555000e00f6028804f0da20fd405b8e5a800b00f400294ba802300dc6798b7d1a7e0afc6f340078022001a000c05d000101b600881e480d7023c000406980020044058406580220ef4000406180220182031c01114cd017e008891480a71574000405180221f32026c011100d012e0088d06808f435c0004045a41a0002021cf3900010106a078000807f1dcc000403d8ebe000201dc75d000100e60088d92806f004401c403580223652018c01118d500b60088d90805300445f34027802232da012c0410001008e93680008043457c0004019a4e6127200ad47b0001004e000875d14190046a338000801f17b45c48b790176167c5c386230101001e40a806706260c12002c6910001000e02788d50019000600180130001000e7368001000a003c01c806b00160064037800300e20dfc0088007211a01b43ab80bb0dc618ac5d1801480230014007807f0002130c0e28010803f024c00f400f801e0056000804f14ad00460018234801f000c000800f007601140348017098622e402181c50482004441b83a3024200f2008c34d0002208c3d48301227a02642b7811a801f17b40008017001e22e41209245106e20c441188c3118a1ea441e8011004201f400a804a804300041a682c505f6001a00ac48f008e20f400088b904820dfc00b859f221e0054014805f058a001a00ac0010db6130c2a294e305d602a40368f6d000d004600094e309861b6c00580170046018c2478545008e443c01682eb015201b4003862b0eae02ec04d866480034564000801100da188c00b800b1cda0014001800f004202ec3ab801500e2010c022809f069a030c4e784d7007e22ec37088630bf90056001800f002e00440368e6d000200540468340802b000c007837f002201b4000801700421d5c00580bb0c460dac0429473048e093c0128007013649fc332859f0b46168445f88c1002a22cc46388db1112145ca4b40258002005c0028003002201b400780210eae002c1b5804d06fe02ec31186a90da2158c8758025006a00dc2cf83ff23ea12940544025809a020c031402180f20dac01140118006005c7368001000a004401c807300f201f48ac851100461b2c0034011a2b2000c0008511001e001c0088021008a018c2f6804f0b661294a0688bb107645dc0908074804339b400b803127d622ec4598863107623640029245033a01c47d58042802300040018511000e18940078763006a123c2cf8047015e027405395a7000a014c02280a30059003e00b8e6d00a201a2002c02522b2062c8468001004200047369159001600943b18017001e022c00280310046018c03291550bea00b403d8047048a17b40a58fdd009e14cc2d9400f9cda00040c5800722b24fac45d883b001e00449228044801f062c003800127d622ec41d88b11cda003c01d80690bea0292007c8bd246a062c0038e6d22b200943b18017004e003a012c01700da39b40059159150a15ec86784eb0d520f9489180bb004901ee1fc818480ab02dc02a40519cda003e00780510001017e01682cd226e090417895f900be0252004c0bb0011003e00b8e6d001d019e0d0830480cb019406280628063005c125803080933d84614400f8c8a12540088401011200c40248007000a01ac1a683bf00da0274a508066800b00140b7800e809301cc00586d107ee02cc2738049015a01b2028c01108020224039805107ee18cc101405180161254003908d00da1d5c05d80912bf218aca2c401f812e0032002c06d0002188c736800f07f20864662801f011200d4a87800500e601a403385530b3e02ec1c0927f034a024200fc00100da003c3eb8cc5003e092c736808b04320fe431180352a1e001401180a70aa6167c05d927f034a026a00fc0c92535003e0c5838900a2519c3f0818b001e10940f6842f042a007c2ff84c080a301441b893c7098248a403d834680a3) (q (ReplayFast.packedGroup 2 0x140348007010e1294023803300c201340fc803700620314004400180020062003c017004a004c2cd40058082009401d80bd000e013c2d9803b1cda010405c8ac5001a016c0028a1c801b00ec0208025017a001c03a4001805e0002001c0470046002c00c801d0006021c25280410076002c00b8015048a) (ReplayFast.packedGroup 0 0x35857b0016000400e8022800339b400a80010006009402c80cd002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37509 : (runProg 6 (evenMask 217) (s37509,get4 s37509 0) p37509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h64 h78 h84 h102 h106 h107 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37509 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z7338,(R u1 Z4 1)⟩,⟨(R Z782 u14 14),Z4354,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1447,(R Z5279 u107 107),Z1447,Z1447⟩,⟨(R u127 Z2437 127),Z5820,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3661,(R Z7568 u28 28),(R u84 Z186 84)⟩,⟨(R Z940 u20 20),Z4498,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1656 u128 128),(R Z5383 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2693,(R (R Z6825 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z386,Z3868,(R (R Z7768 u28 28) u52 52),Z386⟩,⟨(R (R Z1102 u30 30) u54 54),Z4710,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5488,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u127 Z2859 127),(R (R Z6978 u44 44) u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z586,Z4235,Z586,Z586⟩,⟨(R u57 Z1248 57),Z4877,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u102 Z2057 102),Z5626,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),Z7152,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3530,Z7428,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4396,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1499 u125 125),Z5298,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z5845,Z2507,Z2507⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3739,Z7634,(R (R Z271 u14 14) u38 38)⟩,⟨(R u84 Z1003 84),(R Z4612 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1703 65),Z5401,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2709,(R (R Z6870 u44 44) u108 108),Z2709,Z2709⟩⟩,⟨⟨Z440,Z3986,(R (R Z7827 u44 44) u108 108),Z440⟩,⟨(R u7 Z1137 7),Z4780,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1903 102),Z5513,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2911,(R (R Z7023 u44 44) u108 108),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z635 78),Z4262,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5195,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2097 57),Z5650,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3325,(R Z7192 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7474,(R u1 Z41 1)⟩,⟨Z864,(R Z4434 u107 107),Z864,Z864⟩,⟨Z1559,Z5322,Z1559,Z1559⟩,⟨(R u121 Z2551 121),Z6720,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3787,(R Z7692 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z1019 84),Z4644,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1754,Z5425,Z1754,Z1754⟩,⟨Z2761,Z6910,Z2761,Z2761⟩⟩,⟨⟨Z493,Z4038,Z493,Z493⟩,⟨(R u71 Z1174 71),Z4801,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5557 u107 107),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2955 121),Z7081,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4291,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1364 u28 28),Z5216,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2209,Z5691,Z2209,Z2209⟩,⟨Z3375,(R Z7250 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3618,(R Z7512 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z4458,Z899,Z899⟩,⟨Z1606,Z5344,Z1606,Z1606⟩,⟨Z2629,(R (R Z6775 u44 44) u108 108),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z339 7),Z3831,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u7 Z339 7)⟩,⟨Z1062,Z4678,Z1062,Z1062⟩,⟨Z1791,Z5449,Z1791,Z1791⟩,⟨Z2825,(R (R Z6942 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R Z545 u107 107),Z4207,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1215 84),Z4832,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2013 71),Z5582,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),Z7120,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4318,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1423,Z5239,Z1423,Z1423⟩,⟨Z2336,(R Z5796 u107 107),Z2336,Z2336⟩,⟨Z3425,(R (R Z7287 u44 44) u108 108),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7347,(R u1 Z12 1)⟩,⟨Z791,Z4359,Z791,Z791⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5283 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z5825,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3670,(R Z7592 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z947 84),Z4508,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u1 Z1666 1),(R Z5387 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2697,(R Z6840 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z396 1),Z3907,(R (R (R Z7792 u44 44) u52 52) u108 108),(R u1 Z396 1)⟩,⟨Z1116,Z4716,Z1116,Z1116⟩,⟨(R Z1865 u108 108),Z5492,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 Z2866 127),Z6983,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z596 u108 108),Z4240,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u121 Z1270 121),Z4884,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u102 Z2067 102),Z5630,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7157,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R Z7446 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z4400,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5303,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u57 Z2516 57),Z5853,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u102 Z289 102),Z3760,(R Z7647 u28 28),(R u102 Z289 102)⟩,⟨(R u84 Z1007 84),Z4625,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1728,Z5406,Z1728,Z1728⟩,⟨Z2713,(R (R (R Z6879 u44 44) u52 52) u108 108),Z2713,Z2713⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3994,(R (R (R Z7838 u44 44) u52 52) u108 108),(R (R Z465 u14 14) u42 42)⟩,⟨(R u7 Z1145 7),Z4785,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1953 102),(R Z5523 u107 107),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2923,(R (R Z7033 u44 44) u108 108),Z2923,Z2923⟩⟩,⟨⟨(R u78 Z680 78),Z4268,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1331,Z5201,Z1331,Z1331⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5676 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3335,(R (R Z7198 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,(R (R Z7483 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z881,Z4440,Z881,Z881⟩,⟨(R u127 Z1583 127),Z5327,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6744 u44 44) u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z3805,(R (R Z7714 u44 44) u108 108),(R u71 Z327 71)⟩,⟨Z1023,Z4652,Z1023,Z1023⟩,⟨(R u106 Z1758 106),Z5429,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2770 u125 125),Z6917,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z500,Z4190,Z500,Z500⟩,⟨Z1191,Z4811,Z1191,Z1191⟩,⟨(R u7 Z1984 7),Z5564,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z7096,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4298,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1372,Z5220,Z1372,Z1372⟩,⟨(R Z2214 u44 44),Z5698,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3382,(R Z7254 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3639,(R Z7522 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),Z4463,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5348,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6787,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3837,(R Z7751 u28 28),(R u7 Z343 7)⟩,⟨Z1072,Z4683,Z1072,Z1072⟩,⟨Z1814,(R Z5473 u107 107),Z1814,Z1814⟩,⟨Z2831,(R Z6949 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z551,(R Z4220 u107 107),Z551,Z551⟩,⟨(R u84 Z1221 84),Z4841,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2021 71),Z5591,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z7127,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z748 71),(R Z4335 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1427,Z5243,Z1427,Z1427⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5800 u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3433,Z7298,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R (R Z7373 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u78 Z798 78),Z4371,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1476,Z5288,Z1476,Z1476⟩,⟨(R u46 Z2469 46),Z5832,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3706,(R Z7596 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z954,(R Z4598 u107 107),Z954,Z954⟩,⟨(R u1 Z1675 1),Z5392,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u84 Z2701 84),(R Z6845 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z415 65),Z3927,(R (R Z7808 u44 44) u108 108),(R u65 Z415 65)⟩,⟨Z1124,Z4769,Z1124,Z1124⟩,⟨(R Z1869 u108 108),Z5497,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2878,(R Z6992 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z615,Z4247,Z615,Z615⟩,⟨(R u121 Z1277 121),Z4891,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u102 Z2071 102),Z5638,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7167 u44 44) u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R Z7450 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4407,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u126 Z1544 126),Z5310,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),Z5858,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3775,(R (R Z7669 u44 44) u108 108),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u84 Z1011 84),Z4630,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5412,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6893,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z476 106),Z4004,(R (R (R Z7849 u44 44) u52 52) u108 108),(R u106 Z476 106)⟩,⟨(R u71 Z1158 71),Z4791,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1960 102),Z5527,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2929 u128 128),Z7047,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u78 Z686 78),Z4281,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1339 u122 122),Z5205,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2171 106),Z5682,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3351,Z7208,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,(R Z7491 u28 28),(R u65 Z65 65)⟩,⟨(R Z885 u20 20),Z4447,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1590,Z5333,Z1590,Z1590⟩,⟨Z2589,Z6753,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z331 71),Z3823,(R (R (R Z7728 u44 44) u52 52) u108 108),(R u71 Z331 71)⟩,⟨Z1044,Z4660,Z1044,Z1044⟩,⟨Z1770,Z5436,Z1770,Z1770⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6925,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z514,Z4195,Z514,Z514⟩,⟨Z1202,Z4818,Z1202,Z1202⟩,⟨(R u7 Z1992 7),Z5569,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7101,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4303,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1388,Z5228,Z1388,Z1388⟩,⟨(R u46 Z2300 46),Z5703,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3388,(R (R Z7268 u44 44) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z7546,Z141⟩,⟨Z909,Z4484,Z909,Z909⟩,⟨Z1637,Z5355,Z1637,Z1637⟩,⟨Z2645,Z6794,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z363 71),Z3858,(R (R Z7757 u28 28) u52 52),(R u71 Z363 71)⟩,⟨Z1076,Z4688,Z1076,Z1076⟩,⟨Z1818,(R Z5477 u107 107),Z1818,Z1818⟩,⟨Z2848,(R (R Z6955 u44 44) u108 108),Z2848,Z2848⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4226,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1225 84),Z4845,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2035,Z5596,Z2035,Z2035⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7132 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z764,Z4344,Z764,Z764⟩,⟨(R u84 Z1431 84),Z5251,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,(R Z5805 u107 107),Z2401,Z2401⟩,⟨Z3445,Z7309,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,(R (R Z7407 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z803,(R Z4386 u107 107),Z803,Z803⟩,⟨(R Z1495 u125 125),Z5293,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5839,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨Z247,Z3721,(R (R Z7623 u44 44) u108 108),Z247⟩,⟨(R u84 Z998 84),(R Z4606 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1695 65),Z5397,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2705 84),(R (R Z6859 u44 44) u108 108),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u65 Z427 65),Z3967,(R (R Z7814 u44 44) u108 108),(R u65 Z427 65)⟩,⟨Z1128,Z4776,Z1128,Z1128⟩,⟨(R Z1894 u38 38),Z5503,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6999 u28 28) u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z4255,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1288,Z4899,Z1288,Z1288⟩,⟨Z2076,Z5643,Z2076,Z2076⟩,⟨Z3320,Z7176,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R (R Z7464 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4415,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1554,(R Z5318 u107 107),Z1554,Z1554⟩,⟨(R u121 Z2544 121),Z5869,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3782,(R (R Z7678 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u84 Z1015 84),Z4639,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u102 Z1750 102),Z5419,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2748,Z6900,Z2748,Z2748⟩⟩,⟨⟨(R u106 Z482 106),Z4026,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u71 Z1167 71),Z4795,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1969 102),(R Z5552 u107 107),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2945 57),Z7070,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4286,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1355,Z5210,Z1355,Z1355⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5687,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3357,Z7232,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,Z7505,(R u65 Z69 65)⟩,⟨(R u84 Z892 84),Z4453,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u127 Z1595 127),Z5337,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2608 u122 122),(R (R Z6760 u44 44) u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z3827,(R (R Z7739 u28 28) u52 52),(R u7 Z335 7)⟩,⟨Z1054,Z4668,Z1054,Z1054⟩,⟨Z1782,Z5440,Z1782,Z1782⟩,⟨(R u126 Z2813 126),Z6934,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z540,Z4200,Z540,Z540⟩,⟨(R u84 Z1209 84),Z4823,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1997 7),Z5574,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z7108 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4308,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1392,Z5232,Z1392,Z1392⟩,⟨Z2313,(R Z5791 u107 107),Z2313,Z2313⟩,⟨Z3415,(R Z7276 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3653,(R (R Z7561 u44 44) u108 108),(R Z164 u20 20)⟩,⟨Z928,Z4490,Z928,Z928⟩,⟨Z1644,Z5359,Z1644,Z1644⟩,⟨Z2662,(R Z6808 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z367 71),Z3862,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u71 Z367 71)⟩,⟨Z1088,Z4698,Z1088,Z1088⟩,⟨Z1831,Z5483,Z1831,Z1831⟩,⟨(R u127 Z2853 127),(R Z6972 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z577,Z4230,Z577,Z577⟩,⟨Z1232,(R Z4869 u107 107),Z1232,Z1232⟩,⟨Z2049,(R Z5620 u107 107),Z2049,Z2049⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z7141 u44 44) u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z777,Z4348,Z777,Z777⟩,⟨(R u84 Z1437 84),Z5255,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2414,(R Z5811 u107 107),Z2414,Z2414⟩,⟨Z3471,Z7332,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R (R Z7339 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u78 Z785 78),Z4355,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1461,(R Z5280 u107 107),Z1461,Z1461⟩,⟨(R u127 Z2441 127),Z5821,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u84 Z187 84),Z3663,(R (R Z7574 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R Z941 u20 20),Z4502,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1657 u128 128),(R Z5384 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2694,(R (R Z6835 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R (R Z7772 u44 44) u108 108),(R u1 Z389 1)⟩,⟨Z1103,Z4711,Z1103,Z1103⟩,⟨Z1850,Z5489,Z1850,Z1850⟩,⟨(R u127 Z2860 127),Z6979,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z593,Z4236,Z593,Z593⟩,⟨(R u57 Z1254 57),Z4880,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u102 Z2058 102),Z5627,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3254 127),Z7153,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,Z7429,(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4397,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1530 126),Z5299,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2509 57),Z5847,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u78 Z284 78),Z3749,(R (R Z7639 u44 44) u108 108),(R u78 Z284 78)⟩,⟨(R u84 Z1004 84),(R Z4614 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1704 65),Z5403,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2710 84),(R (R Z6874 u44 44) u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z443,Z3987,(R (R (R Z7828 u44 44) u52 52) u108 108),Z443⟩,⟨(R u7 Z1139 7),Z4781,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1905 102),Z5514,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2914,(R (R Z7027 u44 44) u108 108),Z2914,Z2914⟩⟩,⟨⟨Z644,Z4263,Z644,Z644⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5196,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2099 57),(R Z5673 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z7193,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R (R Z7479 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z869,(R Z4435 u107 107),Z869,Z869⟩,⟨Z1564,Z5323,Z1564,Z1564⟩,⟨Z2556,Z6725,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z324 71),Z3789,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u71 Z324 71)⟩,⟨(R u84 Z1020 84),Z4649,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5426,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2766 u125 125),(R (R Z6913 u44 44) u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z496,Z4041,Z496,Z496⟩,⟨(R u71 Z1175 71),Z4807,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5560,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2956 121),Z7088,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4292,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1365 u28 28),Z5217,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2210 u44 44),Z5694,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3376,(R Z7251 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,Z7513,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),Z4459,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1614,Z5345,Z1614,Z1614⟩,⟨Z2632,Z6780,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z340 7),Z3832,(R (R Z7746 u28 28) u52 52),(R u7 Z340 7)⟩,⟨Z1064,Z4679,Z1064,Z1064⟩,⟨Z1794,Z5450,Z1794,Z1794⟩,⟨Z2826,(R Z6944 u52 52),Z2826,Z2826⟩⟩,⟨⟨Z546,Z4208,Z546,Z546⟩,⟨Z1217,Z4833,Z1217,Z1217⟩,⟨(R u71 Z2016 71),Z5584,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7121,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4319,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1424,Z5240,Z1424,Z1424⟩,⟨Z2339,(R Z5797 u107 107),Z2339,Z2339⟩,⟨Z3427,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u1 Z13 1)⟩,⟨Z794,Z4360,Z794,Z794⟩,⟨(R (R Z1472 u30 30) u61 61),Z5285,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2456 46),Z5826,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3689,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),(R Z4590 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1668 1),(R Z5388 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2698,(R Z6841 u28 28),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z398 1),Z3911,(R (R Z7799 u44 44) u108 108),(R u1 Z398 1)⟩,⟨Z1119,Z4722,Z1119,Z1119⟩,⟨(R Z1866 u108 108),Z5494,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2868 127),Z6985,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z597 u108 108),Z4243,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u121 Z1271 121),Z4887,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u102 Z2068 102),Z5632,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7159 u44 44) u108 108),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R Z7447 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),Z4402,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u126 Z1539 126),Z5304,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2518 57),Z5854,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u78 Z290 78),Z3762,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u78 Z290 78)⟩,⟨(R u84 Z1008 84),Z4626,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5408,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2719,(R (R Z6880 u44 44) u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u106 Z470 106),Z3996,(R (R Z7843 u44 44) u108 108),(R u106 Z470 106)⟩,⟨(R u7 Z1146 7),Z4786,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1954 102),Z5524,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2925 u128 128),Z7041,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4277 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1336 u122 122),Z5202,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5677 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3337,Z7202,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3594,(R (R (R Z7484 u44 44) u52 52) u108 108),(R u65 Z62 65)⟩,⟨Z882,Z4442,Z882,Z882⟩,⟨(R u127 Z1586 127),Z5328,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6749,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3806,(R (R Z7719 u44 44) u108 108),(R u71 Z328 71)⟩,⟨Z1030,Z4654,Z1030,Z1030⟩,⟨Z1765,Z5431,Z1765,Z1765⟩,⟨(R Z2771 u125 125),Z6918,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z503,Z4191,Z503,Z503⟩,⟨Z1196,Z4813,Z1196,Z1196⟩,⟨(R u7 Z1986 7),Z5566,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7097 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4299,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1373,Z5223,Z1373,Z1373⟩,⟨Z2295,Z5699,Z2295,Z2295⟩,⟨Z3384,(R (R Z7255 u28 28) u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3641,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),Z4464,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5349,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2638 u52 52),(R (R Z6789 u44 44) u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3840,(R (R Z7752 u28 28) u52 52),(R u7 Z344 7)⟩,⟨Z1073,Z4684,Z1073,Z1073⟩,⟨(R Z1815 u107 107),(R Z5474 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2832,Z6950,Z2832,Z2832⟩⟩,⟨⟨Z557,Z4222,Z557,Z557⟩,⟨Z1222,Z4842,Z1222,Z1222⟩,⟨(R u71 Z2022 71),Z5592,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7129 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4338,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1428 84),Z5245,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5802 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3437,Z7301,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R (R Z7379 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u78 Z799 78),Z4374,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1484,Z5289,Z1484,Z1484⟩,⟨(R (R Z2479 u44 44) u64 64),Z5833,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3716,(R (R Z7608 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,(R Z4599 u107 107),Z958,Z958⟩,⟨(R u65 Z1689 65),Z5393,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u84 Z2702 84),(R (R Z6846 u28 28) u52 52),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3939 u107 107),(R Z7810 u52 52),(R u65 Z418 65)⟩,⟨Z1125,Z4770,Z1125,Z1125⟩,⟨(R Z1870 u108 108),Z5499,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2888,(R Z6995 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z620 u14 14),Z4248,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u121 Z1279 121),Z4892,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u102 Z2072 102),Z5639,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3317,(R (R (R Z7168 u44 44) u52 52) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R (R Z7451 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4410,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5313,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u121 Z2538 121),Z5860,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3776,Z7673,(R u7 Z302 7)⟩,⟨(R u84 Z1012 84),Z4634,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1744 102),Z5413,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6894,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4014 u107 107),(R (R (R Z7851 u44 44) u52 52) u108 108),(R u78 Z478 78)⟩,⟨(R u71 Z1161 71),Z4792,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1962 102),Z5529,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2930 u128 128),(R (R Z7049 u44 44) u108 108),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4282,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1340 u122 122),Z5206,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5683,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3352,(R (R Z7211 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,(R (R Z7497 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),Z4448,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1591,Z5334,Z1591,Z1591⟩,⟨Z2590,(R Z6754 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z332 71),Z3824,(R (R Z7729 u44 44) u108 108),(R u71 Z332 71)⟩,⟨Z1046,Z4662,Z1046,Z1046⟩,⟨Z1771,Z5437,Z1771,Z1771⟩,⟨(R u126 Z2807 126),Z6926,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z515,Z4196,Z515,Z515⟩,⟨(R Z1203 u20 20),Z4820,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),Z5570,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R (R Z7103 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4304,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1389,Z5229,Z1389,Z1389⟩,⟨(R u46 Z2302 46),Z5705,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3390,(R Z7270 u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z156,Z3647,(R (R Z7548 u44 44) u108 108),Z156⟩,⟨Z910,Z4486,Z910,Z910⟩,⟨Z1638,Z5356,Z1638,Z1638⟩,⟨Z2646,Z6795,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z364 71),Z3859,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 Z364 71)⟩,⟨Z1077,Z4694,Z1077,Z1077⟩,⟨Z1819,(R Z5478 u107 107),Z1819,Z1819⟩,⟨(R Z2849 u63 63),(R Z6957 u52 52),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4227,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1226 84),Z4846,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2036,(R Z5617 u107 107),Z2036,Z2036⟩,⟨Z3106,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z765,Z4345,Z765,Z765⟩,⟨(R u84 Z1434 84),Z5252,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2402,(R Z5807 u107 107),Z2402,Z2402⟩,⟨Z3446,Z7313,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7418,(R u65 Z21 65)⟩,⟨Z804,(R Z4387 u107 107),Z804,Z804⟩,⟨(R Z1496 u125 125),Z5294,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5840,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R Z268 u14 14),Z3722,(R (R Z7627 u44 44) u108 108),(R Z268 u14 14)⟩,⟨(R u84 Z1000 84),(R Z4607 u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u65 Z1698 65),Z5398,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2706,(R Z6861 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z428 65),Z3982,(R (R Z7819 u44 44) u108 108),(R u65 Z428 65)⟩,⟨Z1129,Z4777,Z1129,Z1129⟩,⟨(R u102 Z1899 102),Z5504,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7002,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4258,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1296,Z4901,Z1296,Z1296⟩,⟨Z2081,Z5645,Z2081,Z2081⟩,⟨Z3321,(R Z7178 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,Z7469,(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z4416,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1555,Z5319,Z1555,Z1555⟩,⟨(R u121 Z2547 121),Z6714,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3783,(R (R (R Z7683 u44 44) u52 52) u108 108),(R u71 Z319 71)⟩,⟨(R u84 Z1016 84),Z4640,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z1751 102),(R Z5422 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2749,Z6902,Z2749,Z2749⟩⟩,⟨⟨(R u78 Z483 78),Z4028,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u71 Z1169 71),Z4796,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5553 u107 107),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z2946 57),(R Z7072 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4287,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1358,(R Z5213 u107 107),Z1358,Z1358⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5688,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3359,(R (R Z7234 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,Z7506,(R u65 Z70 65)⟩,⟨(R u84 Z894 84),Z4454,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u127 Z1597 127),Z5338,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2611 u122 122),Z6761,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z3828,(R Z7740 u28 28),(R u7 Z336 7)⟩,⟨Z1056,Z4674,Z1056,Z1056⟩,⟨Z1787,(R Z5445 u107 107),Z1787,Z1787⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6939,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R Z541 u107 107),Z4203,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1210,Z4824,Z1210,Z1210⟩,⟨(R u71 Z2007 71),Z5575,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),Z7110,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4314,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1393,Z5233,Z1393,Z1393⟩,⟨(R Z2321 u61 61),(R Z5792 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3417,(R (R Z7279 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3654,(R (R (R Z7562 u44 44) u52 52) u108 108),(R Z166 u20 20)⟩,⟨Z932,Z4491,Z932,Z932⟩,⟨Z1649,Z5360,Z1649,Z1649⟩,⟨Z2663,(R (R Z6814 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z368 71),Z3863,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u71 Z368 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4699,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5484,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2854,Z6973,Z2854,Z2854⟩⟩,⟨⟨Z578,Z4231,Z578,Z578⟩,⟨Z1235,(R Z4870 u107 107),Z1235,Z1235⟩,⟨(R Z2052 u38 38),(R Z5621 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7146,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z778,Z4349,Z778,Z778⟩,⟨(R u84 Z1438 84),Z5256,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2426 u63 63),(R Z5812 u107 107),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3472,(R Z7333 u28 28),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,Z7340,(R u1 Z6 1)⟩,⟨(R u78 Z787 78),Z4356,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5281 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 Z2443 127),Z5823,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z189,Z3665,(R (R Z7584 u44 44) u108 108),Z189⟩,⟨Z943,Z4504,Z943,Z943⟩,⟨(R Z1658 u128 128),(R Z5385 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2695,(R Z6837 u52 52),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R (R Z7778 u44 44) u108 108),(R u1 Z392 1)⟩,⟨Z1107,Z4714,Z1107,Z1107⟩,⟨Z1856,Z5490,Z1856,Z1856⟩,⟨(R u127 Z2862 127),(R Z6980 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z594 u108 108),Z4238,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u121 Z1265 121),Z4881,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u102 Z2059 102),Z5628,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3256 127),(R (R Z7154 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,(R (R Z7430 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),Z4398,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u126 Z1533 126),Z5300,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2512 57),Z5848,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u78 Z287 78),Z3756,(R Z7641 u52 52),(R u78 Z287 78)⟩,⟨(R u84 Z1005 84),Z4621,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1712,Z5404,Z1712,Z1712⟩,⟨(R u84 Z2711 84),(R Z6876 u52 52),(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨Z454,Z3988,(R (R Z7829 u44 44) u108 108),Z454⟩,⟨(R u7 Z1141 7),Z4782,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1923,Z5515,Z1923,Z1923⟩,⟨Z2916,(R (R Z7031 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨Z651,Z4264,Z651,Z651⟩,⟨Z1326,(R Z5199 u107 107),Z1326,Z1326⟩,⟨(R Z2105 u42 42),(R Z5674 u107 107),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3327,Z7196,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R Z7481 u52 52),(R u1 Z43 1)⟩,⟨Z871,(R Z4436 u107 107),Z871,Z871⟩,⟨(R Z1579 u63 63),Z5324,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2560,(R (R Z6727 u44 44) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z325 71),Z3801,(R (R Z7695 u28 28) u52 52),(R u71 Z325 71)⟩,⟨(R u84 Z1021 84),Z4650,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5427,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2767 u125 125),(R Z6915 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z497,Z4042,Z497,Z497⟩,⟨Z1182,Z4808,Z1182,Z1182⟩,⟨Z1977,Z5562,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R (R Z7091 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z705,Z4294,Z705,Z705⟩,⟨Z1368,Z5218,Z1368,Z1368⟩,⟨(R Z2212 u44 44),Z5695,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3378,(R Z7252 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R (R Z7518 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),Z4461,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5346,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R Z6783 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3833,(R Z7749 u28 28),(R u7 Z341 7)⟩,⟨Z1067,Z4680,Z1067,Z1067⟩,⟨Z1797,Z5451,Z1797,Z1797⟩,⟨Z2828,Z6945,Z2828,Z2828⟩⟩,⟨⟨Z547,(R Z4218 u107 107),Z547,Z547⟩,⟨(R u84 Z1219 84),Z4834,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2018 71),(R Z5589 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7122,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z745 71),Z4322,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1425 84),Z5241,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5798 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3428,(R (R Z7289 u44 44) u108 108),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R (R Z7360 u28 28) u52 52),(R u1 Z14 1)⟩,⟨(R u78 Z796 78),Z4362,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1473 u61 61),Z5286,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u46 Z2458 46),Z5829,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3691,(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),(R Z4592 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u1 Z1672 1),Z5390,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2699 84),(R Z6843 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u1 Z402 1),Z3915,(R Z7801 u52 52),(R u1 Z402 1)⟩,⟨Z1121,Z4723,Z1121,Z1121⟩,⟨Z1867,Z5495,Z1867,Z1867⟩,⟨(R u127 Z2869 127),(R (R Z6988 u44 44) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z598 u108 108),Z4245,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u121 Z1274 121),Z4889,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u102 Z2069 102),Z5634,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7162,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,(R Z7448 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z4403,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u126 Z1541 126),Z5305,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2521 57),Z5855,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3763,(R (R Z7650 u28 28) u52 52),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u84 Z1009 84),Z4627,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u106 Z1740 106),Z5409,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2735,Z6888,Z2735,Z2735⟩⟩,⟨⟨(R u78 Z472 78),Z3998,(R (R (R Z7844 u44 44) u52 52) u108 108),(R u78 Z472 78)⟩,⟨(R u7 Z1148 7),Z4787,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1956 102),Z5525,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2926 u128 128),(R Z7043 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4278 u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1337 u122 122),Z5203,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2126 121),(R Z5678 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,Z7203,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R Z7486 u52 52),(R u65 Z63 65)⟩,⟨Z883,Z4443,Z883,Z883⟩,⟨(R u127 Z1588 127),(R Z5331 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6750,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z3809,(R (R Z7723 u44 44) u108 108),(R u71 Z329 71)⟩,⟨Z1032,Z4658,Z1032,Z1032⟩,⟨Z1767,(R Z5434 u107 107),Z1767,Z1767⟩,⟨(R u126 Z2800 126),Z6920,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z509,Z4192,Z509,Z509⟩,⟨Z1197,Z4814,Z1197,Z1197⟩,⟨(R u7 Z1987 7),Z5567,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7099,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z714 7),Z4300,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1374,(R Z5226 u107 107),Z1374,Z1374⟩,⟨(R u46 Z2296 46),Z5700,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3385,(R Z7256 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R (R Z7529 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),(R Z4478 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1633,Z5350,Z1633,Z1633⟩,⟨Z2640,Z6790,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z361 71),Z3841,(R Z7754 u28 28),(R u71 Z361 71)⟩,⟨Z1074,Z4686,Z1074,Z1074⟩,⟨(R Z1816 u107 107),(R Z5475 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2837,Z6952,Z2837,Z2837⟩⟩,⟨⟨(R Z567 u28 28),Z4223,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1223,Z4843,Z1223,Z1223⟩,⟨(R u71 Z2023 71),Z5593,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7130 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4340,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1429 84),(R Z5249 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5803 u107 107),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3441,Z7302,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R (R Z7384 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u78 Z800 78),Z4375,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1485,Z5290,Z1485,Z1485⟩,⟨Z2489,Z5835,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3718,(R (R Z7614 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z961,(R Z4602 u107 107),Z961,Z961⟩,⟨(R u65 Z1692 65),Z5394,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2703,(R Z6847 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z422 65),Z3947,(R (R Z7812 u44 44) u108 108),(R u65 Z422 65)⟩,⟨Z1126,Z4772,Z1126,Z1126⟩,⟨Z1871,Z5500,Z1871,Z1871⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6996 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4253,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u121 Z1280 121),Z4894,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2073,Z5640,Z2073,Z2073⟩,⟨Z3318,(R (R Z7169 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R Z7452 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4411,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5314,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2541 121),Z5864,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3778,(R (R Z7674 u44 44) u108 108),(R u7 Z306 7)⟩,⟨(R u84 Z1013 84),Z4635,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u106 Z1746 106),Z5415,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6895,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4018,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u71 Z1163 71),Z4793,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1963 102),Z5530,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2939 57),Z7052,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4284,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1341,Z5208,Z1341,Z1341⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5684,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3353,(R (R Z7223 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3612,(R Z7502 u28 28),(R u65 Z67 65)⟩,⟨(R Z888 u20 20),Z4450,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u127 Z1592 127),Z5335,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2602,Z6756,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z333 71),Z3825,(R Z7734 u28 28),(R u71 Z333 71)⟩,⟨Z1049,Z4663,Z1049,Z1049⟩,⟨Z1773,Z5438,Z1773,Z1773⟩,⟨(R u126 Z2809 126),(R (R Z6928 u44 44) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z518,Z4198,Z518,Z518⟩,⟨(R Z1205 u20 20),Z4821,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1995 7),Z5572,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z7106,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4306,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1390,Z5230,Z1390,Z1390⟩,⟨(R u46 Z2304 46),(R Z5789 u107 107),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3412,(R (R Z7274 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3649,(R (R Z7553 u44 44) u108 108),(R Z162 u20 20)⟩,⟨Z915,Z4488,Z915,Z915⟩,⟨Z1640,Z5357,Z1640,Z1640⟩,⟨Z2660,(R Z6796 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z365 71),Z3860,(R (R Z7761 u28 28) u52 52),(R u71 Z365 71)⟩,⟨Z1079,Z4695,Z1079,Z1079⟩,⟨Z1822,(R Z5479 u107 107),Z1822,Z1822⟩,⟨(R Z2850 u63 63),Z6958,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4228,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1227 84),Z4847,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2047,(R Z5618 u107 107),Z2047,Z2047⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z7135 u28 28) u52 52),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z768,Z4346,Z768,Z768⟩,⟨(R u84 Z1435 84),Z5253,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2403,(R Z5808 u107 107),Z2403,Z2403⟩,⟨Z3447,Z7314,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R (R Z7419 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z809,Z4392,Z809,Z809⟩,⟨(R Z1497 u125 125),Z5295,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5841,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3733,(R (R (R Z7628 u44 44) u52 52) u108 108),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1001 84),(R Z4608 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1700 65),Z5399,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2707 84),(R (R Z6865 u44 44) u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u65 Z431 65),Z3984,(R (R Z7823 u44 44) u108 108),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),Z4778,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1900 102),Z5506,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7012 u44 44) u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4259,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5193,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2083,Z5647,Z2083,Z2083⟩,⟨Z3322,Z7179,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R (R Z7470 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z4422,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1556,Z5320,Z1556,Z1556⟩,⟨(R u121 Z2548 121),Z6717,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3784,(R (R Z7684 u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R u84 Z1017 84),Z4641,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u106 Z1752 106),Z5423,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2757,Z6904,Z2757,Z2757⟩⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z4030,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨(R u71 Z1171 71),Z4797,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5554 u107 107),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2947 57),Z7076,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4288,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1361,Z5214,Z1361,Z1361⟩,⟨Z2204,Z5689,Z2204,Z2204⟩,⟨Z3372,(R Z7238 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R (R Z7508 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z895,Z4455,Z895,Z895⟩,⟨(R u127 Z1598 127),Z5340,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2612 u122 122),(R Z6762 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3829,(R Z7741 u28 28),(R u7 Z337 7)⟩,⟨Z1058,Z4675,Z1058,Z1058⟩,⟨Z1788,Z5446,Z1788,Z1788⟩,⟨(R u126 Z2816 126),Z6940,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z543 u107 107),Z4205,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1212,Z4826,Z1212,Z1212⟩,⟨(R u71 Z2010 71),Z5577,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7112,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4315,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1421,Z5235,Z1421,Z1421⟩,⟨Z2332,(R Z5793 u107 107),Z2332,Z2332⟩,⟨Z3422,(R (R Z7283 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3656,(R (R Z7563 u44 44) u108 108),(R u84 Z183 84)⟩,⟨Z935,Z4492,Z935,Z935⟩,⟨(R Z1654 u128 128),Z5361,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2664,(R Z6816 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z369 71),Z3864,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u71 Z369 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4702,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5485,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2855,Z6975,Z2855,Z2855⟩⟩,⟨⟨Z583,Z4232,Z583,Z583⟩,⟨(R u57 Z1239 57),(R Z4873 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2053 u38 38),(R Z5623 u107 107),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R Z7148 u44 44) u108 108),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z779 u14 14),Z4350,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u84 Z1440 84),(R Z5277 u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 Z2430 127),(R Z5814 u107 107),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3488,Z7334,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R Z7341 u52 52),(R u1 Z7 1)⟩,⟨(R u78 Z788 78),Z4358,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5282 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z5824,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z194,Z3668,(R Z7591 u28 28),Z194⟩,⟨(R u84 Z945 84),Z4506,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1663 1),(R Z5386 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u84 Z2696 84),(R Z6839 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u1 Z395 1),Z3895,(R (R Z7787 u44 44) u108 108),(R u1 Z395 1)⟩,⟨Z1108,Z4715,Z1108,Z1108⟩,⟨Z1863,Z5491,Z1863,Z1863⟩,⟨(R u127 Z2865 127),(R Z6982 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z595 u108 108),Z4239,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u121 Z1268 121),Z4883,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2062,Z5629,Z2062,Z2062⟩,⟨(R u127 Z3257 127),(R Z7156 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,(R (R Z7440 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u1 Z821 1),Z4399,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u126 Z1535 126),Z5301,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2515 57),Z5850,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3757,(R Z7645 u28 28),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u84 Z1006 84),Z4622,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1715,Z5405,Z1715,Z1715⟩,⟨(R u84 Z2712 84),(R (R Z6878 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3990,(R (R Z7837 u44 44) u108 108),(R (R Z462 u14 14) u42 42)⟩,⟨(R u7 Z1143 7),Z4784,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1951 102),Z5519,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2920,(R (R (R Z7032 u44 44) u52 52) u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u78 Z679 78),Z4266,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1328,Z5200,Z1328,Z1328⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5675 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3333,Z7197,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7482,(R u1 Z44 1)⟩,⟨Z873,Z4438,Z873,Z873⟩,⟨Z1580,Z5325,Z1580,Z1580⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6738 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3803,(R (R Z7708 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R u84 Z1022 84),Z4651,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 Z1757 102),Z5428,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2769 u125 125),Z6916,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z499,Z4044,Z499,Z499⟩,⟨Z1184,Z4809,Z1184,Z1184⟩,⟨(R u7 Z1981 7),Z5563,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z7095,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4295,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1369,Z5219,Z1369,Z1369⟩,⟨(R Z2213 u44 44),Z5696,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3380,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3635,(R Z7520 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),Z4462,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5347,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z6786,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3835,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u7 Z342 7)⟩,⟨Z1070,Z4682,Z1070,Z1070⟩,⟨(R Z1813 u107 107),Z5452,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2829,Z6947,Z2829,Z2829⟩⟩,⟨⟨Z548,(R Z4219 u107 107),Z548,Z548⟩,⟨(R u84 Z1220 84),Z4836,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2019 71),Z5590,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R (R Z7124 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4334 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1426,Z5242,Z1426,Z1426⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5799 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3430,Z7295,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,Z7364,(R u1 Z15 1)⟩,⟨(R u78 Z797 78),Z4370,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1475,Z5287,Z1475,Z1475⟩,⟨Z2463,Z5830,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3696,(R (R Z7595 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),(R Z4594 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1674 1),Z5391,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2700,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z405 1),Z3919,(R (R Z7804 u44 44) u108 108),(R u1 Z405 1)⟩,⟨Z1123,Z4768,Z1123,Z1123⟩,⟨(R Z1868 u108 108),Z5496,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2874,(R Z6990 u52 52),Z2874,Z2874⟩⟩,⟨⟨Z599,Z4246,Z599,Z599⟩,⟨(R u121 Z1276 121),Z4890,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u102 Z2070 102),Z5636,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7163 u44 44) u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4406,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5308,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u57 Z2524 57),Z5857,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u102 Z292 102),Z3764,(R (R Z7663 u44 44) u108 108),(R u102 Z292 102)⟩,⟨(R u84 Z1010 84),Z4628,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1741,Z5410,Z1741,Z1741⟩,⟨(R (R Z2740 u54 54) u61 61),Z6889,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4002,(R (R Z7845 u44 44) u108 108),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u7 Z1149 7),(R Z4790 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1957 102),Z5526,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2928 u128 128),Z7046,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4279 u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1338 u122 122),Z5204,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2128 121),Z5681,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,(R Z7205 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,Z7489,(R u65 Z64 65)⟩,⟨Z884,Z4446,Z884,Z884⟩,⟨(R u127 Z1589 127),Z5332,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6751,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z3818,(R (R Z7727 u44 44) u108 108),(R u71 Z330 71)⟩,⟨Z1038,Z4659,Z1038,Z1038⟩,⟨Z1768,Z5435,Z1768,Z1768⟩,⟨(R u126 Z2803 126),Z6921,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z512,Z4194,Z512,Z512⟩,⟨Z1198,(R Z4817 u107 107),Z1198,Z1198⟩,⟨(R u7 Z1990 7),Z5568,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z7100,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z716 7),Z4302,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1377,Z5227,Z1377,Z1377⟩,⟨(R u46 Z2299 46),Z5702,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3386,(R (R Z7261 u44 44) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,(R (R Z7542 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,(R Z4480 u107 107),Z907,Z907⟩,⟨Z1634,(R Z5354 u107 107),Z1634,Z1634⟩,⟨Z2644,(R Z6791 u52 52),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z362 71),Z3854,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u71 Z362 71)⟩,⟨Z1075,Z4687,Z1075,Z1075⟩,⟨(R Z1817 u107 107),(R Z5476 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2838,Z6953,Z2838,Z2838⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4224,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1224,Z4844,Z1224,Z1224⟩,⟨Z2030,Z5594,Z2030,Z2030⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7131 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z758,Z4342,Z758,Z758⟩,⟨Z1430,Z5250,Z1430,Z1430⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R Z5804 u107 107),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,⟨Z3443,Z7308,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R (R (R Z7393 u44 44) u52 52) u108 108),(R u65 Z19 65)⟩,⟨Z802,Z4376,Z802,Z802⟩,⟨Z1487,Z5292,Z1487,Z1487⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z5838,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3719,(R (R Z7619 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R Z4604 u107 107),Z969,Z969⟩,⟨(R u65 Z1694 65),Z5395,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2704,(R (R Z6852 u44 44) u108 108),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z424 65),Z3963,(R (R (R Z7813 u44 44) u52 52) u108 108),(R u65 Z424 65)⟩,⟨Z1127,(R Z4775 u107 107),Z1127,Z1127⟩,⟨(R Z1893 u38 38),Z5501,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4254,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1282,Z4895,Z1282,Z1282⟩,⟨Z2075,Z5641,Z2075,Z2075⟩,⟨Z3319,Z7173,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,(R (R Z7457 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4414,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1553,Z5315,Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z5866,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3780,(R Z7676 u52 52),(R u7 Z317 7)⟩,⟨(R u84 Z1014 84),Z4636,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5418,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2745 u61 61),(R (R Z6897 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u106 Z481 106),Z4022,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u71 Z1165 71),Z4794,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1966 102),(R Z5551 u107 107),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2941 57),Z7062,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4285,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1352,Z5209,Z1352,Z1352⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5685,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3355,Z7227,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7503,(R u65 Z68 65)⟩,⟨(R u84 Z891 84),Z4451,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u127 Z1594 127),Z5336,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2607 u122 122),Z6757,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z334,Z3826,(R (R (R Z7737 u28 28) u44 44) u108 108),Z334⟩,⟨Z1051,Z4666,Z1051,Z1051⟩,⟨Z1779,Z5439,Z1779,Z1779⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6933,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z519,Z4199,Z519,Z519⟩,⟨(R Z1207 u20 20),Z4822,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1996 7),Z5573,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z7107,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4307,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1391,Z5231,Z1391,Z1391⟩,⟨Z2310,(R Z5790 u107 107),Z2310,Z2310⟩,⟨Z3413,Z7275,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z163,Z3651,(R (R Z7557 u44 44) u108 108),Z163⟩,⟨Z917,Z4489,Z917,Z917⟩,⟨Z1643,Z5358,Z1643,Z1643⟩,⟨Z2661,(R (R Z6802 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z366 71),Z3861,(R Z7762 u28 28),(R u71 Z366 71)⟩,⟨Z1082,Z4696,Z1082,Z1082⟩,⟨Z1825,Z5482,Z1825,Z1825⟩,⟨Z2852,Z6959,Z2852,Z2852⟩⟩,⟨⟨Z575,Z4229,Z575,Z575⟩,⟨Z1228,(R Z4868 u107 107),Z1228,Z1228⟩,⟨Z2048,(R Z5619 u107 107),Z2048,Z2048⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7136 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z775,Z4347,Z775,Z775⟩,⟨Z1436,Z5254,Z1436,Z1436⟩,⟨Z2412,(R Z5809 u107 107),Z2412,Z2412⟩,⟨Z3469,Z7320,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7424 u28 28),(R u65 Z23 65)⟩,⟨Z811,Z4394,Z811,Z811⟩,⟨(R Z1498 u125 125),Z5296,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z5843,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R Z270 u38 38),Z3735,(R (R Z7629 u44 44) u108 108),(R Z270 u38 38)⟩,⟨(R u84 Z1002 84),(R Z4610 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1701 65),Z5400,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u84 Z2708 84),(R Z6867 u52 52),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z436,Z3985,(R Z7825 u52 52),Z436⟩,⟨(R u7 Z1135 7),Z4779,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1902 102),Z5509,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2910,(R (R Z7018 u44 44) u108 108),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z632 78),Z4260,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5194,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z5648,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,(R (R Z7184 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R Z7472 u52 52),(R u1 Z40 1)⟩,⟨Z859,Z4424,Z859,Z859⟩,⟨Z1558,Z5321,Z1558,Z1558⟩,⟨(R u121 Z2550 121),Z6719,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3786,(R Z7690 u28 28),(R u71 Z321 71)⟩,⟨(R u84 Z1018 84),Z4642,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u106 Z1753 106),Z5424,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2758,Z6905,Z2758,Z2758⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4034,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u71 Z1172 71),Z4799,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5556 u107 107),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7078 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4290,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1363 u28 28),Z5215,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,Z5690,Z2207,Z2207⟩,⟨Z3373,(R (R Z7244 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R Z7510 u52 52),Z88⟩,⟨Z897,Z4456,Z897,Z897⟩,⟨Z1600,(R Z5343 u107 107),Z1600,Z1600⟩,⟨Z2613,Z6767,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z3830,(R Z7743 u28 28),(R u7 Z338 7)⟩,⟨Z1060,Z4676,Z1060,Z1060⟩,⟨Z1790,Z5448,Z1790,Z1790⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6941,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R Z544 u107 107),Z4206,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1213 84),Z4830,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2012 71),Z5579,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),(R (R Z7114 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4316,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1422 84),(R Z5238 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2334,(R Z5794 u107 107),Z2334,Z2334⟩,⟨Z3424,(R Z7285 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3658,Z7567,(R u84 Z184 84)⟩,⟨(R Z938 u20 20),Z4494,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1655 u128 128),(R Z5382 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2665,Z6818,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z370 71),Z3866,(R (R Z7766 u28 28) u52 52),(R u71 Z370 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4704,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5486,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u127 Z2856 127),Z6976,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z584,Z4234,Z584,Z584⟩,⟨(R u57 Z1242 57),(R Z4874 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2054 u38 38),Z5625,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z3208 126),Z7151,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z780 u14 14),Z4352,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1443,(R Z5278 u107 107),Z1443,Z1443⟩,⟨(R u127 Z2435 127),Z5817,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3489,Z7337,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37509 ok37509)
