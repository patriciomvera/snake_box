import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s33002 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94567060422700) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 1035926878798266420) (lf 11208532105) (lf 11208532105)) (node (lf 1053955576194228418) (lf 134699570216972) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407344877774) (lf 8781478916191355863048) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 614411) (lf 112159515082828) (lf 614411) (lf 614411)) (node (lf 1071961176664260774) (lf 1008908578629353530) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085556881) (lf 1130494776941264932) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007261) (lf 855760899175481356) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 774704903854850076) (lf 10403111059) (lf 10403111059)) (node (lf 3825655861) (lf 116556688998484) (lf 3825655861) (lf 3825655861)) (node (lf 8120967257) (lf 16844898352) (lf 8120967257) (lf 8120967257)) (node (lf 3309863) (lf 7453250300183650320406) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 7896161321232462676012) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55530505183301) (lf 9150621013826612281444) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 138003608223832) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 8781478932684030279718) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597575) (lf 98965375369268) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 8265042165009354391606) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 134700106907668) (lf 114912724082829) (lf 114912724082829)) (node (lf 1666396739890462770) (lf 8191291192222633558024) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552966797) (lf 123151745499147) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 8265096218100487585864) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 1103503965503078436) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 675621312663830548) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670533) (lf 900805694897848348) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 1117009264277127252) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1130514569493037112) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 82469278236694) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 1026915280557473836) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 1130480481410842632) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 5534689829625983565832) (lf 16577847527) (lf 16577847527)) (node (lf 3359079) (lf 7453340383171314171946) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483200005) (lf 1053942377691824182) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 8634085132875273601078) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 134700241125398) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 666609716570521612) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187979) (lf 123154363039840) (lf 1187979) (lf 1187979)) (node (lf 103915996881045) (lf 9150593976835685220424) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653250196) (lf 1130514568285077542) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178765) (lf 828743699055116308) (lf 3178765) (lf 3178765))) (node (node (lf 963870385950048390) (lf 9150611967044938924060) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548461) (lf 1035945570495938646) (lf 1548461) (lf 1548461)) (node (lf 14967029966) (lf 134702925807678) (lf 14967029966) (lf 14967029966)) (node (lf 3277119) (lf 828746999737548826) (lf 3277119) (lf 3277119))) (node (node (lf 15235113123) (lf 837768495193604148) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 1130507969201946632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 7674521149379438624776) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506547) (lf 882806687940509752) (lf 3506547) (lf 3506547)))) (node (node (node (lf 188423) (lf 102263910432826) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 900822186095870010) (lf 3288719403) (lf 3288719403)) (node (lf 1071978771065200842) (lf 1130494776270176282) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16712130791) (lf 6789095450437302304780) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 128651921178730) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 9150539935839179931724) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 1103492970789290026) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522841) (lf 936830092259754004) (lf 3522841) (lf 3522841))) (node (node (lf 50031738724379) (lf 7822239236948668891180) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564861) (lf 128651317035098) (lf 1564861) (lf 1564861)) (node (lf 15369789635) (lf 138002668585030) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 882795692824231972) (lf 3293515) (lf 3293515))) (node (node (lf 15369412773) (lf 954862085505450036) (lf 15369412773) (lf 15369412773)) (node (lf 114912455598217) (lf 1130484879725854732) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906480301) (lf 765686706665242632) (lf 15906480301) (lf 15906480301)) (node (lf 837755301926486044) (lf 111056580591686) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 286739) (lf 1035922481624170540) (lf 286739) (lf 286739)) (node (lf 1368201) (lf 98964503134260) (lf 1368201) (lf 1368201)) (node (lf 1053954476615417994) (lf 1130517865075179532) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407076245678) (lf 7453367386077380771848) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1663115) (lf 1008922871206674443) (lf 1663115) (lf 1663115)) (node (lf 11216124826914795126800) (lf 1035930176393625658) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 941365585509941392) (lf 137999715532836) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1810621) (lf 7453313345080875483148) (lf 1810621) (lf 1810621))) (node (node (lf 14161240211) (lf 810733700873879580) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058262908980) (lf 1008922873220038740) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 50033349713947) (lf 16442392624) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 82469278056470) (lf 3244331) (lf 3244331))) (node (node (lf 14832345243) (lf 8486466138791496826924) (lf 14832345243) (lf 14832345243)) (node (lf 97926681079912863791333380) (lf 1117018060370149476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 1130534363252768862) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473755) (lf 882796792335859750) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 1116991672963498036) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 918834387998048310) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 1103486372243030036) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007251) (lf 5534689831825006821388) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980976582794) (lf 128652189450330) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824083) (lf 954873080621727816) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369477) (lf 1103475378334548006) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227907) (lf 693635709696950292) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 8412670146501176623132) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814563866) (lf 1117010363385856086) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909938767) (lf 138001058037816) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522869) (lf 8781587010278994346006) (lf 3522869) (lf 3522869))) (node (node (lf 15033663632) (lf 9150620983040286703660) (lf 15033663632) (lf 15033663632)) (node (lf 7822338331541218279556) (lf 1130485978969063432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711999689) (lf 7674512142180183867400) (lf 16711999689) (lf 16711999689)) (node (lf 3391851) (lf 936849882931986480) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000343173) (lf 1116992771199516683) (lf 10000343173) (lf 10000343173)) (node (lf 1351104630041640972) (lf 1026920778115612726) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1130507970141470742) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 6051207673089068548108) (lf 2007221) (lf 2007221))) (node (node (lf 1433739) (lf 1117018059967332363) (lf 1433739) (lf 1433739)) (node (lf 9002857884217955877012) (lf 1026930674659786824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 137999850078246) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 1071938082557001748) (lf 3293453) (lf 3293453))) (node (node (lf 5972877333) (lf 1035913684658733084) (lf 5972877333) (lf 5972877333)) (node (lf 12684992669) (lf 117656200806486) (lf 12684992669) (lf 12684992669)) (node (lf 15101321437) (lf 134703328313412) (lf 15101321437) (lf 15101321437)) (node (lf 3195205) (lf 6272640672762163413028) (lf 3195205) (lf 3195205))) (node (node (lf 55528894341157) (lf 9150485879449511854132) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 137997836664840) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 6789095448238279049224) (lf 131407411962027) (lf 131407411962027)) (node (lf 3449251) (lf 1071957873766481976) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 963880280480464968) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 918836587021303866) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 1130504671874973722) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 7010501415318493364236) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187977) (lf 136347495825419) (lf 1187977) (lf 1187977)) (node (lf 105015642841239) (lf 1117004865827897420) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288983) (lf 138000118513706) (lf 6510288983) (lf 6510288983)) (node (lf 3293467) (lf 6272586621870053474326) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 819749698637578284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1026943867859796064) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 134706147213382) (lf 15504007331) (lf 15504007331)) (node (lf 3539277) (lf 765703199339659302) (lf 3539277) (lf 3539277))) (node (node (lf 8412526040113556504708) (lf 963869284760207412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1103472078054785036) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 765686709349597192) (lf 69826572574827) (lf 69826572574827)) (node (lf 1053928084040663068) (lf 130849266401350) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 1106053) (lf 1116987274916986924) (lf 1106053) (lf 1106053)) (node (lf 1515657) (lf 8486340043499488362550) (lf 1515657) (lf 1515657)) (node (lf 44535388921869) (lf 1103464382010146836) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 8781532959386884407304) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000833945388945089052676) (lf 1008923973604081750) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1053944575842664506) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1103489671851704356) (lf 1728595) (lf 1728595)) (node (lf 8523604031) (lf 882782498684698636) (lf 8523604031) (lf 8523604031))) (node (node (lf 5704491029) (lf 9150395794262824747036) (lf 5704491029) (lf 5704491029)) (node (lf 1515703) (lf 1035944470044786772) (lf 1515703) (lf 1515703)) (node (lf 1558295504352788506) (lf 134706147213360) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 8781478923887937257494) (lf 3457325) (lf 3457325))) (node (node (lf 14832345237) (lf 1008900880974168108) (lf 14832345237) (lf 14832345237)) (node (lf 117111747289283) (lf 1117019159479058534) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365607) (lf 6272523563778688778248) (lf 61029808365607) (lf 61029808365607)) (node (lf 3318163) (lf 999890383050309670) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 963870384875814966) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 9150539923744552026166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1103496267847827476) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 9329164378) (lf 253969) (lf 253969)) (node (lf 1387139475112869924) (lf 8634040106774604464200) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531270608053633044) (lf 1103483074916057126) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326211) (lf 6789140490831622602772) (lf 3326211) (lf 3326211))) (node (node (lf 954862087519248516) (lf 954848891365916700) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9224227824150620029082) (lf 9150593984532266614870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 1130534360702631992) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 738675004505620506) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 1116987273641852972) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 1103473177297993736) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876169) (lf 5682272789415183171592) (lf 1876169) (lf 1876169)) (node (lf 3539307) (lf 107758045659184) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074117765) (lf 954865384912748602) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 1035927977370370102) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1130514567211335702) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 7231799293808627335180) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 126452897808486) (lf 1695919) (lf 1695919)) (node (lf 34638441930775) (lf 1053952271484534856) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068439) (lf 138000118186026) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 7674674278363839266836) (lf 3260687) (lf 3260687))) (node (node (lf 3825377289) (lf 1116978477548830748) (lf 3825377289) (lf 3825377289)) (node (lf 11732412989545260630046) (lf 123152819290202) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 134703328460868) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7453250307880231714852) (lf 3260743) (lf 3260743))) (node (node (lf 12148056227) (lf 9150503893848021368884) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852101) (lf 1130517864806744072) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 738665108900970504) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3219847) (lf 999900278654959672) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899086345) (lf 109960491827272) (lf 4899086345) (lf 4899086345)) (node (lf 7449468967) (lf 954865384040333370) (lf 7449468967) (lf 7449468967)) (node (lf 101553901283135817486237712) (lf 1130514567479771162) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1693419988264353848) (lf 6789149493632830849036) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1812111379) (lf 8456634379) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 8265105231896812109908) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 1130534359763107882) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490077) (lf 6272631657866327261206) (lf 3490077) (lf 3490077))) (node (node (lf 85772310036618) (lf 8633913990591875072044) (lf 85772310036618) (lf 85772310036618)) (node (lf 13624713411) (lf 1035951068054077536) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1103503968053215306) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 828753594659766310) (lf 3342673) (lf 3342673))) (node (node (lf 10847144912193109417990) (lf 8634085131775761973300) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979607107) (lf 1130496974353940492) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 936823494652854280) (lf 61030076833871) (lf 61030076833871)) (lf 85771236130844)))) (node (node (node (node (lf 1597573) (lf 819754097556504628) (lf 1597573) (lf 1597573)) (node (lf 32438613270563) (lf 837769594705231926) (lf 32438613270563) (lf 32438613270563)) (node (lf 1495237412451287052) (lf 1130493676355878932) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 999873890375745544) (lf 974899) (lf 974899))) (node (node (lf 95118293082253) (lf 1117010364392734806) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 918844282663174216) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 1130514568150859812) (lf 5839151171) (lf 5839151171)) (node (lf 1040481) (lf 5682272796012252938260) (lf 1040481) (lf 1040481))) (node (node (lf 99516339626131) (lf 819740902544556060) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 9150639019429028773972) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 1103489673193881656) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 7453367393773962166294) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 1008900882047959084) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 128651317084266) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012121219142) (lf 630578719320277000) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424613) (lf 93464394334250) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630585349) (lf 1008906381418037302) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 963870384271835190) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898132620) (lf 1130488178931875862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056371) (lf 7231790286609372577804) (lf 2056371) (lf 2056371))) (node (node (lf 385055) (lf 123152819290123) (lf 385055) (lf 385055)) (node (lf 1387139475112755220) (lf 1008916274136957000) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1098999269653364932) (lf 1103489671985922086) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3211529) (lf 747678907909849108) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 9150548916650155622428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107381) (lf 9150611998930776129622) (lf 12685107381) (lf 12685107381)) (node (lf 123160269340878) (lf 138001460543550) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506491) (lf 765696602269892634) (lf 3506491) (lf 3506491))) (node (node (lf 15235063971) (lf 819754095744565300) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 137997836484616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 6789077433839769534472) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 8781505964177399201848) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 1008908580441292858) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 1053942376819408950) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040730831) (lf 1103503964563554326) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 6051225687487578062860) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 128650377510923) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 109959619412040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135254360342678) (lf 1103489672254357546) (lf 135254360342678) (lf 135254360342678)) (node (lf 3162391) (lf 882786896731209748) (lf 3162391) (lf 3162391))) (node (node (lf 1261056277933637652) (lf 8486313016404165951532) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12819325103) (lf 1053968763756265562) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 1130534361507938372) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 909817289648767012) (lf 3490121) (lf 3490121))) (node (node (lf 12148121765) (lf 8412670159695316156468) (lf 12148121765) (lf 12148121765)) (node (lf 12101460473106039095364) (lf 1130525561388253192) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726093) (lf 6789149491433807593480) (lf 15906726093) (lf 15906726093)) (node (lf 774704907143184412) (lf 999906875724578884) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 900799099506311300) (lf 112156226453515) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 1035930175722438714) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 1103503964831989786) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056429) (lf 7010528436916257636364) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 136348771008632) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 9150548947436481200212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 138001460478000) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 747680007421476886) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 900814490990870572) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1117015860944175200) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 138002668650576) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473749) (lf 7453313359374526644262) (lf 3473749) (lf 3473749))) (node (node (lf 15503581351) (lf 1026919678603984948) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 1130504670935449612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332567638062) (lf 7453313342881852227592) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 954857688331354156))))) (node (node (node (node (node (lf 286725) (lf 94567328858156) (lf 286725) (lf 286725)) (node (lf 1368229) (lf 1053941276368257076) (lf 1368229) (lf 1368229)) (node (lf 927853687049044106) (lf 137998105100300) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407344877742) (lf 855758701897170952) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155211) (lf 1117004865827602443) (lf 1155211) (lf 1155211)) (node (lf 62125695672337) (lf 1008908579568877626) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085524113) (lf 1103475378200330276) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007229) (lf 76971719917580) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 8486276978811053899804) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 8486511196778003169364) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 138002265882672) (lf 8120901705) (lf 8120901705)) (node (lf 3326247) (lf 8191120063133374562326) (lf 3326247) (lf 3326247))) (node (node (lf 156132597465100) (lf 9150539918246993887276) (lf 156132597465100) (lf 156132597465100)) (node (lf 55531042054213) (lf 1053967665586847844) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676933) (lf 134706147213400) (lf 15906676933) (lf 15906676933)) (node (lf 3359067) (lf 8191210143922015158310) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204363) (lf 98963563118603) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 900819988549009462) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 137998641790996) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 8781587002582412951560) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 123154631229530) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 8634031099575349706824) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 1130525563267301412) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 7453160227091591118868) (lf 3187075) (lf 3187075))) (node (node (lf 117110136348821) (lf 7822338307344378200092) (lf 117110136348821) (lf 117110136348821)) (node (lf 32439015923739) (lf 1035945568885227606) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 1103496270263746616) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 7674755344256643710998) (lf 3424565) (lf 3424565))) (node (node (lf 1286289) (lf 1026915281496997932) (lf 1286289) (lf 1286289)) (node (lf 125907840311429) (lf 1103463281693196296) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 6789068426640514777096) (lf 16040911015) (lf 16040911015)) (node (lf 3408231) (lf 93464394514474) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630683653) (lf 100064618741814) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 1008906379606097974) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 137998776008726) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 8191020978444014092300) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 123154631475296) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424759972) (lf 1008916276150272072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1103496269055787046) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 855765297221992468) (lf 3195149) (lf 3195149))) (node (node (lf 117659959222406) (lf 1026906485403975708) (lf 117659959222406) (lf 117659959222406)) (node (lf 1548445) (lf 1053959968065929302) (lf 1548445) (lf 1548445)) (node (lf 1843297) (lf 1103503967247908926) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 8191183115727181119514) (lf 3309887) (lf 3309887))) (node (node (lf 8338730055520019054755) (lf 7822320306140008218676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1103489669972656136) (lf 1646665) (lf 1646665)) (node (lf 131407546245291) (lf 675614716802023432) (lf 131407546245291) (lf 131407546245291)) (node (lf 3252619) (lf 936849882932101176) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 1116994970222805003) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 900822187572265018) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1130496975293464602) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 7010456379322219577356) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 128651317035019) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 9150548943038434689100) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 1130514568553513002) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 8781587009179482718228) (lf 3162395) (lf 3162395))) (node (node (lf 50029859659795) (lf 8486322023603420708908) (lf 50029859659795) (lf 50029859659795)) (node (lf 1564857) (lf 136347495825498) (lf 1564857) (lf 1564857)) (node (lf 15369789603) (lf 16442392646) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 936838887815823396) (lf 3342667) (lf 3342667))) (node (node (lf 15369281669) (lf 963869282344288308) (lf 15369281669) (lf 15369281669)) (node (lf 13490495625) (lf 1103464381473275916) (lf 13490495625) (lf 13490495625)) (node (lf 1067481769849749676) (lf 6789167505832317108232) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 954848891969896476) (lf 114355115524166) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 548883) (lf 1053936880133685292) (lf 548883) (lf 548883)) (node (lf 12416491657) (lf 1116991672091082804) (lf 12416491657) (lf 12416491657)) (node (lf 1053955576127045770) (lf 134699570364428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1076488969238724782) (lf 7674728314962298044424) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1155085) (lf 116557561593940) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 1035930177333149754) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008921229322190992) (lf 1103483074781839396) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1126034063100707004) (lf 7674674273965792755724) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 7748434236364146507923) (lf 8412526031313100505116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 1026937270790029396) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 16845045808) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 828744799506333718) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 8634040091381441675308) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 1053968764158951526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 5460866824533992112136) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490139) (lf 936839987327451174) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 98964502642699) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 7896161326730020814902) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 1130507970007253012) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 5682263784414951669772) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980775231620) (lf 9329049690) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 963880277460566088) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1130496976098770982) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 8781343814799604269076) (lf 3252619) (lf 3252619))) (node (node (lf 954862087519248530) (lf 8486457122796149047324) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414162721943142426) (lf 117656200626262) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451415) (lf 1103503966845255736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359031) (lf 999881586957287446) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 1035922480751755308) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1130488177992351752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040039) (lf 666607517547266056) (lf 2040039) (lf 2040039)) (node (lf 3441003) (lf 101160975794224) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074084997) (lf 1116992772475125814) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 9150611981338590085174) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1130511268676403222) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 6272568601973985820684) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 9002857885867424645268) (lf 8634112164368642523208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 1103503965637296166) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 7231952420594004721684) (lf 3162383) (lf 3162383))) (node (node (lf 3825393673) (lf 1053928082228723740) (lf 3825393673) (lf 3825393673)) (node (lf 1564735) (lf 1117010363788755030) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 138001863196740) (lf 15101321425) (lf 15101321425)) (node (lf 3162439) (lf 6789149506826970382372) (lf 3162439) (lf 3162439))) (node (node (lf 55528894275589) (lf 900818889976905780) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852103) (lf 1103492968507588616) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 693629114103578632) (lf 131407411765419) (lf 131407411765419)) (node (lf 3473785) (lf 7674755362948341383224) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 1008916276754251848) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 7896161328929044070458) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 1130507970409906202) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 7453223273088327909388) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940553) (lf 136348770959472) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 112158642667596) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 1103503965905731626) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375389) (lf 693636810684973078) (lf 3375389) (lf 3375389))) (node (node (lf 85232590831888008332066826) (lf 7896044227642150830124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 9150612004428334268512) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 138004682096710) (lf 15772442819) (lf 15772442819)) (node (lf 3178833) (lf 6789167522324991524902) (lf 3178833) (lf 3178833))) (node (node (lf 1368103) (lf 1008905279020679220) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1130493675819008012) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 828737101985349640) (lf 69826572574823) (lf 69826572574823)) (lf 85769423388683)))) (node (node (node (node (lf 1138821) (lf 94566456066055) (lf 1138821) (lf 1138821)) (node (lf 101166211170440) (lf 8633913996089433210934) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336231399437) (lf 1130485979774369812) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583965233) (lf 909801896486158344) (lf 7583965233) (lf 7583965233))) (node (node (lf 81000834017446539126980612) (lf 1035945568885194763) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1116994970223247418) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 134701180829732) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 76971720097804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5704687637) (lf 810733703289798684) (lf 5704687637) (lf 5704687637)) (node (lf 16711622839) (lf 9150621005030519259220) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 138004682096688) (lf 15101305045) (lf 15101305045)) (node (lf 3506477) (lf 8191210135125922136086) (lf 3506477) (lf 3506477))) (node (node (lf 12684861581) (lf 1035922479141044268) (lf 12684861581) (lf 12684861581)) (node (lf 125907840311491) (lf 126452293828710) (lf 125907840311491) (lf 125907840311491)) (node (lf 65428391780423) (lf 630578717843881992) (lf 65428391780423) (lf 65428391780423)) (node (lf 3514795) (lf 1071947978161979430) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 963870385144250422) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 954863185017077814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 1130517865612050452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 666609713886167052) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 1026943867054456843) (lf 647185) (lf 647185)) (node (lf 1387139475112869908) (lf 963880278936961096) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522401300) (lf 1130504672680280102) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3350935) (lf 6272640663966070390804) (lf 3350935) (lf 3350935))) (node (node (lf 5838725143) (lf 8486466129995403804700) (lf 5838725143) (lf 5838725143)) (node (lf 9224227824150619963546) (lf 1008923972731666518) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105785658228184424664121374) (lf 1103489673596534846) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391803) (lf 6272640667264605274138) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 94566456623148) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 1130494775062216712) (lf 47833655337027) (lf 47833655337027)) (node (lf 2040009) (lf 6124994647185017716744) (lf 2040009) (lf 2040009)) (node (lf 3285391) (lf 5906153520) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 963872584167505978) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 1035927978309894198) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449862223) (lf 1130517865746268182) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 7453160222693544607756) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837190414745734) (lf 126451354222603) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 31339772698647) (lf 9150639012831959007304) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254830145746) (lf 1103483075184492586) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293455) (lf 828743701202665492) (lf 3293455) (lf 3293455))) (node (node (lf 5972860937) (lf 85770363600924) (lf 5972860937) (lf 5972860937)) (node (lf 11732696719070832476190) (lf 1117015860944044122) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6913040483) (lf 138001863344196) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 765702102512386084) (lf 3293511) (lf 3293511))) (node (node (lf 15369281699) (lf 918833288486420532) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 134699301928968) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224435015574619766954) (lf 738665110377365512) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3416479) (lf 1071957873766629432) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205138888510980100) (lf 1117002668079775816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 963872580879171642) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298487312) (lf 1103496268250480666) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905708437688) (lf 747674509863337996) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1812127763) (lf 9329164400) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 8486466160781729382484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 134702522892336) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522845) (lf 738672805482364950) (lf 3522845) (lf 3522845))) (node (node (lf 102265051635850) (lf 837764097147093036) (lf 102265051635850) (lf 102265051635850)) (node (lf 14161584323) (lf 1053965465624068192) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 1130525565817438282) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375445) (lf 7010591501604692099110) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120685952352403462) (lf 1008905280094470196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 134699570036748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 74772696662024) (lf 69826438324303) (lf 69826438324303)) (lf 810742500255236140)))) (node (node (node (node (lf 1138823) (lf 837768496066019380) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 7822320307239519846454) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 1103473178103300116) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 7674755336560062316552) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 1117010363385823243) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 9150503904843137646664) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 1103496268921569316) (lf 5839151123) (lf 5839151123)) (node (lf 991345) (lf 6272568606372032331796) (lf 991345) (lf 991345))) (node (node (lf 117108525670547) (lf 7896044218846057807900) (lf 117108525670547) (lf 117108525670547)) (node (lf 2039993) (lf 1053958869493825620) (lf 2039993) (lf 2039993)) (node (lf 14832803997) (lf 134702523007032) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 7674728322658879438870) (lf 3244337) (lf 3244337))) (node (node (lf 6375596059) (lf 9150593961442522431532) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 1117021358905032810) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400238163494748198) (lf 7453115184498247565320) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 7010591503803715354666) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409392645) (lf 1026920779927552054) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1008906378532306998) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1130493676490096662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 666609715362562060) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 1117015861950873696) (lf 647199) (lf 647199)) (node (lf 99517816152213) (lf 1035937872303833160) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 1130511269750145062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227913) (lf 765693303735009300) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 963856090620674076) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107373) (lf 1026938371241181270) (lf 12685107373) (lf 12685107373)) (node (lf 15034212566) (lf 1130514569895690302) (lf 15034212566) (lf 15034212566)) (node (lf 3522875) (lf 6789167515727921758234) (lf 3522875) (lf 3522875))) (node (node (lf 11476983971) (lf 819754096684089396) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1103483072902791176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 7231799291609604079624) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391859) (lf 882806686732550200) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7231862348606289805445) (lf 1035930178205564986) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 1116992771199991862) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 1130525562327777302) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 6125012663782550487052) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 128652189499498) (lf 5435957261) (lf 5435957261)) (node (lf 93696104703966975552176150) (lf 1117002667207360584) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135254830145686) (lf 1130511270018580522) (lf 135254830145686) (lf 135254830145686)) (node (lf 3227927) (lf 936830091722801172) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 8633886968994110799916) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 126451354222682) (lf 12819292335) (lf 12819292335)) (node (lf 6913024067) (lf 134703730999366) (lf 6913024067) (lf 6913024067)) (node (lf 3162443) (lf 90165859450916) (lf 3162443) (lf 3162443))) (node (node (lf 11611185285) (lf 8486457135990288580660) (lf 11611185285) (lf 11611185285)) (node (lf 12101460469257547055112) (lf 1103512759717183496) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726061) (lf 747672309632122888) (lf 15906726061) (lf 15906726061)) (node (lf 810733703893778460) (lf 936856480538820676) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 106507) (lf 1008918476045942860) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1053944574500356154) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 1130525562596212762) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056413) (lf 7453250294686092181516) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 6641602571436743295004) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 963886876946251860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 134703328297008) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 8781397859094644441110) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 9150485875051465343020) (lf 15944730714125) (lf 15944730714125)) (node (lf 1017928978064244931) (lf 123153758945376) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 195719848296484) (lf 1130525566220091472) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490133) (lf 7674674288259443916838) (lf 3490133) (lf 3490133))) (node (node (lf 15503646887) (lf 9150611980239078457396) (lf 15503646887) (lf 15503646887)) (node (lf 129206509478091) (lf 1103486371706159116) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361578709332299202606) (lf 7674674271766769500168) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 963864887317676076))))) (node (node (node (node (node (lf 548869) (lf 1008900880973791243) (lf 548869) (lf 548869)) (node (lf 12416508041) (lf 1053941277307781172) (lf 12416508041) (lf 12416508041)) (node (lf 8634004080183119200394) (lf 1130514566540247052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1076488969238724782) (lf 8191210127429340741640) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1269899) (lf 1117004867103031372) (lf 1269899) (lf 1269899)) (node (lf 1369121227842879504) (lf 9150611983537613340730) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1008921229322191048) (lf 1130496975964553252) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941725) (lf 7231952416195958210572) (lf 1941725) (lf 1941725))) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 1008922872280514644) (lf 8120639543) (lf 8120639543)) (node (lf 52232909905947) (lf 134704133701680) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162411) (lf 8781415873493153955862) (lf 3162411) (lf 3162411))) (node (node (lf 10537361557) (lf 963864884297777196) (lf 10537361557) (lf 10537361557)) (node (lf 55531042086981) (lf 1117018059967430756) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 138004682096728) (lf 15906676901) (lf 15906676901)) (node (lf 3391835) (lf 8781505954281794551846) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335435) (lf 98965375549492) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 900819989488533558) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 1103483073708097556) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 999873890375893000) (lf 2056437) (lf 2056437))) (node (node (lf 7526974222789667537028) (lf 126450683035659) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 954873079682203720) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 1103512761596231716) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 675621313871790100) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283269) (lf 9150503880653881835548) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629418) (lf 1053959967663145046) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701911) (lf 1130517868027969592) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473717) (lf 909809594007109654) (lf 3473717) (lf 3473717))) (node (node (lf 1843357) (lf 8634112148975479734316) (lf 1843357) (lf 1843357)) (node (lf 125908377182341) (lf 1130484879457419272) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 7231790284410349322248) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457383) (lf 1071950177185087530) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630814725) (lf 100063074762763) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458404) (lf 1008906380545622070) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 1103483073842315286) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 8781316788803793485836) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 125351842578443) (lf 1433745) (lf 1433745)) (node (lf 9002857885867424759956) (lf 1026930673720262728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 1130517866820010022) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 81368558469140) (lf 3244301) (lf 3244301))) (node (node (lf 1543675913) (lf 8634112140179386712092) (lf 1543675913) (lf 1543675913)) (node (lf 12685058221) (lf 9150639020528540401750) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018385) (lf 1130525565012131902) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 999883785980395546) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 8265042163909842763828) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 1130511267736879112) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307900137643) (lf 8191029983444245594120) (lf 130307900137643) (lf 130307900137643)) (node (lf 3375481) (lf 101160975908920) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 1116994971498381370) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 900822188511789114) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434569) (lf 137999044444186) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130743) (lf 7453178237092054122508) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187981) (lf 128652189614186) (lf 1187981) (lf 1187981)) (node (lf 135802102669463) (lf 9150593979034708475980) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 1103496269324222506) (lf 5973401685) (lf 5973401685)) (node (lf 3195163) (lf 999880487445659668) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 8633895976193365557292) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 8456634458) (lf 1548473) (lf 1548473)) (node (lf 15772475619) (lf 134705073340486) (lf 15772475619) (lf 15772475619)) (node (lf 3457357) (lf 90165859631140) (lf 3457357) (lf 3457357))) (node (node (lf 99517413499013) (lf 8265105214304626065460) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399305) (lf 1130485979237498892) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 7231889363602151653384) (lf 1957999) (lf 1957999)) (node (lf 954848888546885643) (lf 999913472794427462) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 548899) (lf 94565516541963) (lf 548899) (lf 548899)) (node (lf 1515685) (lf 7822257256844736544822) (lf 1515685) (lf 1515685)) (node (lf 1679437) (lf 1130525561656688652) (lf 1679437) (lf 1679437)) (node (lf 7584211025) (lf 882780299661443080) (lf 7584211025) (lf 7584211025))) (node (node (lf 42334217805837) (lf 1117009263874179083) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155862660497424) (lf 1053944574903140410) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1008921229322158224) (lf 1130504672546062372) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800671) (lf 828739303156154380) (lf 8523800671) (lf 8523800671))) (node (node (lf 1220629) (lf 8486313007608072929308) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 9150611997831264501844) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 134705073340464) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375405) (lf 828744800714293270) (lf 3375405) (lf 3375405))) (node (node (lf 10537312397) (lf 9150548925446248644652) (lf 10537312397) (lf 10537312397)) (node (lf 112713432342723) (lf 9150639029324633423974) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 5534653800828964536328) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 91265371258918) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597603) (lf 98965375664180) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 8486457137089800208438) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 137998641971220) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439))) (node (node (lf 139275) (lf 136347495645195) (lf 139275) (lf 139275)) (node (lf 29140480991253) (lf 8265105225299742343240) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257522516036) (lf 134701314867238) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293443) (lf 6272631656766815633428) (lf 3293443) (lf 3293443))) (node (node (lf 954862087049461892) (lf 954848890426392604) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911211163) (lf 8634085150467459645526) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 1130525564609478712) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178809) (lf 1071939182068957206) (lf 3178809) (lf 3178809))) (node (node (lf 2617548835) (lf 1053936878321745964) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1103472077786349576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892553) (lf 8191020976244990836744) (lf 1892553) (lf 1892553)) (node (lf 3457387) (lf 1071957873766367280) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221568645) (lf 100064618856502) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 1026920779055136822) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 134700241305622) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 675616913140924428) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433735) (lf 125352782102539) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 1035937872975020104) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1130525563401519142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 828743699994705940) (lf 3211535) (lf 3211535))) (node (node (lf 5972877321) (lf 9150638988642703196188) (lf 5972877321) (lf 5972877321)) (node (lf 69823216705591) (lf 1035951066443415642) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305041) (lf 1130514570298343492) (lf 15101305041) (lf 15101305041)) (node (lf 3211591) (lf 6789167521225479897124) (lf 3211591) (lf 3211591))) (node (node (lf 10773132750418740527108) (lf 7822338320538517733428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 1130514566271811592) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234498250) (lf 693629115311538184) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3539321) (lf 909828285704781880) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 1008916277022687304) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 954865381624414266) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 1130511268944838682) (lf 62128917192777) (lf 62128917192777)) (node (lf 1117028512710705334) (lf 738667310608580620) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1712273) (lf 8456634375) (lf 1712273) (lf 1712273)) (node (lf 135802505322663) (lf 1117004866230616140) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 1130525563669954602) (lf 5973401673) (lf 5973401673)) (node (lf 3440925) (lf 693636811892932630) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897477251082) (lf 837764094731173932) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 1026943868799320160) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1130517869235929162) (lf 15772442787) (lf 15772442787)) (node (lf 3211601) (lf 7010528451209908797478) (lf 3211601) (lf 3211601))) (node (node (lf 10846928735012479320070) (lf 1053941275965472820) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033081278531) (lf 1103473177566429196) (lf 50033081278531) (lf 50033081278531)) (node (lf 69826572574799) (lf 882780298319101960) (lf 69826572574799) (lf 69826572574799)) (lf 1116978477548142603)))) (node (node (node (node (lf 1204357) (lf 94566456066059) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 837769593765707830) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1130488178797658132) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 936823494653034504) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136398098442) (lf 1053959969877868630) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959857203) (lf 102263038017594) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 137999715713060) (lf 6107603027) (lf 6107603027)) (node (lf 1040505) (lf 936825694213242892) (lf 1040505) (lf 1040505))) (node (node (lf 46732801187861) (lf 819740901605031964) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 1035944470984310868) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 1103486374658949176) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 8781505945485701529622) (lf 3522861) (lf 3522861))) (node (node (lf 8117414155484147122316) (lf 1053936877918961708) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 1117019159881777254) (lf 125908377182403) (lf 125908377182403)) (node (lf 65428391780391) (lf 6789032397843495747592) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375461) (lf 828755793683021866) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409359877) (lf 100064886997046) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 8412679167994082541622) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8117504253868195217548) (lf 1130525562193559572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056419) (lf 6789068428839538032652) (lf 2056419) (lf 2056419))) (node (node (lf 253963) (lf 1053965465221333003) (lf 253963) (lf 253963)) (node (lf 11363446580124630417428) (lf 9150548940839411433544) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 117112149942421) (lf 1103486373450989606) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 6789149498030877360148) (lf 3449251) (lf 3449251))) (node (node (lf 5838921751) (lf 8634040082585348653084) (lf 5838921751) (lf 5838921751)) (node (lf 9224218816401005428890) (lf 8486529212276024311894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 105785658223678075989245982) (lf 1130511271360757822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440955) (lf 6789149501329412243482) (lf 3440955) (lf 3440955))) (node (node (lf 11476967587) (lf 1116987274044571692) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1130496974085505032) (lf 56630151028807) (lf 56630151028807)) (node (lf 136354878750920) (lf 6272568599774962565128) (lf 136354878750920) (lf 136354878750920)) (node (lf 3309935) (lf 114355115524144) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074183301) (lf 102263641817146) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 1053942375879884854) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027448523) (lf 134700241453078) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 7674521151578461880332) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 126452897923174) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 1053952272424058952) (lf 34638307680295) (lf 34638307680295)) (node (lf 122060220809366) (lf 1130504672948715562) (lf 122060220809366) (lf 122060220809366)) (node (lf 3326223) (lf 8781478922788425629716) (lf 3326223) (lf 3326223))) (node (node (lf 5973155861) (lf 1116978477951549468) (lf 5973155861) (lf 5973155861)) (node (lf 11732696719070564040734) (lf 123153758814298) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181475939) (lf 1130525565414785092) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 828752495148138532) (lf 3342663) (lf 3342663))) (node (node (lf 99517413499043) (lf 954862083089530932) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166948361) (lf 137997836812296) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444022773874507946) (lf 7674584199774221926408) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3383707) (lf 936856480001867844) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490004101) (lf 109960223506504) (lf 13490004101) (lf 13490004101)) (node (lf 11745452199) (lf 963872582355566650) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 1130517866014703642) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056427) (lf 765688905688498188) (lf 2056427) (lf 2056427))) (node (node (lf 3422773267) (lf 136348502573176) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 8634040113371674230868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 138001057775664) (lf 6510288981) (lf 6510288981)) (node (lf 3178789) (lf 6789149499130388987926) (lf 3178789) (lf 3178789))) (node (node (lf 837755303000948874) (lf 7822320301741961707564) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15235326147) (lf 9150639026026098540640) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 1130534361910591562) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391829) (lf 7231952430489609371686) (lf 3391829) (lf 3391829))) (node (node (lf 12282290339) (lf 9150593965840568942644) (lf 12282290339) (lf 12282290339)) (node (lf 99740291179273090748661770) (lf 137998104920076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291503) (lf 7231952413996934955016) (lf 69826438291503) (lf 69826438291503)) (lf 819749699509993516)))) (node (node (node (node (lf 1204359) (lf 954862086109429812) (lf 1204359) (lf 1204359)) (node (lf 32438747488291) (lf 7896107283534492270646) (lf 32438747488291) (lf 32438747488291)) (node (lf 121510062301387) (lf 1130494775867523092) (lf 121510062301387) (lf 121510062301387)) (node (lf 811059) (lf 909801897425715208) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 117656804900950) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550840499) (lf 918844283602698312) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 1130517866685792292) (lf 6107586627) (lf 6107586627)) (node (lf 991329) (lf 6789077440436839301140) (lf 991329) (lf 991329))) (node (node (lf 117110136283283) (lf 837755298638151708) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 1117009263874408532) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 138001057890360) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 882787996242837526) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 1008900882987483180) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 136347898544240) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911075) (lf 7674476113383164837896) (lf 16040911075) (lf 16040911075)) (node (lf 3506533) (lf 828755795830571050) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483134469) (lf 1053942377423388726) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1053942375477100598) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 1130494776001740822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 7453151215494289850380) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 1117015860944044043) (lf 647215) (lf 647215)) (node (lf 103916265447573) (lf 109959619231816) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098995421161226388) (lf 134701315047462) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293449) (lf 6789167512429386874900) (lf 3293449) (lf 3293449))) (node (node (lf 100065692762246) (lf 8486529180390187106332) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685107357) (lf 1035945569556414550) (lf 12685107357) (lf 12685107357)) (node (lf 15034212558) (lf 1103496270666399806) (lf 15034212558) (lf 15034212558)) (node (lf 3211583) (lf 7010528444612839030810) (lf 3211583) (lf 3211583))) (node (node (lf 15235080355) (lf 7822257255745224917044) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 1130504670667014152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545429098538) (lf 675614715594063880) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424627) (lf 7453367412465659838520) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1105927) (lf 1053944576446644282) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 100064014762038) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714443) (lf 1130534358420930582) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 6272586616372495335436) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 1117021358502264843) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957911) (lf 954875277229064268) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 134701583482922) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326231) (lf 81369766608916) (lf 3326231) (lf 3326231))) (node (node (lf 32437673631771) (lf 9150395803058917769260) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911309487) (lf 126452293746778) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181459523) (lf 138002265882694) (lf 7181459523) (lf 7181459523)) (node (lf 3195211) (lf 828752497295687716) (lf 3195211) (lf 3195211))) (node (node (lf 15369347237) (lf 954862084565925940) (lf 15369347237) (lf 15369347237)) (node (lf 12101460473106039078920) (lf 1130534357481406472) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906676941) (lf 747672310840082440) (lf 15906676941) (lf 15906676941)) (node (lf 810733704162213916) (lf 8191291225207982391364) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 221195) (lf 1053954472319729740) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 102262098313274) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 1130534358689366042) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056381) (lf 765688908372852748) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 7822194192156302082076) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1008922871206723668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 138001863180336) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 765694403246637078) (lf 3227943) (lf 3227943))) (node (node (lf 156132597514260) (lf 900814491930394668) (lf 156132597514260) (lf 156132597514260)) (node (lf 1613893) (lf 1117015861346893920) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 1130534362313244752) (lf 15369789637) (lf 15369789637)) (node (lf 3539285) (lf 828753596807315494) (lf 3539285) (lf 3539285))) (node (node (lf 8486322024707295297670) (lf 1026919679543509044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 1130507969470382092) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 828737104132898824) (lf 131407411994831) (lf 131407411994831)) (lf 963864887586111532))))) (node (node (node (node (node (lf 286731) (lf 1008900883859898412) (lf 286731) (lf 286731)) (node (lf 1515687) (lf 1116991671688364084) (lf 1515687) (lf 1515687)) (node (lf 1053955576194228362) (lf 1103496267310956556) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407344681134) (lf 882780298453483528) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1400971) (lf 112158642372619) (lf 1400971) (lf 1400971)) (node (lf 1369155862660497452) (lf 8634112156672061128762) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8265082710607389065360) (lf 134701180649508) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941693) (lf 828739301948194828) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 7379508363183486566428) (lf 12013756563) (lf 12013756563)) (node (lf 8120639541) (lf 9150593983432754987092) (lf 8120639541) (lf 8120639541)) (node (lf 52232909840411) (lf 138002668585008) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 82468070096918) (lf 3195179) (lf 3195179))) (node (node (lf 10537361549) (lf 8265105209906579554348) (lf 10537361549) (lf 10537361549)) (node (lf 97926090784102505085681668) (lf 125352782200932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 1103512765488545886) (lf 15369543845) (lf 15369543845)) (node (lf 3440987) (lf 882796791127900198) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597579) (lf 1116991671687872523) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 9150503894947532996662) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 1130504671472320532) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007267) (lf 1071931485487562760) (lf 2007267) (lf 2007267))) (node (node (lf 7527046280383705464964) (lf 128649974726667) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 9150539933640156676168) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1130534359360454692) (lf 14430134419) (lf 14430134419)) (node (lf 3219847) (lf 6272586620770541846548) (lf 3219847) (lf 3219847))) (node (node (lf 810733704834072708) (lf 954848888949997596) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814629402) (lf 117655261102166) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701903) (lf 134702523154488) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506485) (lf 936831191771381782) (lf 3506485) (lf 3506485))) (node (node (lf 1843345) (lf 1035922479812231212) (lf 1843345) (lf 1843345)) (node (lf 8412670172896167502018) (lf 1103464381204840456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 666607516339306504) (lf 1892581) (lf 1892581)) (node (lf 3359083) (lf 1071950177185234986) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9463472261) (lf 100064887177270) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458380) (lf 8486529194683838267446) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 1130504671606538262) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 5682272791614206427148) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 125353654616164) (lf 1695889) (lf 1695889)) (node (lf 9002839869819446395028) (lf 9150611991234194735176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 134701315194918) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260685) (lf 909808493555744788) (lf 3260685) (lf 3260685))) (node (node (lf 3825393685) (lf 1035913683719208988) (lf 3825393685) (lf 3825393685)) (node (lf 12685058205) (lf 1117010363386036310) (lf 12685058205) (lf 12685058205)) (node (lf 123710025212113) (lf 1130534361105285182) (lf 123710025212113) (lf 123710025212113)) (node (lf 3547567) (lf 999883785980543002) (lf 3547567) (lf 3547567))) (node (node (lf 55528894275619) (lf 900818889037381684) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964805) (lf 134699301781512) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962059) (lf 8781325793804024987656) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408249) (lf 999900278654812216) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 102263910547514) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 9150503897146556252218) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1103483074110750746) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 6789140486433576091660) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940557) (lf 136348502524016) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 9150621000632472748108) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 1130517867088445482) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277083) (lf 1071938082557329428) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707987) (lf 819749697698054188) (lf 50031738707987) (lf 50031738707987)) (node (lf 12752224440) (lf 136347898544218) (lf 12752224440) (lf 12752224440)) (node (lf 15504007363) (lf 138003608223814) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 936838888352776228) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565637) (lf 963869283820683316) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362699776136) (lf 1130488178260787212) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129856929895) (lf 7674611221371986198536) (lf 62129856929895) (lf 62129856929895)) (node (lf 954848892238331932) (lf 122052099637318) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987273641295883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351817) (lf 837769592289312822) (lf 1351817) (lf 1351817)) (node (lf 44535388921925) (lf 1130534357749841932) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210993) (lf 8191237149027105013768) (lf 7584210993) (lf 7584210993))) (node (node (lf 80999653353768227677749252) (lf 1008923973335646294) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369155862660481040) (lf 9150639005135377612858) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1008921229187940496) (lf 1130507971080994852) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523735103) (lf 8781478918390379118604) (lf 8523735103) (lf 8523735103))) (node (node (lf 3557007381) (lf 810733702350274588) (lf 3557007381) (lf 3557007381)) (node (lf 136901614297269) (lf 1026937271729553492) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224209946) (lf 138003608223792) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440941) (lf 8191183113528157863958) (lf 3440941) (lf 3440941))) (node (node (lf 12684861589) (lf 963864886713696300) (lf 12684861589) (lf 12684861589)) (node (lf 117111478853827) (lf 1053968765098475622) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808365639) (lf 6051162634893771505672) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277151) (lf 936839987864404006) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 837769595577647158) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 954863184077553718) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793800333) (lf 1130514567077117972) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 139271) (lf 136348770959450) (lf 139271) (lf 139271)) (node (lf 31339638464533) (lf 8486466154184659615816) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522515988) (lf 137999849750566) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3318163) (lf 738671705970737172) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957683957892) (lf 9150539909450900865052) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227824150620029098) (lf 1008923971792142422) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451359) (lf 1103512762938409016) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227961) (lf 6272631660065350516762) (lf 3227961) (lf 3227961))) (node (node (lf 2885984291) (lf 1053936879261270060) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1130493675550572552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040037) (lf 8781316786604770230280) (lf 2040037) (lf 2040037)) (node (lf 3506539) (lf 107756837699632) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000375941) (lf 100064887291958) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 8634112154473037873206) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 137998776188950) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 6789077436038792790028) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 125353654730852) (lf 1695879) (lf 1695879)) (node (lf 34638441930791) (lf 1035937873914544200) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 1130534359494672422) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 7453313349478921994260) (lf 3244303) (lf 3244303))) (node (node (lf 5973155863) (lf 1053928083168247836) (lf 5973155863) (lf 5973155863)) (node (lf 69823216705567) (lf 1053965465221333082) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709958095056) (lf 1130517868833275972) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227975) (lf 7010528450110397169700) (lf 3227975) (lf 3227975))) (node (node (lf 11611185315) (lf 918833287546896436) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 1103496267042521096) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234498218) (lf 6272631650169745866760) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3187075) (lf 936849883469054008) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899020805) (lf 109960223391816) (lf 4899020805) (lf 4899020805)) (node (lf 4228243495) (lf 8634031091878768312378) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 137999044624410) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 6272640659568023879692) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 9060728944) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 963886874530332756) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901719) (lf 1103512761998884906) (lf 8120901719) (lf 8120901719)) (node (lf 3473693) (lf 8191048005539336503318) (lf 3473693) (lf 3473693))) (node (node (lf 85232590957989897410068490) (lf 8486340038001930223660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 1035951067114553440) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 138002265997386) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244369) (lf 7453250308979743342630) (lf 3244369) (lf 3244369))) (node (node (lf 10847144907794593103878) (lf 98964502954036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 1130494775330652172) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 74771488702472) (lf 69826438324327) (lf 69826438324327)) (lf 1116978478823964700)))) (node (node (node (node (lf 1335429) (lf 94567329153068) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 9150422830154240180278) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495239061920104460) (lf 1103472078591655956) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 74772696842248) (lf 974931) (lf 974931))) (node (node (lf 95117487743109) (lf 117656804786262) (lf 95117487743109) (lf 95117487743109)) (node (lf 3557187619) (lf 1116994970625966138) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 1103492970386636836) (lf 6107619411) (lf 6107619411)) (node (lf 1040497) (lf 1071933684510818316) (lf 1040497) (lf 1040497))) (node (node (lf 83418980840616371454885892) (lf 9150404801462079504412) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515701) (lf 1053958868554301524) (lf 1515701) (lf 1515701)) (node (lf 15101304989) (lf 1130507972423172152) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 882787995034877974) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 94566456442924) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 1117021358502314090) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 7231754255613330292744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 855777391849898026) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483101701) (lf 1008906381149601846) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 963870383332311094) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707800064226900869260) (lf 1130534358286712852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056403) (lf 7010429357724455305228) (lf 2056403) (lf 2056403))) (node (node (lf 253959) (lf 1053965467436007520) (lf 253959) (lf 253959)) (node (lf 1387137825643986964) (lf 963880279876485192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 1130507971215212582) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 747678906701889556) (lf 3178761) (lf 3178761))) (node (node (lf 47832447049751) (lf 963856089681149980) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548475) (lf 1026938370301657174) (lf 1548475) (lf 1548475)) (node (lf 123710025162959) (lf 134702925660222) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473723) (lf 8191102050933888303130) (lf 3473723) (lf 3473723))) (node (node (lf 12013838499) (lf 8412535051706494795828) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 134699301601288) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 675614714117668872) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 8191210153817619808312) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 102263910252602) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 9150639002936354357302) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 137998776336406) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 675616915825278988) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 126452293746699) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 1117002666804641864) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951382) (lf 1130507971483648042) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195157) (lf 882786895523250196) (lf 3195157) (lf 3195157))) (node (node (lf 5973155849) (lf 7822230229749414133804) (lf 5973155849) (lf 5973155849)) (node (lf 12819325111) (lf 1117018059967332442) (lf 12819325111) (lf 12819325111)) (node (lf 6778806339) (lf 1103512763743715396) (lf 6778806339) (lf 6778806339)) (node (lf 3457353) (lf 855774093315014692) (lf 3457353) (lf 3457353))) (node (node (lf 125906229436579) (lf 8265096207105371308084) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852041) (lf 1103503963624030216) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726117) (lf 738665111585325064) (lf 15906726117) (lf 15906726117)) (node (lf 117656804573195) (lf 107758045675588) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 13490069641) (lf 109959619084299) (lf 13490069641) (lf 13490069641)) (node (lf 12819226795) (lf 1008908577555562554) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461164236816) (lf 137999044771866) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056379) (lf 6789167508031340363788) (lf 2056379) (lf 2056379))) (node (node (lf 5570256915) (lf 136347898544139) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 963886876006727764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 134702925594672) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 747680006213517334) (lf 3195173) (lf 3195173))) (node (node (lf 102264984453258) (lf 8486403088396713525292) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161633475) (lf 1053965466563592288) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 134704133767248) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424597) (lf 828753595599355942) (lf 3424597) (lf 3424597))) (node (node (lf 12282355879) (lf 1008905281033994292) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385855918090) (lf 1103483073171226636) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110620845065368920025317422) (lf 828737102924939272) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 837764092583575559)))) (node (node (node (node (lf 1335431) (lf 954862086377865268) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 900819987072614454) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323595) (lf 1130496974890811412) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 936823495189987336) (lf 679987) (lf 679987))) (node (node (lf 112711552835717) (lf 117657073336406) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170915) (lf 7896161336625625464904) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 134701180977188) (lf 14430150867) (lf 14430150867)) (node (lf 925793) (lf 7010438369321756573716) (lf 925793) (lf 925793))) (node (node (lf 99516339626117) (lf 7822320292945868685340) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576115739) (lf 116556689178708) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1103492971728814136) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 936831191234428950) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 8486529189186280128556) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 1103458883646619656) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 630578720528236552) (lf 15504007335) (lf 15504007335)) (node (lf 3539301) (lf 8781478934883053535274) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630618117) (lf 1053942375476805643) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1116992771199811638) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1130496975025029142) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7674512144379207122956) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1117015862219309152) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101716973625493) (lf 1008916275210747976) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 137999849930790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 7010528441314304147476) (lf 3326217) (lf 3326217))) (node (node (lf 117657878806662) (lf 1026906484464451612) (lf 117657878806662) (lf 117657878806662)) (node (lf 1548469) (lf 9150621006130030886998) (lf 1548469) (lf 1548469)) (node (lf 123160269340878) (lf 1130517868430622782) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244351) (lf 8781415875692177211418) (lf 3244351) (lf 3244351))) (node (node (lf 12013887651) (lf 837768492777685044) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 1103486371437723656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545428901930) (lf 7453160220494521352200) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473779) (lf 7674728341350577111096) (lf 3473779) (lf 3473779)))) (node (node (node (lf 73735) (lf 1053944576715079738) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 1116992771602710582) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1130493676758532122) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 693631311650439180) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 1117021359777448042) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 8265096220299510841420) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 138000118366250) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408153) (lf 999880487445512212) (lf 3408153) (lf 3408153))) (node (node (lf 50029859676187) (lf 810742499382820908) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015844192430) (lf 128650377511002) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772459235) (lf 134704133701702) (lf 15772459235) (lf 15772459235)) (node (lf 3244363) (lf 8781478931584518651940) (lf 3244363) (lf 3244363))) (node (node (lf 12148056197) (lf 9150539922645040398388) (lf 12148056197) (lf 12148056197)) (node (lf 14027399365) (lf 1103463281961631756) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 8191102041038283653128) (lf 15906676909) (lf 15906676909)) (node (lf 819740903416971292) (lf 999906875724726340) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 352267) (lf 112157702848523) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 102263037837370) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 1103473179177041956) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007277) (lf 828739301008605196) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 7895981168451274506268) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1117009263874228308) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 16442245168) (lf 6510288969) (lf 6510288969)) (node (lf 3260711) (lf 7010528442413815775254) (lf 3260711) (lf 3260711))) (node (node (lf 156132597514252) (lf 918828890439909420) (lf 156132597514252) (lf 156132597514252)) (node (lf 46734412161093) (lf 1035953266137808996) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789605) (lf 134705073340504) (lf 15369789605) (lf 15369789605)) (node (lf 3359063) (lf 8191183122324250886182) (lf 3359063) (lf 3359063))) (node (node (lf 12416508069) (lf 1035926877858742324) (lf 12416508069) (lf 12416508069)) (node (lf 129206509461699) (lf 1103489670241091596) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994799) (lf 8191183105831576469512) (lf 131407411994799) (lf 131407411994799)) (lf 94564040146951))))))
set_option maxRecDepth 524288 in
private def p33002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98c854c06321191a3634686f8a14b09ec17c4d31a13e429c63e8d31059a0104689820f17ba037402f824b19e2098403f8083212a08ec1ad83630ffe429406986a3087e1be48469097032e333c1758c5ca14f061c40950a581ba420e38b82849a63427c0208d13041e2f7406e805f049633c4130823b0cee420c1af836304f634c466781b1050a1c5c35186f903da0b4c62e813d01f2054461b50a3850a40cc0f650a18f9e1be284fd09b008142763e886e4a13719f433c86770cea096412e808704ee424a84ac0410cfa19e433b867501820314072825904ba424e0da823880833fe467880411a2608fc60780e51ff233c46898041047e303c041823d194e01441b18d310146063461b81551b0942468428d75204f3624809c4410de926862068425084235ac6ac8d7d00ca110c1b583c512d2362422d853d0a82150c2619012930b1f3c3a54969888601940cd80bf0d961b3c35186ab0ed61d3c237852107711ef605f87bd0da5204e33b8801810a05ca3ffc6390c5a01a403582f921051b5e07c813c8d1b1f3c35b40b58fa21b5a020cff919e219dc020896d0cea265410f88010ffe02d403f86370c5a1a34409835b1a2642246be900909a6050a409c68d1ff2409c678468d98ba3fe46788677008225b433a8995043e1ffc05a807f0c6e18b468990891afa40246c48d6b09ba132c4c24041816a3fe4678807f0cee19d4020881312e626bc10f89a104f60d6c6678d1312d242246be900906c63624698868d05a6317283ec7d50f7126867fc8cf100823fe4678867712e619d44d7821f102601fc05a8d13211235f431b862d20123624842908d1ad6268462e84dd0996263a7fcc6770cea25ae04390908083010405a807f1ff23624813825f04f6333c689806312d5409e03f80b50cee0d7c16682eb199e018c0d8826903da1be435187171a2626841424ff980fe010405a8677210a1a341af82cd05d6333c03181b104d207b437e86ab0d9e02fc4d0c0d500d2344c84480d901ba35f46078bdd0106011c03c80d308f2029a346d0850cea0324068825f04f6423c6678d1318fa018c8468507211203643468d74930f1084203468d880e35f42108c0e808301046c48c5d00c202d4346825f04ee344c678807f12d7422437ad0091af91a3662e867706be0c443468d308db30224813468d829e3612020cc5d00c202d483e867d0cee18e431290850a561a34040850718fa02140bb9095002a00a407780fb19e230dc4b5835f059a0c4409c8d31058a1b640f486a3194e1bd40d782af008207324b5c0850cee05cc05a825f1a26423406c8187181d1ef60f686b58d5e1c02346c5230a56147c83e89a10cee19d431b862d1aea022484a84dd19e2261c4b5898b0aaa16ec3d586b50f7a1a348498c7c8d1b1414191868d1ff11ea63e987a8a1331c0405f86af0da5423e33b908ea12b19dc33a909184ee08d2480d0091b1102d6689867712020d7c16680b9016a02c433a82850e2e1c6435186a70df21d2c3619095019608d48488cf11b12115c22d8d7d1aea02dc66782eb18ba065c63e8173030a061c61b8c0f082200ec04940b7817202dc84bc1b103d9425616680bb017202dc84a8c7d032e066c62e8d8905d615048048ccf098635f40f68d851ad600341e583b8a12b021484a90910a7a3622480c0c901a209ec13b9091199e344c6788d89036214f405c80b5016242541428c7d0e2e1a8c38281a5044205940ae8900a12b19dc849c1a502e5424633b819f0336317463e908f820205da846c285017e422e38b87cf0d95422607082850e2e1a8c36580bf088635aa843c04f014542162278d6aa10719dc066835ea10319dc83fc0c506bd41f62d7907ba0da41da83cc697136941de4da8697136141d633d86370c4a0e6c25c507383c240e2838c67720df02140bb506d8d2a1a6c4d9506b8c8e0e5c28c84b8a0bf417c39850698c8e19ca833c16102f91c863e98720a0cb192414d82c4a0c7199432183130ce541860db802e8e571f54395505f8faa1c7a82ec495095d416e09a82d8a0b31ef431049a38dda1dde3e487768f071e0c3ea86ea9343268c34b89a0a0af1dcc82ac7d50f051dfe3ea877ea0a70acc828c6ed0e471f24391504f892e1432826c029005615ba825c65f09d204d4266504986861a2a823c2770461123e13a8232890b1214063848ea08b138424984aca087005401583a8a0830cc48188087036a09dc119503f8a2606a281ec515035140ee15d80fd024d40e63248317067e0b0a81bc0f9024d40d614490338df21f3c38b43358cee0cec19a50318cee0cd2817c3410d1540b606381a8a057019c0748078a0530ce414e82c28373032c067802e836f06dc0dc8640a04f116c20550258cc614ea811c45f01a5408628a8438a03f03a40d4501da012402a80dc0f90251406628a843ca02f152c22b848ca02b19d433b8a90a0270ee423790118e96403e3e7876a89b7136c31884d4a01b1534345500b979a141c5ec500581120dc480250098a96115c29e500780ce03ac1f08078a00b106c22a8402a00714741a4868aa00314743454fff837608c27fec3eb0b7d1e5e3e987969ff714543454ff98aaa18827fbc47d0906034a084c10902e13fd625084a3005d3fce0dd827503f93fc62908fef892e142a7f6c4e708ce0f627f5c46908da2b921ecc3b707b1) (ReplayFast.packedGroup 6 0x262e1f28d7a92bf0384057826707c225641f28cc492b306c40f743e181c202cc05787010d5e1d4c1f083e51ac10f861e183bb077e0dac2628d7907c2354a056c201008232bc031827121be25644af80d519ea01a48738cd1036202b402390db1a0e01e41e1898b1a1e434c0f787010d5e1d4c68083bf21bb1314685498b84e2018c4c587530d5e1c0486e498ba1be018c4c5845b1a02340c2cb90e986de0eea86dc04700d20fde1f28078815b32bc8738cd10362423c63280d5015a09c40318bb901be341c1b190090426343c02883f70d4e1bec86e43f78106437c383875d21b6261c68185b90a0e088c1fb823b216f10340534987810619d44c34cf5988633d45dc814b216d33d6621821119ea053c68550e584362a2285ec36f09960f024afc95901060804657804121ca439c66890e901a243ac4af90bca1d706c4138806321ba423c63290df04e2018c37e87010d561abc3678753017e066c68790091316341a874c201195e01044ac90e719a206c404190e521be09c403186770cea18e431a862d06be0c4416687ff01ca0be40f680d3211e1bf463286ab0d9e02fc0cd8d0f08b616946808d030b2e16e4543816516b1439e04190df195e09c403186770cea09dc11a824b06be08e418882cd002e007c0d580e5042607b438080790d5e0f0c1f1875319fa34041b585970775439633b867500fa01fc6328cd120e209dc0148238a17b310c86f827100c602fc36786ab0dfa42f4870c0630cee19d40f690970356334413b8238a17b0b4c85bc36319e9257e85390bc92b3010486f8201195e09c4031867721362fd47fc807b19a2257c4ac90e1017e0d7c06890b7188642f40cf88131a1e438e0d2853ca16f06c41388063211e3194680819b0b2e343c0f79009216e341a870c1b104e2018c36786ab0dfa43760f790d38b2e34024acc95f21363fe46688bf5040232bc02080d717720d8c869820f19ea2fd433e86390c4a0b0c64482411a02165c4b1830112b1434e31a862d0b49257e100804121a6341c657909b1ff233440d8827100c60b340f686fd0d561b3c37d86a70eba2fd403d90df0c7218b44af80bf01ae2ee486e821105f1437e2288d00a1bb423c632806921363fe46688bf500f618dc316900901da343c86d835b01a6008c85650db88a611546818d010b720dbc28383f892bf257c8478c650336402468750d3995e426c7fc8cd1036209c403182cd03da1bf435586cf17ea01ec06d8447017e257c8478c65033642dc687508f810a423a85bc07b088e1c0435787530df61a9c3ae898b08b6340c68085b9082242ce1b783f49317111c03185410986342c68083cb0b2e0efa4afcc43217a41c407d8c230292342a100c0410cee09ec4af909b21b608041af831105d607ec4c58cf5188642f44098185216d262e058826d00fe01ac4c5823f21be0a1438b87190d461a9c38286c32166402407690c301a6204c0c2845502f2023c001803b044616e461750b3935a18446298197040631d464e881302f2434a4d6c675134e43744d6498b97f22f940cb8be7102606140a38be08403010486d895f213609ec035867706c60d7c17581fb216643845fc8be5131608f45f5820102962e824c5cbe500c209b403f86750c6e18b486f90d7181240240768c0d01a611546028c0309ba16e4265898aa1c308fc85a843f088e114c86f80d301da069c29e8d7aa1bf19d440b880b0bde202286ec5ef136542ce6218cf5029642ca85ac07f047e036485a50db92be426c7fc804119a22fc486e80d900f609ec33b836321b60d7c66a82eb187e42d40a58243176a080464250dd92be426c7fc827b0cee0d7c18882eb19aa30fc85d8813030a323286dc44708a6339c8048ceca1b303bc079907118c5435e07084472189435614580bea1a7036401e90d1811e0a14867c6c3219b1f4438c50cb8112115406950c98db6431e3e186ce92bf080c4af50c5817e1844145c6d305161c76357871ca187430463d819f187143060cb819b18b542fe00283baa16b099c846806100ca313a84fc07d00fe318a60cc0e101ba2f424afc27b010634c403580410cfa19e433b86390c6e189412a909f06be0b7c17582c301ca034c8539087021642d460c895f21820abc66a8c4719ea31a413690bea18318e431b810b1846304c60a8267217f065c85f495f8cea257c4ad81fb0bde256285fc07d087e020c31b863500c2423407080dd2182051c69290bf1779430604186370c6a2e9461990bf808e115405381b908560dea85ecc65032e310a85dcc63032e30fa85ac67d0cf2095484390b9216a306285ccc4319ea42de0a38c22a10f020c0c69086a16b020c11e8c3f19aa42d4051804f191942d60c68c8d828e307a60cc67d0cf209540418c3b191a42d4051818d183142d60278c19828e3062859c209177142c626581388dcf1ecc373509f84f619dc0fa835e9a6319dc33a90b0808319f433c86770cea010484f80831a62425413d8255216306ec11c50959a62329c66781ad00c6010411d867d0cf219dc84a80b10172344c12a827706be42be16690a2a06740cc14250959a2634c4667909f0106010411d867d0cf219dc33a86390c6e18b412a82770472007c014907118fa01f484a90ab01c235f41b1900906be0be4856c4d3027d425633b82770cea427c0418239003e425421f80d2a157)) (q (ReplayFast.packedGroup 6 0x32ac4d6c59719bd26a607380510145257e84d8069008e257a4d2c07f00c606c44ac822312df1bec145c7d10e0d057686386fc815f018c4ac4099a11e010405682010c6a18b42d2815d0516026405785ed847a08ec03f90db04ce19d43088a870506086c5c78b5912de17b40738987134a02fc0b2852f201231ea4d2c08300fe436c36686cf0d4e1aac3ae86fd12b232fc6608c8106de0fd402890b692df01fc86d8cc51ac231d44ac845121fa1bf2057c6770cea43945c540998516057403f820121b618b431a85a5211e01040568267013231840d889590df21bec35186a70e2e1c1c11185b918e2261c63a80e10c22437a04cc67d0cf2057410a896f04aa0a2c03f80af0402436c31686350b4a01040568267134a26a44d680990c222a1c6628d6103622564228820f0df6306435390ab0e0e059411190358bd22d7204cc083211e099c33b867521da2e2c5ad8a891726026487580a10be6306420380d121a526b603f86771ada43fc66080e10c2242ac5ad81651511269633e867902ba08544b78255051601fc057820121b618b431a85a5211e0104056826701ce261c87f89a9198206c44ac86fb0d4e1c1c1118221135a43b487589a4935b17a45ae820f02ca2f3406e90aa935319d42dc860f171526966608bcd12b2037481a496f840218b431a85a5134a0102145c0af015a01044b7828b088e114c2288d61132740246b3496f80d218dc31680d501c2037406c8c091742402403c801521590a2e84d815d00fe080486d862d0c6a16948478041015a099c14580c5018e25bc0d3823f0a7a43a2145d09b02ba02bc100862d0c6a169484780ad0082264c14589a5047e300c5f38c090c220f3487690eb1741269633a89a5135617a44d6499386c6436c84782670c6e18b4312900921d208fc4c989ab12ee19cc26989a9131214ac2758d80a1d301fc5f78be7181a43e44ac496f84ce19dc33a899312de26944d585e921a5057610090db008202b4133815d049632ac66f8bb508a2037487d8bf1220643a2882c6cb0f9e1b0287dd10502ba08041258bb519be020c87d83cd0792339c66d80e70856014c053510582ba08041258bb519be426c87d9103879e33a2125c6770cea021c13b82350496426a0aec0af00d219dc33a815d010e09dc11a82392136005c4afc0e300f10576057820121b618b431a85a5211e010405682670cfa19e484f8cab18c6337c228895f01d643ac0ae820f04aa32140d681ef0df21a8c38b910117e203641218288a203020c02380a282bb099c33e86790cea083c12a8c85035a07bc37e86ab0d9e2a1c0ae89450bd225220aec15d02c202fc1418992950f19dc33a8a8b0bd22a1a876c67716b62a240b08946a1d701a403c867d0cf6011c024819492bf010466f80af040218b431a85a5015a339c3088acd079633a2057c20121b618b431a85a5008202b413383c3015e426c7fc895f17e232ac66f80d908a243a45da83e519ce184487650e98066262c03981ef0d6e0034351874b0775257e84780af21360f0c100862d0c6a169402080ad04ce19d4874895f21d6440411f89a5135617a44d35101a1b62fbc6018ba112b211444c5495f81ba03645d0900912bd43a614580e101b23022057c3c3040218b431a85a5211e02b402080af0496427c87d90e918320a2a874d0e9130f11544c350e984ce19d487f90e901ba2eac5e6901d0b722d6287fc44d08a23572874d0db0cee19d48748cbf18de35744ac85b90dfa2a1c5ac90fd8d56059487a50e9a1fa2564380898b0d5e2f343a990e8a1fb19dc33a8c61198216e41b78a8716b20eec0b286b38eaa02fc35986d493171be438086a30d5e1adc3a9898aa1f70804125808321b618b431a85a5211e010405682671956337c5da845101ba43cc07390fb01a2261c671836f07761d2c3a986a30d5e1adc3808073000607ba87dd08f18c6427c034867706be034c166845703e233b487cc6fd033643de35590f58d9e02fa125c0830cee19d413b823506be092c1708212a1e730641338677213e318c66f8ce7176a11443088b5b1512059485fc0bf0d961b3c35186ab0d6e1d3c4c5d0bf00e502be04182010c5a18d42d2908f008202b407180af21d60f944c590eca1e31f0c3a750d3a11e19dc1af82cd051a1c5c35186cb0df202fc0f890d2a1df092c11a50ed8cfa19ec31c86370c4a084410783e30b660b0c25c8b9113fe2c4418384fb1a51262e1e190db00d2099c33b86750c6e18b43088d6119ce114413b898b0472134c014813ea1d70f0c1f2828aa1cf1c043c88752851701fc86d862d0c6a169413383e10516256437c86fd0d461aac38b86cf21be18446b08c751af611440cd80bea1bf19dc33a8b8b1512086c144428b80fe099c33b8675198a318466684470c22066c5c58a89017e086c14550db80c6019465f43e180fe099c33b867507c2111c3088b8b16b62a2410d82890e2e1a8c36586f9017e2564869c16518c10f866628d6112b2114486d40af81c6020c1e18201008202b413380af016603841f090d307ca33146b0895921b71c04357875307760efc1b784c31ada116c2a050d3a012262e034867719ce33146b0827706be034c166845b03e235b4380836f0d5e1d4c1dd43e181c202bc04182670cee19d44af898b07c20f946738cc504ee35e60f78cf5835608e24afc0e112be) (ReplayFast.packedGroup 6 0x18405f90c90271026612582010646330402080ad013232fc2288c3d00c22e0c133821901a209dc4ad8cab216a01fc5f780bf130e1b2c66286a30c2242da125c24b013201040568267040219d431c86350c5a018c1b182f9043203240688277071a102c2d2802b06d20dc483885ed189e312c61f84510b2e256438086af0ea60eec1e38c568bdb427c03182670bda335468e8c69036211442cb819703de42d437e8bf90d56261c3678d25134b038405f45ed85a617b466f859714a617a452845ed80c6099c33b90970df21a8c38b89a501c2036461d859714a628442f4821b050d0e36100809906c6086413b80c90c5a18e417c90810ffe018c1258323008202b4133867d0cf218d46288d210bda0b4c0d881ed0df21a8c38b89a501ba03645e68c05041e09540e1838c934b099c33b8285051a086c2f48a188e630ac482f83268d4f1f5439845f1879e35ba157c0dd01b230644c38ba08497026410082af0be20abc04c8201008218d431685a50d4e092c65546a78cea18e4316836305f21a9c13b8cdf19aa165c1698a4e8d4f19dc1af45ed8496338a157c323013201040568267040218e4316807f06c60be484082af18a23304690806103620b4c84b86fb0d4e1c1c111823b047e30148438147185d0abe100809906c6086406880c90c5a18e417c8215008202b433a840b005641c42f682af187917b631686350b4a099c33a89cf189e165c5c589a50bda08fc5f249cf8c5a18e417c89cf04ce19d41698d1d18d211442cb8197216a2e2c4d285ed17f130ee33a8089080e300c2108d6086470d8c1914a8f836227b611189958e0a1a8c841495f841a09522f8c24b187d0c8e4af8041089a026405682010cea18e431682f92102086406480d104ee17c461f8c470b72265485a8be5214e30e4191823b047a30ec02880a3034a14f462d850713da28f2191c5b90102099c19189a493db19f433a86390c4a0634162830113d9265602080990402086413b85f1187e16e406880ad0cea2a3c40990a7034a426c5f2853d047e316c4d7852f13292a3e05880410132080410c82770be230fc2dc895f089a020405682671872430c8048a8f18a517c61008099043209dc068862d0c720be44af80ad008219d46468197033e17c41698c952176430c2dc900918ea184452a4c95a0e2204c07d81a50a7a051c61a45f198d217c46964c8d8402026410c82770c5a010422680ad0cea18dc6468cd50b7242d45fc90a718d232548048d2d0a0e34a426b84c71649325602082010132086413b8cd50b72257c2268081015a099c69280e1151f18445474c8d8402026410c82770c5a18e417c895f00c6010422683e9010202b4133867505a6052c6468bb50b7242d484b8a3d17421bf485386ab17561b3c80e8c19017d323610c8277019218b431c82f921021ffc22683e90cfa19e433a8635041e09540e1838d192a40ac64685b9216a25945f5c23d17d540ae024902a992b083c04082670b5a0f944e785b9190a2fc4673824321ad0e3631c86370c6a429c0239087014e042c0178079071a0dea4e7c67514b229542f58a4e92bf010404c80ad040218e43168c3d049632ac2dc836305f20abe65982af0296083c5d9495b832e067c6308ccd0be3438c40942af996632ac33e86790cea18e4312825519020b0c11e895b06022592125c277043319dc31c862d06c60be41af4099815a0804020867b0cf219dc33a86390c6e18b43128069013208640438277046a08e4125835f2136005c01481cf01c60b8481c80d312be0f941f1813f0972134c096845b08660a0c2f88597190232cc6628cbb055e30722f8cc951a3a35846a58c2d055f184420782af139d0a0e66085971ab9086604c908f008202b41338201213e42b414185910be2330486d8cbf08a22e0c10c85e70bde265a867d0cf0125431e3e886c2932f19dc5b28a950436059486a4219840202b45c18041132e08625c1c0e101b233144c38bee843301041008675197e114486d80ad04ce086414487170d462e0c5af42198cea436c33b821916bd265e33a86110bd633144c3909b17de08fc4d745f180820804847809905061644856909f0082165c0d880ad04ce357486385f104461c143518717050e0a1430880d91ac2261c60145f18082165c05686770be2179c2f790df130e426c601899712e6036486950df815a19dc6b08b65152a0384869c1652155431e0208597015a099c33b823d047e3254601820f130e358460c84470c222a3c2f7821b15292a3e0d880630cea2d7c54786a3216f1c5c146507d859a425a141d08f0132080402082830b2331842cb8c6e8507010485680ad04020a0c847909f0c1e16e433a90db16be183c2dc844d04ce16445c186a30e2e0a1a5c1c6cb0e0a088c11281af02ca320405f820f01ba2eca2c8c60f0b72113413386770cea08f4640820f1766037410cc28d0e2e1a8c547821915190a0e02090ad0b7211341f4908f213e0264056826700c606c42cb83230506164454786a30e2e183c1464a8f8d961c1405f8165044d165634a8a8e8b2319d45b085eb16bd0a0e11d908f0cea035407080dd01b20a0c6018d6116be407488083e521d50c8e2c88595036216e4133867d0cf219d411187050d461c5c14385eb135e2d8480a825503ba142419181c5170615d4310907d0f2942b604c80410402))) (q (q (ReplayFast.packedGroup 6 0x4242889c6cb017d44464c38d3aa21f000c039510da1d2099466b510ba13e318c884c1b10fa5422e845828ca20f113c69c5105a20a09c41398cb6a20b333c1378d46a1fb335c67186930a0e2d7284cc59712b11f4e84c81ee8f771f4c3dd8620a1f70c8c38d50f98986150c29d50eb8b1a182a874c26b04c233e2872c27319e143662d1860aa10b114c842415d82ba07c286bc69306a9434e3d98740a193113c62750b599f20b5c62150b38da60884385c7910e15424e33a8677191233440439092a02b31f41908cf08eab1d143aa4d31a20a02fa67accd1064233e2625c0871329311e34a8b86985705146134c1586461b12547c321044128f603f8220932b19d433b89948e671f4c39949af8e161e443644995837609d411c46ad8f221ab2470cc5b0d2631723c2c7d30f0920fe36980be907b31ac8478c488eeb30e45c18c128ec3311c8478c688c4b1f4c3ba452f852a0aca0c5c295064d05ce0c5876102e614ba2cac211178105ce41e859519f219d433b817702e6429c01480fb02f22ff4615807b01b200ec04786c30fa21c64142825f04c208e466b4595a11e19f433c86250b2a0d9c853820d04b9189631c862d217514be0c5876118d628f42ca8c6504ca19f433c83670a5e318c84f88e104aa318410581b11756088c06e89948a5f19f43b08c6b147a0d9c18b852f019a31940c5867b0c4a19d431b827504f2318463e8063135e20fc5028a5905ae30e409e80f9182a044c25d8b1a907f099433a834d069e1a4c41f8c7b21ae402463a4a3d8a5e1d8431c862d03ee284e18882f4935f31f463286750cee40543498c7b201231d44b2c611151914be3b0818b12ca14bc6304965907a19f469888e112bf0c441b348e198d619f433c859504aa21760ff83668b2b19d433b859512e114be0c5883d0ec219f41b383110a5d20f633e86790cea021c0418259101514be0318c650ec231ac132818b0cea2174470883d14b220fc51e89650df21f3c38b828501aa03840698c750a5e402463e869318f5238642e876118d6062c33e86790cea19dc1a682d7135e23844af485d8ec231ac0c5867d0cf219d433b897110ba284c16b895f987204f4014823912bd259603186750cee425c0f68cf518c51d860c5876118ca312c630826300c602cc84d8083013242c433a867706c61ffc072835f01a60b3422e845918e231d404080e1151e0a14631871b04721f0c0d586fd03d91d8631c862d211e43241b18c4b05f116564d7834d12c9062e0c5876121c619d433b901506361652856c2270e121f0c37e8cd592b22f9e2c686008ec308ec7fc8cd518c6319411f8be706c61d846344cd584763fe485a418b847618e43168cd51ff2434c0c5908f2192421c17c90ad19a209041018c888ec3420c60a815518ed085e34d8b98831708ec66a8ff918c6436411d8cd51ff2318c10b90d32162062c33b8c5f21ca0d7c1758c6100c6425c38087910ec208ec7fc909f18c61ffc858809918ca08fc5f3808300a2039405380d3081a10fc22e8c71216631ba872d0b10c7218b433b835f21bf080c17c50d386c6335285bc2950561335666a8cf919aa31ac11d8d1719ae08fc872418b99aa434c87482cd219208ec68b8cd7211e3124169818b0482439268bc0850cea19dc86f418b9a2e021411d86750cee323c1058bc119f2062c5fe823f19ae06d411b418ba11e31240c590b6a1d30b348648cb721d2080c64750e9a0e20b348648085047619d433b8029046e335c11e8cf8a1cb429c5fe50c98cee4322869c2cd19aa19dc63590c9a1620d7a66ac23b0cea19dc86490d3059a0d3447288e119aa318c11b80290376318416b813d1871335633a88e5047619dc8478cd521bf08dc014907099ab30fc16b82d11956081c66a50d3869619f41b383110cea434c52c50c9a192437c106834b21c719f41b350df98be436611e8c64a1930d2c864834d0cfa0d9c04286750cee0c6c5cd8173034a1a745bb50c9869619f41b3908f219219d418890d386361a5452b50c98c7218b433a8a5921770c4417b50b982ee03ec85bc1451855062e042867701f6062c0ba50b59706423c8438363217142c613f8098a15b429c5fa5087a11e18e43168677013209fc1b1835f05f2429c101838ca107039484350818cea09fc805c4590c0d35be63185b918e132168058baa8a5f10fc22e845908be14bc84680e11af635b42838c748a5f05942978c7a816719dc04c827f06be3fe41b18c4b013209fc3ff86390c5a0b3417c908f213e325486d8c8501aa02cc06c80e11ade4074065845d08b2117c60c8cc5181231d46bd8d6d1ac2425c02380a706de141c380840d0f221d841f9501d8cea181a6b7cbf119ce020c692c45901a5325613082631955321684782850e361f0c37e90db213e19d464281f1191b16343014c85a1b619d46308607087e117c846819b1999315e22f853c9897026413f86750cee0d7c0fd860297f301846768cdf21b2067c8584beb86de003a5f2c44f197d2e2e0719100970703ec8384a4f80d20b8409e4731852a1cc2382c7cf0e090e361c68beb17e1284604382770cee19d411a823b2155273e33a8407187610340198090935b018c84b89ad03e1256e05f86af82ba425a355c7c30df91a8e61f8c1f028a2ed22f6c0dd01b22e821c6c243047e3212191c7c30d75092e2dc8cc0815b) (ReplayFast.packedGroup 6 0x1f433a819b0a0e059c06480d104be09f413f8279043a1cfc66b8d391a7633e4203841b081603741b48be722a11cfe10e846302ce09e413e825f01a20324283819b003601f433a8a69080e261c20d840b06d2402c8a1805f0cea18042c691510e7e32fa8a8c05f089e43dc898514381ba035c5fa513180be1d3c37e83bb0792256465d500b833601f402f913719be336c06b8033089e44c2534c27904fa097c068805f19c6340c66080dd0e7f06c433a86010b1a07bc3e986fd0a5a1f0c39f8352843b059c13f825f01a203242838675043a34e469d8d3f080e102c2068369228908760b3827d04be03440648507033601f433a821d14d2101c205840d06d20dc45f3900aa2630f24896500b833601f48058d071ac2353c06e844f21570f2485f500b833601f402f80df088a45148848cbe94d3017c33a8d6d1982037c22281b112d32f9c3e9421d82ce09e4066819b0439059e33a900b203a059c4b48507033601f433b843f08ba357469d91551ada0d7c89880df059a03cc26580ad04c2340a4b4c507033601f433a89690c1629a40448407229e102c2068ce719be0da48a28cd10b463252534cd3b1ada338c06f8445010e26546608a111a0525a603e86750cee032c21f845d1ada42ac67141678cea402c0b346a98cea19dc0438239003e45420b3d14b02ce09ac8a185070336006c03e805f0cea44c46b680f301be111405f86cb0d9a1f3c3e886b70ed61b9438381690c0e35b406f80cb018e35741e68a6912d208820b3c507033601f433a81670d52022422e80210815450e33a900b2285454633e86790cea19dc04382350472034c0da9150a28701a400d86a904d6452c33a91430c0d454e22280df00be0f3423a8521077d450e03e85071ada037c0cd805f088a02fc36787c30e9e1b343e887070dca1b2c3e7876b0d6e01a406580c71aba0f34534822112d205a4077800b221f0ee45f5c4c3027d29a602f910e92d305e433d8679047625a405180a900a610ca4b4cd6d088a19ec33c8677087230140468a690a4611ba354c507033601f40b3914f043b450c66f41679ada11148a08d5c803705940b3821d12d2006c066827f0d52351200dcc5b003635141b1814b1a59006e33a867706421aa4676801f003608e24b4c16102ca01f402f8beb12d2118c8a9825f04fe09e48888cd7220e33e406b8033047e34c40474d2188b240724b4cbeb00fa19ec33c86751a42022422e8407081610341b48371087a022c8a9825f04fe44444b48d38a2a734848a5c45d2039446611e80b29a432fac283821d226234ec1b1814b1a412fae28386750cee0c848a5801f0036008406680cf0472446210ec16702ca19d433b8069043a1aa46a2827f06be0bac666900b04fe19dc1af82cd00be19ec33c86751af6037c4ad915b1ae5256e6bd807d08822fac4ad8cec97d735ec220807d1422343a354c07d0cfa19e433a8677064233b4043899504f208d48a78239199a35cc0d581b504de328c01b86a91af611648a946a980be037c22080bf0d9a1f443528beb1acd0876034914b043a34e484080692296087469c827f0a0e059403e867b0cf219d4354915522b7022422e84070816034c1b880e5087945566b6844522b91aa610e80692296141c0b2915519be11148a78d6c843b01a48a5850702ce05840b2807d00be19d4227915b22be118c22c9081222234ec06b80330112101c205840d06d2024436286c30f861f4435486cd001e087405f515f82ca141c034914b089e456c03e867b0cf219d48ae808908ba101c205840d06d20dc421e808b22be097c13f91452221457e33c867500fa0594283844f22ba022422e84070cf6102c1b8843d00d2455a8aec05f0cee34ec6b6827f01be0d7c16682eb1982256e134895aa2b719d48aa84592292335c8acc27f0c0d4556034867b0cf219d48aa808908ba101c8a7840b19ae0dc413f843d22af0394069515580fa19d433b8ce31a7635b404382772157265411a80df198208ec8558d02a297141c190914b19be453c6ae515381a64546073825ca29f19dc043867504f208e4016845d081545362c687d2a2970c84283816102ca01f402f8675089e450c23180ed08b2452467191370112101c06b803301a61034048825f1a61450e227850700fa19ec33c86752282022422e840708161034016836906e210f48a180e5228a034c13c8ce6a283017c33a867719c635b4043899504f2037c8a0514988b2451e33a82790c0d451603e896981be0f344b451438cea19dc12f8265047233428a0c239079a33040da826f193244ae05f8037225544fe6c484cb18b944f631b862d09ba335c61f8ced19e2132c3498b2aa27730344c38d7aa273303c4c38d7ca223351469f8bfd0a0e444289bcced17e2339c283898719c544d662e8d4701e60c840b751338daa02fa88bc3210cea19dc88b513198b6141c628512fa1ca335c1368d4691c3427c33b912f14fe05bc07988e0a25f40541908c3f19da1a4c2658534a25b02fc895c6cb0f9e1adc0395129881a101a893c40d08dd449602f803100e5448e2658c509adf05cc6b78c7ca24330146078507223f16e41fc50e584d6439288ec6cb0f9e1adc02f911b80720f2403951198816338a88bc5b90d1e2a421f8c26b0642002c006816f07e2089a85fc05f217d445611e8284a1ff132c0565091a1fe)) (q (ReplayFast.packedGroup 6 0xc843df826b210a017c05f86d10f661d040b18352939f1cfc1df83690a42449c2044353a10a09ac02f80bf0da21ecc3a086cf0f861d3c36587cf0ed61b046b58d13139e14141a949cf811219d489c8d7d132f08fc22a8949a252459a0f9c1670f7e006c0b3831f03e625242fd80890cea0344205837106d2097c842819b00fa017c05f86cb0f9e1adc4d091510b2e446c65d4949842a0d2c14041f382ce1efc18f801b129217ec136867502ce0224842819b00fa017c05f86cb0d9e1f3c3e1876b0dfa26844e7899703e61154205802122a9265e842807d033617ec136805f017e1b3c3e1874f0d961f3c3b589970b2e18348a949978bf609b403e805f0cea32bc30889971731273e37e874f04da022433a85230a0a07cc8028455080e102c010836901a644c424085ef0bd62dca4d0c0991a7107ce136805f0cee331469f81b10b2e0d7c16681f29293006c0b3831f033601f419089490d2619dc33a8a910c5a18d42d28a8a9293252406b80df2271252666781b104d619d4044908500be02fc36586cd0f9e1f4435b87070442344c2c7823f06e2303c21284088a0b017c1e680890cea14ac29183b908de0da42068408863f006c18f85050b27312c1008cd68a0b006c18f85fb02ce0224842819b00fa19d4282859301a2097c13b840b1a7232dc67c83710b2e03748558d348b27141400d831f0bf6059c8b18593128b099c1388cae8b2719d40448677047200b4204840d0816115411a823b0c5a18d42d29085033601f402f80bf0d961f3c360876b22ce300c21280a10b26148c4a290ed08e633142cb8d60928b19d42f485eb150e05844a245fb8082351a282c31f02ce006c842819b00fa017c6788cab19ae09c42fd916321ee14122fdc01b19e232ac1388cdf02ce022433a80d1080e102c206836906e2451480545058dfa09c433b835f059a26b218fc1670112006c842819b00fa017c33a831f01a2097c20583710a0a312c66f8cdb19a200e41e480dd225914160b380890cea0c7c068840b005a097c33b8505046e17ec3dfc0dd01be450c4c38d068bf708ec00d862d0cea059c31a85a50112102c1b88407210a066c03e805f0cee02fc36587cf0d6e163c349859308c6261c8b4807d00be02fc36587cf0d8219d40448407081a058404a89cf17de2fd42cb91608b2719ec33c86750cee10f4050916b0cea25222c7c05f1ad6446c6ac450582ce022433a831f01a2102c1b48407081a097c00d8cdf19e245148af80d7226d0c7e0b3801b210a066c03e805f22c626846258cdf21ca02fc18f9005223a336a18fc5050a0e312c6738cf10d2619dc18f915b19a10c7e6258ce7210a01f40cd805f21ca02fc36987910f6a33c43498675063e17ec2c785930c421efc3db87ad19a218442e08b988bf718342fd5163811219d433b80d501ba035c06f91370472007c06984551a0d268600d834b220a18b433a81670c6a16940449085033601f402f8677017e1b2c3e786c113421a4c8af8235047200b4205840908aa458c8b5c16122d32a44545ca8b0bce2a528b3c0330125458e206823b00be02fc36587cf0d8218b431a85a50cea025460180a11293254c4a785e71291300e6048bef18060f342cb90bea2bf1a4c00d908500fa066c1a5910500be02fc36987910f6a1b2c3e786c10c5a19d40b386350b4a022433b8cdf1956165c54585fb02c21834673913708aa00cc89480909343022403e86750cee33c411a8239047600b40da8409194e10344d080370126303a0b3c50702ce457c283916319c6059c12f801b1aea42140cd807d00be0c843498d0301ba02fc36887b30e820d4a8b2c4c30285458e00d908500fa066c0b3825f00be141c68180dd019226546ba82771a761a4c1419161817e1b4c3c887b50c1e17ea8aac0ed01a5059e00d85071aea4554671826d210a066c03e805f02ce458405f41678036141c6ba915519c609b433b86cf0f861bf40b38d3b06be0b3453482011981059e36887b30e82059a8aac01b0a0e35d4842819b00fa45548b0c0dd1a05457e8588d3aa2bb1844146515b8c222a528aac05f0cea19dc0438995047233040d5827105061f4a534c05f212d059e6ba8321033609b40b1c69306a5006e03e805f0cea006c0b38163011211748a7840b1ace33b41b88d5500720f245348d7b130e303406b914b04be09f46878ccd047e06c41108073215b0c8c3844a6980fa017c06f8443203a097c13f8d45033244b20b1c167003601f402f86751ae6058c22c8a6904be09f413f82791a1e33346a28ced01ba06c40cc915507de42b28aac4591947017c33a896894d334840b1c1671ae601f402f86751af6037c220816301a2097c13e827f04f233346a28ced036206644b4416382c6407210ec44100be0dbc10e473f80be08761e683ba82c7059c6b98d7b0882037c02f86750cee032c6b3836f079a08746a2835f059a058c676873f017243041758ccd12b7425c646898a8e7f0f340b38d7306de110402f86750e7e35cc22080df00fa017c3a787c30d9e02fc1308d0e82c719dc1af82cd1af6037c03e805f0cea265411c8ccd035606d4651803700e61adc3e786a1001e058c4ad421d82ce359c1e6836f0196110406f807d00be19d40cc821d19da09ac05f86cf0f861d3c39fcc8d0775087602f86750cee265411c8ccd036a09bc8958ca282cf) (q (ReplayFast.packedGroup 6 0x42ac8628d028deb017c0368cd11956165c87946bb88ae35820f9c01b03e611de06f80dd044b402468341f3844a07cc04486750036116c20583711a9614f42a18407081a340487b803900be0f4c03986bb0f861dbc309847683e7361400d822508b607cc33a845108861bd469a8d4f811219d422d840b06e20da40158021201209ac03e805f198a353c0d88039079201cc35b87cf0d421be4007909701e60b3409e8c528deb1bd400d4d858036089422d853d0a86150426180890cea102c1b88369080e10340f9826b033201f402f80bf0d961b3c3e787c30d821dac3a78d851a9600e468090cf187608fc04950cf87a611ba6c2c05f0772354e1e783c91aa5089600d822514ca357400d822514ca110487b4a658892110c877422583e6089453291171ab92996112801b14ca35ac6c290bf8cea34d26c2c01b14ca07cc135807d033219d465f81b11ad635563008d4d80be4532532c45f1ad508960f9826b00fa066402f80bf0d9e1f0c3a786cd0fa21c1c36587cf0ed60c8400d8677044a445c6aa85410a7a130c2a185f107720efc006836b044e353434785e714ca11d41ef8d6c9aab07cc11291170642006c33b84571ada340c308868f152932ee002807287e3150c23a428185064422112c01b0cea0a041128d7508be34d2112c1f304d601f40cc805f017e1b3c3e1874f0d9a1f4438386e500360fc411280d104fa35542a0428183e609ac03e819900be02fc36787c30dfa006c33a82811aea330422f8cd4850307cc135807d0332017c05f86cf0f861d3c36687d10e0e1b9436587cf0ed60c8410a834b003619d41f890bf1ab236142a0828109862f9c1e0422583e609ac03e819900be02fc36787c30e9e1b343e887070dca1b2c3e7876b0d6e0c8400d86750cee0fc46c283cd19760ee420683eb0822130c892885f044a150411d80c708be029c6074d55898635541dc50bf80be0f3465d83b907d6130c11385410362117c6674d8580be19d46ac854109860ee41e083cf0b1a182c6c24d5988ae117c6be4cbb80be0f341dc90f908dd07ce0cc801b00fa19d433b81f30112116c203840b081a00b41b88cbb2026453c11b823b1ab235ac6808d4b088e00e461d90cf2221356622884431ab244e42c78039182a024a809ccdf088640246734cbb88b6150426180890cea102c1b8836900420d2c02f9013132a453c88280bf0d961b3c3e787c30d6e1d3c2c78cbb223632fa65dc05f07720f041e485971975404e22d80890cea102c1b4805f19be42fc3a787c30d9e02fc12f914b21c907ce00d81f32026111c22690efa01235b2809c1f304e6066400d807d00be02fc36586cf0f9e1f0c3b5874f2026312c6718cdf1896017c1b790bf08ae339c6688611079a11d487c83b8a17f017c2a084c322060ee2809c1f30036404c85f801b033201f465f827300be02fc87780cd2235447611b823b0509446e04386cf0f861bf436587cf0e2e09cc02f86750cee3404888823b046e00a40d581ed059a0b5c09e8c4ea22309cc144861121ef40246b050ef810e19d433b823504761b2c3e7871704e60a1468050bf810e09cc03e819900be02fc36787c30dfa1d3c33a86772156330414181ef03e206ac00682cd05ae08e41e08c51019a4592855c07d00be02fc36787c30e9e0dbc85590ed01a2150426190bf077143b604386cb0f9e1adc02f86750cee08e40da8c81006e01cc85fc3cf199142ae1b7808700be02fc36787c30e9e19d433b85970782130c2a080d1047206ac3e9494980be2522809c27300fa066402f80bf0d9e1f0c3a78ce31956337c02f836f0b2e0f0410e84c319ce402e22b854083e7006c0f98d75202633c40438995069644140cc807d00be02fc36586cf0f9e1f0c35b874f1a8e35aa6bcc4c30159351e1b78d471aab0f3c6c24d47810e017c33a8677077201cc2618033006e15046078ca701a243ba0f9c67508be07cc69ac27d21b107ce54581f31807300c6ae8cdf088245246b04c038892110c67191491ad92a2e132826f195d07ce22f819900fa017c33a80bf0d9e1f0c3a786fd03e6337c4e7c99704f243aa4cbc05f0cea19dc65f8cdf010e09e46bc41f388be1504261805f0cea059c1b783c1077216341e7860b04f233a20b3cce3229245020b1c2d70159006e00d816302ce07cc3df80991a8925262cb87d28f7f252403e819906421efa4a4c0d701be44ea3dfcd8904da1efc33a8d6708a2022402f80bf0d961f3c3608d0f217e0c7c6bd898708aa17e4606431f8cea19dc3088a950bde2a320f9c01b02c636240b38d6708a2022403e8ced132a33341388597063e07cc6a2819912910c7e0b1831e92931efc85f8d668f7f359c1e483cd1aaa40146bd416782c6059c18fc0dd1a1d059e0b18d7302ce351400d809883e7017c33a8677010e265413b8ff9199a08e41af823b04e206ac16681ed0df21f3c38b82851a1d059e0b1801b1b12113403e819900be343c3078273211602fa0b1c01b02ce0c7c0f981630f7e035c06f820122211efe18f801b02ce07cc0b185fb04da0224842819b00fa017c33a80bf0d961b3c36987cf0f861e44360876b0e9e1ed41008cf91a72141469f8997222117e611f89488a0b141430885f906a7022402f8675079a1d042f383528e830f34044805f0cea273a1a9c47508e2148420683b906d210220b1c19b00fa) (ReplayFast.packedGroup 6 0x43a405f86cf0f861d3c36687d10dca085400d867719ea21540b780ef001603cc1dc8beb18850f861f0873f1516098c65b473f82720f3403e805f0cea02fc1f8914f04f243ac39f43f180fa19d46558be719910f8667c8cd1229e09e489d4139803619d41f88c4b0272080436e83e1033244442fd8cd708b6184469d85b916bd0f8600d83f1189604e410086dd225e0f3403e805f017e1b2c36686cf0f9e1f443e186b70ed61b943a783e1128a0c842fd86111b0a2d924a2c01b00fa017c6a546dd8cea19dc67a8d1314f629fc36dc5e914f90f8633a8cd719a233c43088b6516be1a4c2f78ced043a116c671413987e2034433b845f0272444454390c08273117422f83f1189603441e6801b00be18b433a86770c6e0f841af82cd05be0bac26e86dd0272098437a8b25043e29ca09cc3cd00fa017c05f86cf0f861d3c36d8139128a34b40a58c5a928b44ac89146f59a1e132c62146dd99da338c61f836f17f2132c36e875507710f8622e80d100fa017c33a914108ba117c1f88c4b079a01f402f8cd719da0f8466843f1879a006c31a862d12b616944a283f1033217ec53486110dea33e2534c67516ca2d7c2f78b5a8deb017c65790e10b2e262a1f8c95b0132256c4a286f5042a01f402f80bf0c5a18d42d283cd191e29a46668cb7199e116c19083f105062a22647c215128a006c5348cb72272333a534c07d00be02fc36687d10dca1b2c3e786b70036056c66480730b2e00042fd901502dd252667c91391a252516882894521291bd633c867d0cea0344065867702b6118c1e6895b0dea08d411c81b504ba08ec016807d00be02fc36586cf0f9e1f0c35b876b0e9e252453484611a6a351c6ba4a69879a19d4204840d084a11c4308858e8deb18b431a85a50dea33c24a4ccaf2126344c0d6894892b703441e6805f0cea19dc22f8a690172066c8888ccd1a1e0d7c1668c8f12b633b2647c0d1019619d433b8239046a06ac11d90a294d3117c068807d00be19dc647835f059a29a46668d0f04c602fc357913694d3437410a8a69192a09a46574a69a1ba034433b8c8f06be0b3422e807d00be02fc36787c30dfa44ac5348cc0a25701f402f80bf0d9e1f0c3a786752289437633b80d1191e117406583cd00fa017c33a912b047206d489b90dd04c63304640803700e61adc3e7874b228b323410e50dd81a2017c681909306de00dc03986b70f9e1d2c86e83b8a26f19d406880cb0cee0f3489582350476017c05f86cf0f861bf484690e181a219dc1af82cd01964384657512b8cea334465582632255323e22f80d1079a01f433a8c8f199a3514137912b991a3322647c45d01a2032c1e6807d00be19d433b9145226e08e40da913b196e33e46478263225544ee03e805f0cea2a2c89d514588ba034403e805f0cea4506874913b817e323439f513788ba01f402f8cd119ae0f8613280bf07c2131467446bb8d76337c89b8d391ace44e633b83210d2629fa89bcd6b226311646b0512788be11646bd4d8989b215023dfc01b00fa362467687bf1ae6447e1b7911e82730ee4005836f02723142892c67714fe29dc2928a72a22f34e466f86911acd44460cc819b1a891cfe36787c30e9e1b343e886e5043a1cfc0f98d3a82bb057405f510984d2425a881c31f1a8911de23b85348d230c843488a7ea1f31f443ae50f38112101a65dc05f079a32ea877c4451acd352e0b7800100e5332602f80bf0d961f3c35b807300061f4a29ac6930a6932ee1dc83bf06d20dbc85582831ae911de2628cc887c3017c36686cf0fa21f0c372874f077207ce0cc801b00fa002c1b7816f0642059a00dc01b08ee07ca136d0810bf507ce1f0809904da07cc69c43e183e60f841368d39080319d48ac426d84da07cc00d840101320c7a4d0c67504be181a200c26d07c2100236ac0bf0d961b3c3e787c30d6e1d3c65d83b8880307cc00d901d04fe0c7e8048d3e84db006c1f0853d0a86150426181f300fa017c22183cd0802312c85f85fb0402335c67c826d0c2211d43b787710f861d143a786d5077e02fc0b2831e88030f34221801b07c214f42a18541098607cc03e805f219e17ec4a289a102ca02fc1f88400934318b431a85a51a962682867c3cd0886017c80e825f04fe09e466b8cb7036243141dc836906de42ac69d50c58cea1d4c3c8870117ce07ba543c2eb06bd164e2c685928be311442a084c300be2a1c1b4836f21560a0c2f883bea15719d4808c08908151ffe3ff80d2950f11442a084c300be0ee41e083cf0b2e33224d0c451150e164e1df901108e9100622886750d961b3c3e787c30ed61d3c23783b9077e10341b4840105050f860f9801b08be26840f9801b08be115c1f080991a7d0f860f9801b08be17ec22d843f00fa017c33a8677079a164c13683e1040234ec67c85b90c222a345cc8165017e1b2c3e7876b1b0b1a6423a43e18036117c22b81f30bf6164c13683cd08b610fc03e815b00be18d431686750cee16941f085b907e202fc0b28a89152217ac54643e180be340c14183e087e31b3c3e1874f0d961f3c3b583cd00be0dbc10e83b90b2e130c657853b0c220fc22c9c01b08be07cc2c9801b08be115c1e681f30bf6116c21f80d10196056c31a862d0cea19dc2d286f5046a08ec69a81651512352e2cb831f195d2a2633b8a87151134d64a2807d00be))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c36687d10eba1b94035801b02b6100480488e10f7e459429a4401989601f416682e3227a30fc2a080f31af10c7e09c8c4b01ea339c66b81f319e2059c03e805f01ee443405f86d10f661e3c36687d10eba1b2c3e787170036115c3df86930a661a7c14641f381ea059c03e805f01ee04e4625910d017e1b343e887070dca19d413e831f080207cc69f440184fa03d400d807d0cee0c8442b816f02da00240788179044208ec11f823d1a4230cc6048c9d217e015406380a2863f09f4625867519ce07ce22c90d8827303d40b380f700fa017c09c9105017e1b2c36686cf0f9e1f443e187170dca1c1c37e81f3063e34e400d80f5042a1aec882816700fa19d433b832114f605bc0048221047e30ec200824b8496333a200c0f502ce01f400d832102de03bc33b885514fe017c84b8959059a11dc09e9134863f07cc69c81f3197e07cc07a816700fa017c09c9105017e03dc00d8401063e0fc406684651ad511de2f5828c88cb1b2c3e787170cea446c6b3869316c2179c146440183e6337a1f8c087017e1b2c3e787170cea19dc3e981ab22390c7e04380f70cea19dc4e741f381ea059c03e805f0272441405f86cf0f861bf436687d10e0e1b9436587cf0d6e03dc00d81f3063e0fc41908cb7213217ea1f8c62d0c6a169400d807d0cea19dc53d8a7f10ae05bc0b68a79001203c40bc85ef044230dc2c7823b047e015c60783e181ce028a18fc62d027218d42d2910501ea059c07b801b00fa017c33a8677063e32dc66b85fb010e165c5ac87d316ba06ac2f482370476435218fc01b01ea04e40b3807d00be441405f86d10f661e3c36787c30e9e0c7c6678cab07c217c423b8ccc87c30344876431f803603d409c81f30c5a18d42d2816700fa017c88280bf0d9e1f0c37e831f07e21aa4062862d0c6a169400d867507c2165c2c98a6887c3006c07a81f300fa017c05f86cd0fa21d7436587cf0d6e163c8028d7506de0f7c1f043f18cee33c44d6859714f20d345ae431f803603d409c81f30c5a18d42d2816700fa017c88280bf0d9a1f443ae80f70cea19dc06580d108ae11544e78cf10f7e165c87e41f38c5a18d42d28675198a35f42cb859316b504e607a816700fa19d409c913103e643a420083f1063e32da1f8c07d00be02fc36687d10e0e1b9407a913101ee006c33b832110ae05bc0b6800902f2088411d823f047a328c1f8440181ea059c03e81f321d204e48988675198a0c7e0d88d5483e703d40b381391a7203d40b38139226203dc03e805f04ca02fc36787c30dfa1b720b3c199063e444209cc13902ce43a407b801b00fa017c33b80bf0d9a1f44372870703e632dc190885702de05b40048179044208ec11f823d07e32fbc4d48c8083e71b3c3e186fd08b2017c33a8cd482cf43a407b80f50cfa34fc0cc8945047a327410683668273006c03e805f0cea04e422c91491342335c0cc80bf07e21b341e183c90fa2336c372875d200a07cc3038167018a0f861f9840d091104e607b80f50cea19dc6628ce71a7e09bc0438279046a06644cb40f781ee026407b834b01ea341c2f2826c81ef340467c819900fa017c09c8d1304e602fc36787c30e9e03d400d83e1189603da1f0cd131a0e29cc22b85f08273340467c819901ea341c8a480f799a21cfc1e78d0a81eb03d421f8443088e35ac2008443088e35ac33a843f0c0e09e466f8601003619dc69c832114fa11942d68a6081eb03d404c80f702720f8469c8c4b01ea04e400d86771ad6337c308832114f90f8607b80f50272006c1f049cf846a265e11d894580fa22ae02f908c8d5f18443498b6487c318d43168d6b0b4a2f9a07bc1391a0103d609c867701ea09fc1af80f705be0bac68e814b189d03de68084010cee09fc1af82cd00fa017c22f8cbf1ace098c0cd8a11017e1abc66f40f58272006c33b80f5189642fc22f911681eb04e407a81991a7103d609c8d39027234042f2801b00fa017c33a867704ca02fc36687d10dca0f841908a7b14fe05bc00480f701ea22ac53c85590caa16643dd87a29157353465f43e180fa017c09c8d0104ca02fc36787c30dfa0f8436eccdf0cea273a1f0c07d00be19d4068845f222232fc69c826f017e1b3c3e186fd191a32fc02f8959132d04e600d86350c5a19d41f08139040242542d28be714d232bc2cb8593a06a2d6209cc3e102720f3400d805f164a312c36e88ab033244442fd85410a7a18445f384c30a86164a455c3e1164a312c897801b0dba04e41e6807d00be19d405f86cb0d9a1f3c3e8876b0eba25142fd8cd70c22447c4558471225234ea4a2c3e1164a312c897807d00be02fc36687d10dca1b2c3e7876b0d6e006c36e8139079a2fac190894497d733c43088b6508ea1a4c2a1853d19d92c961f08139003601f402f86350c5a44142d28b25017e06642fd8be719f12c9631686350b4a44141e686cb0d9e1f3c3e186b70e9e1bf465d84c30a8229cc5f3913f00d22c925f3c61114d12c96261805f199e44fc039800303da0b340a14a738c5a18d42d28cf9195e344c687895b8d26165c5ae43e1827219d48ac8139217e0f840cc91110a82130c86743e182720f3403e805f0cea0f8487480bf0d961b3436787cf0fa21f0c35b86e50e9e1bf44a28321196e332484b80730b1a0b34002860b0772033426181350286312239fc07d00be) (ReplayFast.packedGroup 6 0x34411c8532869f18b431a85a52122002c63e8c6518e231842cb86db02da402463a8a890c220d3c5c946db8b2e02040058c6501ba017c3e9815d035a0b3c62f820d18d10f86043800b00be19d433b80d1047206ac3e981ef02da262c1e6852681eb03d404a8085211e19dc07bc17701f60f8207ac0f5217e03d407b908f0d7617ec33b808502ee03ec80e827908ca058a35dc00b0c5a18dc6c4816c8bf7429c8a1446586de11240408a8b0cee02140bb80fb211e017c05f86cd0d9e1f443e186a50dfa11942fd86a3987a051460e45fb8cee02140bb80fb01de423c02f81b1001e00d460982d7212d119633b808502ee03ec847846481ef03d40058c71217e0dbc224800b18ca0994630901d04f2318c0d880f718ee1504261805f079e43141dc40f78016318480e827918c606c4224808104ca037402f867502da25a207ac677019603dc847817701f603d41f0cc4f028a30b207ac67701a2032c07b81770052423c06780f50b460f822fcd0e9221a33421f0c6390c5a07f410382f681eb19dc06580f702ee03ec847845902ce03d40b1416787c2314a07ac43f1516002c22f816d08b203d4068816681ef002c22f816d08b203d421f80d10cea31946388c7518de099407b45f38cee02140bb80fb211e002c0b985b908c917c68538bf08b2719dc042817701f6423c230458f801635ba293c0d10196002c0b986750cee115c6ac845b18ea35b40bb85b9005208e467344778c5a18d42d28ced0a4e11da299c00b02e6119423085b902c5119603686a2812b002c637401b8cee034433a80cb02ee00a411c80fb211e002c0b9809508b6006c0ce8c5d18a2092e2dc8c3e8037439400581730036149c125859708c331741a9c145186d006e06f843f0036058e6288145185d025684786390c5a0bf431a85a50cee034433a80cb02ee00a411c90e501f603bc015881302f20f3406f8463087e002c0b9805f0c6e05b423084dd081210341a98163227a01fc05f86cb0f9e1b043b5847108de150c892821b012a11942f390a7181d11965ae852516450d4e62d81451869058e87283cd01be002c0b9805f08ca149c03f80bf0d961b3c3e787c30ed61d3c23783530a4231740b18cce8a4f33c42cb8caa88cb18b431a85a521ca037c02f847700fe119223bccf1195630fc34982d714a509ce0058c7d18c2165c31686350b4a09cc06f8463087e017c0b6846118f61a4c46b8465817e1b2c36787cf0f861dac3a7874087c30514619431f877208964c286b682db06740d08c5b211e31ea0b3c67501ef323400dc05f01021acc10e400b8016035406e80df0036450c6838083013209fc22c83630ffd006e00580df01ba006c07b8167044a252468741678036002c06e80df01ee450c1128cd1010626545398d0081ef002c06e80d5003619dc0b3845901ee450c67c808306422154069827d195e05b450790b5027a03e46858153184507ce84e874c82db059c22c800b01ba03dc67c83210cee006c06a914301062154069827d08ed059e00580f581be0374683400b81ea026400580f50cea10fc8ac40f58016006c33a867702ce0c7c84281f301ea0c8453d8a7f0be6240207ac00b063e421407a85fb02da351218fc3e1063e09f4690431f801603d418f910722050c7e1f09009063e19dc00d8167064221546668477141e0b5c62d813d01f236040a98c34863f006c07a800b087e059c18f83e108ca0c8429382150cfa19e433b8c3b130e08fc12c896c8a4f059c1908677003629fc005852714ee112c5f288550cfa11dc50782d706ce069418b90c9123a26fc09e810f01f230ba23bc6390c5a284a232c3e1063e059c00580f5089e440c005844f089203d400d832108ca353c5324465842a19f433c86771ae6261c12c8c0d080308fc4b643e182ce03d469f8d61001610fc85f80f50892113c6b68d4f1af50c7e005831f04fa34048a584491a050c7e67c81671a02002c07a8449089e340c6a78d0e82cf002c0b3908503e62404228899283e7002c84280f51afa35ec0b6c45121ed059e005813919be113c8098cec8273453c60140f7a28e3342005c00b0132002c13f80f50cee0d7c07b813904c2059c84082cd00fa331417590bf18a644c489380f3032e43fa0b3c0f702720984005867704fe0d7c16680f500fa017c33a90970e021e4436980bf0336449c3034139801609fc07b80f5210219dc1af82cd00be19d46738087132a3fe411c8cc5047606ac13190a2801703dc07a801b00fa017c0b381391896443405f86cd0fa21b9438381f3063e002c69c86bb221a059c03e86750cee0c8453d885702de05b4200800901e205e4110823b047e08f461d83e10b723572005c31f03e603d40b3807d00be03dc09c8c4b221a02fc36687d10eba1b2c3e786c1003619d40058d3f0bf6447c69d8089130e11542fc8bfc80170c7c0f980f502ce01f402f80f70272312c88680bf0d9e1f0c3a786cd0fa21d7438386e5003619d433b832114f629fc42b816f02da002c00480f102f2088411d823f047a100423283e1227217bc3df83c1098615021f0cc37181e329c02a83e088cb19dc00d832110ae29fc03e80c708ae11543df91210d26028c61b8055194d100633b8a7f0cea29ec36d8d7c863f04e462590e319be0c7c09c8c4b01ea339c66b81f319e2059c03e805f01ee443405f86d10f66)) (q (ReplayFast.packedGroup 6 0x66403e80070cfa19e400d8bcd1982338c03181b1064203dc005900902e5002e0038bcd008e0c8466080631a062a2c0cc807d1ae6002c3e886cd02c635b40b6c0e900ce0fda0b1c0e1088a02fa005c007179a03a403e86e50e0e002c11d9101210605e40b68c2e81ef338c681867d0cf219dc12c8c05047e03644b6822112e61c1c3e886cd017e14b46b990091ada110c6ae401b81ee4024076820104da058c00d80670495006e804800700362f620b1c3211516066403e867d0cf219d433b825904e6058c11f80d912da1fdc4b8850707de333405f81b1216509ce0038677190a10045d0426d864203b480480070cfa19e433b86371772343c033850721c6215c1058255191225b41208bf5008e029c8418079200e41ac6118cfd1a1612ac536420181da40245458199000e2ed46688cab19da019c031844b0a0e438c100824b808e0fda100c007176a402467680ed00fa2fc406c80bf0d961b3436887cf0fa21ecc36086e50f1e08040d485430a6233a42628cde8403036403e817902d6082c000838d011d06ae36880be82e705cc12a820b06cd03de0b380f682ef11044d24173808e020c07480670cf619e4053843307c601e20b6c0f102d1059e10890e282c719f433c82590cee2fd4606850712da0e3410590e281ef2a2c0cc807d000e2ecc5e88bb51772018c0708441064206c405f86cd0fa21b943838221047608fc11e8ba1175e020c028908301ca2e9405180f102f205a207ac45701a502ee31686350b4a001c5d98bdd179232144ad8bd8816f34c404940ad8c5a18dc6c4401b8a0e001c33b86911781002e1108009036205bc66085071999001e05680070016312c05b90a72136058c0058007040202dc042827b00d6204c33b835f0346034c22f82eb0036310c0cf8d0e816f001c005867704f60d7c1758c4b0036430c04a858e8017002c056c0070132001c33a827f08ba181a005c00b01ee001a005c01b016202e4003800b00be19d433b8c6118ca02b40438ff904ee08e411d835f035642ba056c00b18e2006c00386750cee163c631827f06be0b3405b87010c0e180c3c884590b1a1d4c63a821d18dd006e00380bb015a006c10040ad8176022433a8677015a05dc015840b01a203d2056c0bb000e002c6308c6504c602b404c4163a10e02ca05dc0bb02c62e0c003867704f60d7c16f8167029630aa0b3c0070cee09ec1af82eb05be002c3ba81510ec1058e00380bb0cee09ec1af82eb05be002c634814b187102ee05d85fb01ba002c63240bb800e02ec12f8163211e08620b1c00b18c2098c63240bb800e02ec07bd0b101eb423c10c80068177001c1a5800b18ca31c463080bb089a11041368c748177002c6388081000e017c33b80bf14221b3c2c78c630f8609fc37e907d06bd001e0058007107a31ac33b80852171025622f90be800f002c02f8675012a0224003806b189617e400d80f5016202ec0b6845b0a8214f485584070d76130c1b48371081a423c6328c6f18fa354c2a583b918ea1d2c807816281eb19d4044800b00be18b433b863701ea35ac6808c6f19be0374847817700fe00ac2058409087e115422d840d017e35846b384dd0d96184435786930f9e2d243b5852108e503d633a808900be19dc07b80f502ee17ec01580fb0816102421f8455081a0a0c2308167017e01fc03d85f082cf1b2c3e7876b02ce058e1e6861108e103d6005805f18ca30e484f8c7d01ba114405f86cb0d9e1b4c3e787c30f221dac3a787b501ea42ac1b4837118da0f241dc84c30996150463d40f78016017c8478c65213e31f406e8451017e1b2c36786d30f9e1f0c3c8876b0e9e1ed407a90ab00560da41b88c6d0792443a07ac00b18fa114463280dd08aa116c63a8c7b0a0a1aba00dc45d217d001e04a800b00be001c05880bb02da116c2a090ab0d76130c1b48371211e31b46378d5300720c7c0394007812a02240058677000e31bc84780f6800f025454580ad0cea022431c862d0cee18dc003908f02ee0bf4015840b0036115422d8c53198a35f46bd84dd05ae1a4c2658a38800f2a2c056800b00be31f46328c610b22114406e910b01ea42ac1b88c6d079233244c5800703dd03d60058c7d08a21644630862d0c6a169422a845b07c231d413988a4815b19d4005805f08ba453c855802b06e241c46368c6518de318463180390792037403986b70f9e1be466a409581ea0254625858f0cee02140bb80fb211e058c07a80951896163c33b808502ee03ec847800b02e6312c1254095815a02548478281033a313a140c0ad012a19dc042817701f6423c0b180f5220a02b404a8281069e112c2269026869f345c33b808502ee03ec2fd908f0506020423242839886051461142818cee02140bb80fb211e17cc23040ad81ea02b4625858f0cee02140bb80fb211e14ca125c24b050216e41a94281828a307a125c24b18b902b607a800b220a0d3c84780ad02da1aec00d8526815b03d4882834f0cee02140bb80fb005218b484786370db6362407a9105069e0214847867702ee03ec35180f5220a0d3c84782830cee02140bb80ef0c7218b417e85fb21220a040568d1708cb08ec45542838c6e18b426e86350b4a02046ba8c511ae60a0c2658892815b340c85a8c430dea02040564281869e423c2fd909100be119423b859300fe0a0236dc6750cee) (ReplayFast.packedGroup 6 0x5d24b8c0fb030a05d24b6c0db007e105404947d18bae1f424b4c6b700e51ef603e806304de06643de4965806e01ca18fc56d063d256e2b7864092b3146c34549498eaa0ee24a2c129123b0d1c1614787893e12e2397c72f0f0e142a480c29b0585238634f88ea915717642e948a580d2034a449c129026203f4161485d8c12181c2b285d290ab127c835483d86d60ee21a9c06906a51ffe1ba83ac8fef117c3d647d585de0ba432047d384fe408a3e8c55f0ba51f3e2c687ac8f930a5419247c3882a02423e0c51909751efe249879284db039413647b9805a0eaa3dbc6430d151ed601481e88f6704640e8802e8f5b09fc30447a7859a0c741af47a58a321a2a3d0c1b703d11e6e039868d0ce51e6619180728f271a9438f425781a20d7a129c2570d0e094a3c8c0ff20d5093e02880e5049e064e0c980a28f1f00a408182c503d11bd613f80d28c431bd4310478b8bb609623c0c6bd0ef71c741424775889e13141dc4759a15a01ca1f0c07f035e1d621bac37506e61902128c25107c11dc60cd87108ed71cac38f476784c61d5e06c803d04861d5a17dc2fb027d1d9606c90a10e2e098c3b1c24305091d8634b83548ebb1c24355867284db1234136848885f719ac17a42f385e618cc17d475ba1ce0eea01dc06300751d6613089ec8eaf01ec86840b780f602da3a7c0630fa50576031815c8e9701944c5474980fe2a3a0b1c06902c514d622985348e8f112c85e47458a3a40f23a1c51b207d1d0633b90408e7f01ec8b3473b800e3212039c05f00e505a603e816883db018c0f6409380f6024a111c07f044505ae03e816a82df01f40b743bd80ca0ef21ddc0650775023e03d808e87eb02041fa43b980ca0ee21e0c06507810efe03283be83e3018c0f843f381020fca048c07b0121089e03f822687f302041fc472f8f924162394c7c90f311c563e1872e8e231f3c88946a18f9e1a82383c7cf0eb51c063a3873a8dfb1d1c39446f98e8e1c52379c7470de51b863a386e08def1e4c3c546f58f261e02378c7930ef51b963c987668dc71e4c3ac46dd8f261bc236dc7b70f591b5e3db87a48da71edc3b246d18f6e1d5a367c7b70f351a963ea86a48d9b1f543d346cb8faa1e82361c7450ee11aee3c887b48d631ecc3c746a38fa21a8a357c7d10e911ab63e886f68c431f0431046a58f721882007c6b1001d1a8e352800e8d431a8400746918642066413583508ce7018c88445fb8cc641a2247c087091d17e604390468be7015481d45f181da405a201c089080502ae04180aa814f020c05342c78c920b1a164c6490591101604484048813022420445cf8cea173a0fec06b03f908e604382388463021c1184233810e08ca11ac087046917b60438ffe846f021c11b43318cee0cc225dc6470975174e33a85d2828701a40a1407980ce01e2052c0830149028e04180a28153020c054414180d2050209fc069027d162e322858a8983191c26044bd8c8e12f225cc647097112fe32384be8ba319d42e845d58cea17522e6c6750b990b1632482c48597192416542c38c920b0a2cac6430ce50cce33b8332865f19dc1974109810a04220b8c08502e105d604281748b27110c87745918c9240a22c7c06b1fe514ce0038bd88a5b001c5ea4527800e2f42282c007179111de0038bc488e7001c5de4465800e2ee2230c0071769102e0038bb2880f001c5d74401800e2ea21fbc00717490fc60038ba087df001c5d543e1849e1a2a1a9c27f1a490d3e03486d6863f15ac01742838bb21a2a140c72504e71edc388426d885a4032125c68b0bba0c5c0f442218bba1a2a09ec0690279082e1a285e104a90816866870683df1784219417781da12220b9c7910e85059e344836682731d143b140bf8f9e1b8a01dd097043640ca005d0e30016423c003803b179a34ec6818c51040a082c54580611982326416b81ad03da1c043c886c9214e204c602817900f60364121803d011d00ee108803a8177003c35687008077001c5e08081102606140bc90a7211e001c5dc8ba90bda2e845d2826500c2067401d80bb011e1b0c3e886cd02ee02fc5e8844b20122f6205dc007047608fc68b8bb4812b00ac1d7400b800e002c04a82091755025600580070176002c10481670642002c625867d0272025442e8007177219f433c8677175e09540b94095800e02546424139800e2ee45e68bdd0442402409c41678016312c0038209176902ee1048bc08017002c00381671755002e005867d01760d9a07bc04d200d02ee0038594801701f40cc8a8b001602ec80480f71982340c6ba8d6d00c6111c0708611017e1b2c3e78717051a340a07bc00b01764024545819900fa19f41b380f7089a07bc1088007176630645e88063040302fc308908a8273001c33a8677176a2f4419085b912c903de804800717ba344c6678d7d01d2082c22080e1194e080409c8c0f047608f48808cf1034a03dc29e4221800e2ed4642913917b102ee33e83670016084405d4201994e0364121813883df001c1088bb882e708f44b64139a152333a07bc063010e19d433b80d11ab208d411d90888037018c0f7400b8cf219f433a800b010e09e433b8235047206d412e80e5003e0854545819900fa04e4069845921b6006c0b380f682c716b403c40f784f219d40038bb3183232341f8401b800e059c5dc400b9516))) (q (q (ReplayFast.packedGroup 6 0x7f42d18f3f0c1e3ce2403c0890106021c3e885d92042174c23f85650b690b4660f80c901060214442808d115e05847238e6105a20d7c73147f98fce1fe445f47fd867e0b0a3fcc1ff18321fe44488699113d1fe63fc87fc9007200c72a840f1ca1200e20884131e351ff63ef84c303fe1fcc60f80cb01920d7c29f8087010a1fd43fe8321026a3c0a3fecfb71e260b4c7c147f98ff2228c29288b08ff3148429588c28feb3d0c77782d31e6d1fce06480250b5607f23efc7df10721a6442747df8fce212c0ff8c1f019602140d287df106a058460c8833109e150429589bf1e8e13247a247e78d2a1a6c47947d98112021c3e88083004e004c2ec88468e631bc425644cd8c1217520ffcc1f06361cc40ff87e7104a1fd418b87f305320bfc26687f9108213ec62144cd9076200c18b87f3010a1f64266810f02c23a6409a87fd0d3a20644034847887610e423f83ac90831254401483b834a30b2412c34105fe020c043825904a61a142f085db0bbe071434d8847118e236c44086530532155418b8825216e1c9438f86cf0d4a15e4248837d070a12e444548218aea206e36787248fcf0c6c43087308fc30a4c08782b28eff0a4c15944cd8046004c18b812683ff0c6c3988c1f03fe1334417476b8cce1362266c65305fe02240118013010e0c5c40d82930ed6049c3f0810f05661c7c393877f0de21a7442c87e710a2215c40c885309de04d424b84cd1d363a8c2838c769033144c5ae47e789f612bc24a88568ed7069460e41ff86361cc46298c1f0fce06943b5831706c6069440c8083010e07fc41082071076090c72582d71cdd20ee77e82d71ed1208604180871f2e090c73c41ff862e0d8c0d28819010e07fc1038c5a83ff1a7404480870476004c01281e90fa219140ff8343034a0d8c41d824b104120ee28e8821916e21ea40cc23b0112020c0098087004a086c410832118d6206462f4821843608ec0448013010e00946328c37103330bc0f447e7862e08ec18d873118a6307c06080890106008c0098087004a0214093836306ca06a461587e7043620644108c7718ca1f7461b86470a2607fc0f4824b18ea1f44046887c9043008c00981270106058419088211c6e08fc7614819843608ec04480830026021c01288191082043c3e88c7703d220ec19081c918bd1f9e1b180230026049c04380850fce20640878ea702c220d23f3c0230026049c0418087010a31ec0b08c6d104238c412187e69043043c41047e78fce3afc75682d703fe3aca63dce5d1dd23ce479e82d704863ccc0ff8f2e98ef020c0428e2b047e3aa263ace471cb60b5c7314c6d8106021c73a817b1d7531ae120823d1d0130be3e88c2e98cb020c0428241047a397a62fce69047e3d5a62ec5550ae9314e064808906be002a45bc089010e20e44518c53116d316e7a78ef105ae3d2240fc555043616f23f3cc5b06c63a7a3eec7dd0222043c40f47dd8fba044c3f34c5b9d360c8474c4c518cbe416a470c49309ca12ba398c8650e62314447087ee98a7086c1f58fa11e020b5c7b74c51834a22fa627c3eb0b81312624a84f51887044c61fc4af187b0acc37e877c8e630c5c4148731187620440448083010e021461b81c911961f4446f821b1cba090c79c4c378106021c0428e591e5e08fc7984731862e20a442582ff038a30dc3984c3b8106021c12948e182c222ba45fc8e1117d16762ce864098731b6c39b4c37869a23e261ac6cf0ae530ce458834d106930be34e88b6985b1a744034c2b8d2a1fc25adc64916b5308e24684388ed71a7441c42d98ed60b6260fc0230279218634d8860983b1a7442c4c198cc61652609ced31e8205ec7464c0f893e13620dfc1bf03821902606c063035a1a82226c44d06de165c1e04c098102112c38844238a2a108c3454c059da20f4c7654c03836a08c25fec04b00f12fe634d869515b12fd65548695154d2fc603484da97df15542bc4beb97aa034c042903097cf3b1c76485b91d752f96720814d1c512f7607680e51c7d0efe22183cd044a0efa1f9c50707e526be11f89ae947b015409649af811e26bc51e4bd9982a023a5eac08704ee034a5e8cdc70b7236fa5e6c23f036228f25e4c059005d2f162b386690c81026e1a085e101360962102c261050a081451e4bc184c206bc11e8222977b04040a04bb985360d1c1624bb5865a17e2187c665061e1652197c35705460cba5d9c5530ae9137e24984df095d2ebe36587948763144c25c413181f605d2095c131002a04aa1d3c3a700320ec2053c0e7014d235e37e82b091a7235c34b88d297570a748184ba98c4a1e5c2b9861b0959137633584dc974b19ac17b4ba1893e12f25c1c39b09812d7624f84ba96b70cfc34542c785360b1a5acc33f05892c961cf858a964708b419a4a8f8bd216fa545c7770e692a26357876c94ff158c2b0802e94fb0cec3454a7b82460b220c0c115030129e637c824894ef1a9c3754a73845a173a536c22d065d29a614a832a94cb06d41194a61810201ec5304a11810201fc5084a6188d6105a508c5550b81283e24a851093db020c8ab49cf80a602924dfc8011ddd26b6863874c93530eec112c22500e5269607680f4934315942e6499781b2104c01f80b6932b264c7d983d51f5d264e1e483cf1f61262e02380a4930f040409e49738bc210ea083c107053a) (ReplayFast.packedGroup 6 0x30fa44ac0671856369a430c3b507860f241e786631f82151e38c900c876b31b41da83cf079a3f3a1dacfc502670f5c7e140ad878630b444a80ad076a0f341e483cf026631dc7ef85471fb504ce05683b5079e0f3461688950266218415e8fce90c330b444a80ad076a04cc1e7886090fb06c43a748618a960af47e842c18022007c16081e89063072415c8431903615ea099c3c307920f3c33184310265198e44c8d5088630f3c1e4800707861a2c38c854b1fbd04ce1e783c9079a001c1e1806b00d2017401080111f1e35dc7ed8fcf1e4e3ed4345820d01ba160c46b8f670756198c01b840d0bc210c474a8243026631aa1dacc2d112a02b403483b51062214e1eb814d1e3d20c645b8007078601a402e802100223f147908fe31ac60f4c06f8fd718ee08347b282bd006e218434585830756198c7d9840d0846178421882631fc23a4c2208852815f09a405743b5912a30b4056854b07691c6606780c318a50ed600383c3019e030c7f38fc71aca0f541eb8fd91fca21f415e8c5a815b225461683c300ce20c4056871918da0ed470b88b71c2a0f447038067041a374c63b80691b7a2f1c70a805d0042004415e88610d16160c1d586631bde103421184310bc203841318e131b32110401e8853848604cc05b43b598da019c41880ad078601ac034805d004200444298bd31b86377470f83c51c1a31dc1068dd7035a0af4430868b0b060eac3318df3081a10c42f080e104c6367c01e8243076a04ce09987fa90a731b40338831015a0f0c03483cb078e370470584c918ee019c5e780cd0042004400f8861057a1a2c2c183ab0cc637c421885e10bb21fec4298d9c857b007400882bd031e049a430c0210022218263bc021002212dc63ac515075131b60338df71bfa0f2c6fd4719912a152c41846ad8d5a1c62635c263035a090c1dac0b701260ed436286ab003531960338bd318bf2f1c1e38bc2815b033c03480ac913f08fc1218dce8cc7227c33185b49133008400886470c8a0eb2418c067106237fa43ec0210022109c25b83a89063019c712887d17e201ac6ef85031062226262dc68b18a710a42444c43a2321182543ce1b08263672460c0cf0186107c2444861875a0ea42ee88609177030c0d48179031a1d9c7494895950e225445d8695118122de0358f8d116e3e2a61bcf6507ae3d8a616cc2d00ce369c61b8c3f9db60f5c76e4c37985a3b7c2a58c2f87862162616cc2d078630bc42c8c33879e0f347704c2f985a0f3c1e68ee50a963b82616c0671b5a30b41e18859185530b6033854b185736ac1e58da8950f150c5434c1f8c7618bc26c4861803a004409681290c922182543c69d150d30760358f8f04c6030c0d48179031a1d5c74a4a87912a1a6447a489f8cce227a43dc89110f5276639082b8937f178481749af87923efa4d4c1c90af5236e4728df6906f236c41b4929801a000c4d448f38aa615ca472c3cd07a63eea46dc46d1085235e01080110b060eb2461c5df0d15225618d88948cc7198c44f48b780d6019c1e583d71bb522c63c982b091530acc40d857291471fc45d9486ba1f60a22434c86b111e13fc434486b89d213b4435489f80d2303a43ec06900ce38946e284c91c3120c6189883106c621f244ac0cf00d2225445188a9029a227c78748a99146033c44f8fd09147225406780690296055c795889f983214fa44ac0cf00d2019c60c853f1c4a37fc0a78dc49123030c445c343035121f603480671b8a0b5c702487b884e1a2a433c68b0a3614741d44861868e400242dc74516b5216606780c309191d2e3a5801a90af0cec198484f86d60f1c1dc4799835a1d26138801a8e1704b4093851b097102f61dd80bd00351ba623787990edd011e02380e300f11b1e13d8a8682d31094004c37108050006190823f0d8e05a40008009109d1b1e37486e70e161b1c3a48003011d214e11d823f0466379a428c33d200105be283816e909f09844d7484b80c2067c41f4379894a0de432048478a9e2fc47fb47898db61e22197c337065d210637e881d8f9a19c23f1c7e3021e044c49447e3921604444ec47db903a1f6c08987e2903b0444087881c907701a409f802301a520e633b83370d1520d624f866b0c810ad61c184b30ef21df436786fd0af2187415a4833870620be2aa85728c2f185c30c8c3e902f0e042b940418cea010413f860290170e0c5d448098dca1e72403c66b09a51fe6150811d0591025600a80948feb014c05547f38aaa15d43f8c8d70f3d1fa604180870fbf076412942d185a21f7c43088648fbf0b440ff8c1910a61fcc4178c1f019603242ca8661106a216c305835f10ce217c2f781351e2a3c441678efa85a307fc3ef87f905a21fcc3f48595106a202c2db8c1f0196032433088090c160d7c40b85ef069a3c547dc82d31f091fa60ff87f3034a307c06480870fea20e43f4821b06be1fc41a688068feb07fc3f98c19183e032c0648085106605842ca883506be15043fa883b0436225429588e49077021c0428f3b1e660b3c79e483383fe30cc419821b115220e62ca88358196032404480870c5e198426648338fe6307c064808706be201a412c11111c1201e7b68eff05a63e6a168c7f9034a1f7c3f381ff183e20443f782d1115e204447581a50fde03240438025010a058440388df04363cec77482d31e66)) (q (ReplayFast.packedGroup 6 0x176c206812b034e02a430687e3070a043c3f245c5810201ec387841906fa105c53085bf0bb61a1403e807f09820ec484186011cca171472e46e580f601fc40a88cd0c1f0724124460d810201ec03f8e310b8a38f22dfc70f0d0a020403d807f116a176c2eb880511660724124870d0e264154372841906fa0e1444484b900fa020424885111141105e38785bf010201fc20b8a11151e20542ef88cc882f1c3c040807b0f5e1b9420b869b0d2e11a447b85b310ed16fe040807b00fe18342df87b10f5e1be4372884b048d183603d807f0c1a183c123460d810201ec38986e50c1a105a387c70f0bba21fc34b88868e1f1c3c462869711991c3e03d807f0e1e216c43f85d911b22034430ca11039229e43d8485b8bc221fa42cc2a305e9214e08988e08e1f1c3c34b88150bc2221a387c07d010201ec03f81c904921c3c386872920aa1b342ba8a110c36144443c85d9114d208e1be83b08ff71fec411484b8c26105a41bc08100fe183c2df482b900e0d3a3fdc6971055064e07281928fb718fc17c47d786d60ef23a5c45d04f2172c302474992521d2a39fc51309751c6632d86510cae2e520aac1551b411c2e3598acf0bce2b52359c5eb0bd22b2a354c1ad04de07b2071c0e31315198e2b4802e8c070d7c19b9030891f06ec2474601830a04222a6c5d90ad60ff42e6437980320dc41bc829b0e15151e30080d10c05131e1168254895b014c05144779b56052c752442d87a2105401f80db08860dac216884f0e9a43c4357876f070e13d4237442d87a2105401f80db09ca13a41c38a8908dd100627284e909de2c1a1dac07d00ca13140cd86b3109d0b0602683e300f10af62cb8748802301a41e182c1085a00441da83cf079a3c9c42c8011058210b41e183b5079e01a41e68f2707923c7438c82bd18aa019c2008c2a876b01a4033840107862e9c6e183cb078e37046dd871908ee30ba1c6c519097d033e1e28e208043061c052401f892a12b2008c01f028a007c0a48067085a0b0400f83c3002238341e28e1f021a0e3442c401180ce007c5e9806b1bba14b4216810d0786030c0108011076a387c06781a911220d8c70182d710ce0f0c03580690d0a235c25d88370c6218fc17e40cf8786007c086842d00ce0ed45e9852d019e0af41b2854f0d16235c5ae8540876b019c5e9852d0e320ed423bc2bd18550ed638c80cf01860ed2216c01f00ce10b40a281491bf910b6160806900ce36e41e78f0c876b21ec24342c1803e0b040a2806902a63c821c6c54d0982069418b87da8583019c00f8e1700ce01a40a48dbc857b0084008851318e909b631d84be8127090c049424f859a0572125c1ad03d902b62f5859880df01bc6fb83d51f7501be1e783c71be901761e48fc0803f007c1e18021003a004402e85150a2e144c1d4806f0252092a037c01d002204a4033806f1b4e0f5476b406f879e0f1c6d2405d80ba007c056851f17e20f0c06780c3090e109c03788690497019c6d58edd07923b62037c06f003d03361e48f1c80bb007c44a805d00df030c0c881a880bb007400885170a2604a200fc0ad0a3e2fc4035806900ce007c1da889500ba01bc22780cd1be6387c6e18ddd01c2098c26587d7041a212c6eb86b5035a07b416b83631c05033628f8bf10786153c434406f80ce147c5f880691c2a385c6de8545098e153c447405d876a01a402e8853116e147c7d9820d186e153c45d405d876a147c1e783cd1f6a08347b3854f1839007e1e180690496001c1278c2f003e0f241e7866300ba3a9478e82bd0a8d0176056801f0786092c003824f07920f3c066866300ba30b476c405d8996067c1e183cf0792198c003851f17e2033c061805d057a1224206838d13260374037820d1ec209b46358e90819b147c5f880cf018601ac0348eb91df23e2415e84cb0199007e056824b049e147c5f883c3019e030c0358069003e3e3475b8ef707aa131c15e80cd1f0d007e125824f185e001c1e18069003e31347908ea107aa0af42a38f16803f092c12780070786007c762899519fe0af435440cd871a122200fc0ad033e092c1278c2f000e0f0c06780cd0186017400f8263029a3b746b182bd201a1c647eb826d118212244b98e931fc217642258233132e08fc7d1424f8786033c061848d0496001c056851f17e20f0c035806900ce01740108011085a3b4c7e28f0d1efa3eac22783c910c2067c265826301ba3f043eb871104261b042c3824f05820eac746823b081a1cfa216c06907ef0f3c0a68f0a84970f0c06780c300ce0fdc12584731bee37f45dd83c71bea1c64617848901860074008900d031e216c093424b87ee02b428f8bf10786033c06680c300d2019c008801f057a11dc2968bd31be6385c6e184cb091222642f085d9085a1fec119824b1b3d22660338bd30a5a1a2a354c7190d1511de056847707ed141604c800a88ef147c15e8bf10786033c06680c300d2019c008801f091211dc2828bc71bde36f4263868b0bc2176421687fb0466092c6cc447781860f0c06784890a3e0af45f88067098a0f1c1c68c651bda019c23b8bf1019a004400f868b0bc2176421687fb0466365c125c24b113d0e3606780cd00ce226438c820d085609743fd868b0d520e3423243f78786019c1fb8da71b462e8c6d583c71b4a30b638c8c2b86ca1a2a44ac8951866) (q (ReplayFast.packedGroup 6 0x19bc10b499d8f8e19c24ccc1351e1926461498c7c91df0cf416148e7802604b463548b18d2e272a43fc5e710fd228e4d881c9140d211656d869715ad1e263c48b66862b0c5460c4793834a0aa23c4c69716c51cc624a849715f11ca628d84ba8e0f0c1c18289b68d8307245638bee8cc716ec3c4850e8c3318642ba46218cce19042b3c5670cc5187e1c884be8a1b187c28645fb86ae257a2d4c215189d0cf60e881df005d0aa615488ef0552239a189c7070d810ad63948c8485530aa463d8845055231ec34c869f170d0aa615a85fb056a28ec3108313067a0aa429d85a9165a27c45208c65169e2ddc09a852b18c516a615a8313147618842aa88d916aa1cc40e48793092e16a452288158d2e290a2d4c293060216a44584793969a2cca398c99d0d2e26622d4c6590cbe2cca15ac815139218841898555056a24a446c8495022616a434b89991486072432c82930f260ada2d4c99d148a1cc40e4830105262b0c45185a916e10ad615a8990969b1a5c5974621969a17ec5a68a3b06261882471c491186d188634f869911b2238c5a48a5d16ca155432f8521092e0a4c3104b4d8626272434f869911b22c7c52e8c4916c91b8614983010dc128ee19e8c708a6306ac3588530856b27ac51d82b503920a4c18088a30b522d3215ac9eb14762ae457e81c90602044c15a4731870613e43984c8d876e3c8261ec1351e1d2ef6371879c93930cf414e83191392061416242a9977a050401482a918791886310904a8f6b01543da4c898a361e1a593c5230a4a2c9a642c5550b790a060e4824905020ae2640c1c91352092437c879e8bf70c6c2fd4c7d83921fca36fc7210dbd31261498301189131ee2d788f496ab2d5434b8b5093930a7418c89c8953f13fc2748a9e98ef13e42728aac93eb13fc553453988be14e24ebc4a50c8127263a082c28dc3044c37043a9802e00b41d449c58ac6074c2c547b389ea13e456044d5869e135227ec4fd139227d427889de89fb27143d984fd138527164e284f713ad308e04180890182032c6114c758c9a194c3278a5298e30a740918319058931be2ac85e70b79278e4f189ef0a4227a24f1c5250a46278a636c4ef0a062ab2635c085010606524cac995087531961808a40985708546154809865e0d5c4044c6386363c3a3f8c3710811186630c87f098c3013c0514c5b9fba3f941e48e2090ef043c43b4c53873e12e25c0c5591701313630e82b68ad319a42b48640987f14ac2918b30987b40c41988277046530de1be84b890a7214c5f747318e6220ba619c38310661cc6398879c985f124c5944b6d8d3a2db2428c67710a130b656d869915812ea61c28ba8959707ec5654c2b82b60cca60ec0e50145301608884ae856b13e415a4bf1822a29f45f74a7994f21e72189c2a3065e0d5c3328313091e0bd25d3c2930cba1a925b9c5590bde21fa429c81b0571208633482f89013123c42c477d8aaa2082370cc3d10a515e63be86e102b1106620c88090af12da6149830305612c86046841896371a544fe4b058d2a2c6a577cb890d322daa566c33705460d5c1984acb8cd22162563c81b056d29f63ce879f0dfa1bc453e82b69513077412a4a7d8c3e12c253cc6f109651fae3f586990d3a2c82202c45508091e0e3c18a0e94c319dc53e482b9056136a4f9c6670b49265e1a0825c932b404422a843c8f570c4417947298f561ca4417499381f6049a4c5c8e7034a23ba4b9c9730d2e1a5458e4973963e1a6c590492992521a5c34c8b0492532c7c34f8b0891eb239c477c8ef0d2e1a545bc48ef91ce2dec34d8b7c91cf1a6434f869d1739205640a88e38d321a7c5cc48d991b227cc34b89f691b31a6434f8a0891af00ac00c812c91a7129401748cda0be1f22462c6f10f39230631d862f09a522ee17b810102e122e60e2858a916f1f1c39086250566187c25744df9fe2415c26f48b581da1232459c1dd04b9229e6028da2914317a42f78acc913f17a42f78b109133148c2928aee912b129c32047838f060602448c6230d15223e2f38b1491131a5c58d488793c21a5c4ee487f876e166243dc38320891ace3598ad090f30bfc2ca487786061dfa0f3c3a303ce162a10bc2170d2e1a545cb4217842e2e6a434c8690d2e1a6c47a486991de1a5447348678d2a1a6c504485b94161a5c503484b901a1a5c34d8a0a908b2db434b8b68906b190c817481596ee1a5c5b944f389e213cc56341bb837609d411c480d94121a545034805802a05d23fdc1db04b91fae583869516111f96326865313751ece27884f313911ba606f86e880030994000478f83be1eca32ac0f90f1d0ed622783b4815b195405647d981c245721dfc0df077d131e2ed84c6812700f4049416f833605ba3e1c64710691da606d87c282c703a40b14535834214d23a3c0650e8d1c3e28a87d88b8b01f40408c7118de01fc6318c4b18c2453c63e86350c5a17122f6c2750bd91c3602881e88dcb165c3a445bf80fa01fc53444178ff6105c2df460d88be09e4069460188b643ca2e2c5970b4a234a2dfc5bf11d201f403d85c51172418c0d288450fd605fe149830102fe043c82945c58d3223c22dfc69511e1105e3fd85bf082e1a5c47145bf8bae176c3fd85bf0ed21be434b86e48b7f1fec20b870f14c216fc0d287fb0e1e175c03d80810832105c53085bf0b8a) (ReplayFast.packedGroup 6 0x397609183470a3631aa271c49309c612ba6f0c5dd1bc1301624a8c0490bf086c0448083010e02140468e7b1cba0fac0b0885e9bc314641cf843a9707144c5c148b38bbe22ca467c695119d07fe064835f03fd374604180870f15373e120823f1d5d36d62f090029b270ce43f482d08cbf21742e842d98cbe04d416c4d91892e2e9a6c7c8eb0d2e23e23a3cd910e8e363c11e8d928e8f08fc1208dd083ff07fc3a34bd18d2e233a5d5cbd11b69133606580c90112021c26647478e8e354c1684747810e02143a341ff810e021418881ff0e8f0cdc1994339810e021419c8baa83e71d1c0f9816e9b2336446e782431bc11fe619f87f884db14641cf826d1649398e04380890fa1398622e87ac9cbf03a45fe4e5b83f616d272cc5a50b69395634a8a089ca3037c06e8d049c8f43ec1464e1b8c3a0ac242dc69512611fae3f5811310b5039e21080e708aa122242dc6430c9213ec42d47eb8c8e386c32187ea9c37069432186471c3625ca710c6811c0a034a70dc6430c9213ec089811112212dae32188f4961b06b427ec263003513ce20886e889e31924321864709fa191427881c9161a13cc5b54e058a6e211a497c92f022624421c3c043070d080607082008cc70fac3314e03852a086c1954df18a32351a6f7c31b06cd2566323834912b10dde1bb90109bab191c17c8cc10f8604fa629cdd5079e3d8a3dcc0170f71225628c8c528d5b2254017406180be01840328dbc839b037413081af006e08f414286ad039937b628b817084b31a1434482589a8b146c6a24de79032144c6efc0570971376e22f91589b5b146c25f4dab810e09e467a4b3f967e13945894c998c623262372c4510dc936a606b80729b4f09e411c4da58a3213026d0c0ed0a9d2fd61e38bf48eb70f1c1b581b108a21d6a465c8cb102207244144d9d805235d26cccf091b6e0f3c7834d89804e0eaa6c2c6951b031a6c4a94d7d98e2049a6bdc1bf046135e622d80089aeb161c5dc4d739b623bb41e78eea9adf204c1f74d6d86de11241dd4d67802a359a193c299064d35ae03f807d1cb908061338200840b06bc11e82049acf00ac1d54d6180fe098411e908c9abb040409f4d59809204b26aac00d0e9d354e1a083669a9f011c1094d4d81f205026a5c33718920d9a30cc1150efd185630a861890d70374435807288e311042384bb980b207a257ac1231771263657a898c9a8f19d42ec87b69a8b3fd425c4d3f867e07845104d3b894e136269cc30b20c9288618589008db31b642694a1f80b21da250ec9a509a5286e02f912c89bf286c50f8a1d09be288269ac44f109d03d6075806701e934c6043827501a508d6224836f0771070611a8231038217321b0c3610d150e1e1b583c709560e1a696c0dd00e5023e11d808e9a4b11440d6875a9a430a543524d1d853640e268bcdd90b2e37da4b4c037181a25a2689c0a504b929b619d8a6c9a1f177c539c26d0b151aa62ed8a72817706b405d86a891670d0445947d984ce1f620f3c5e103cd2c962ee8b24898f0cec263409381b2024a0a8c33902a110de07c813e86f30ddc1bc403b843e00ea21ac4370d0a10d2685c2cf0d51341e2cb844d21ce07c23adc5970eb60af2681c04900f134063cb857a99fb0d140ec82c299f30a841624cf581da3492678d06719db414429749a3892a044425789a320cd33a60a38ed31bfa05147864ce78b9e17b42d24ce39f563d7474687671ef910ee04180890875337e09d84d8912b25ec44a4cdb8c661362000c0d9000121b6280850310d930fe31e862f05ed2d4e0fa81c2969b2d3434a8b7695fb11542434adf80ae04b24ebcc3f15fa2d4a38cc66b13ad193e38c864e87e3140456f40b388ca02cc1f84cd7876e2d2a66ac085010e40c2668ce6b1eb208fc7a84c439f2a3d341218e7696533e747d5823f1d191da60448cd088ef11dc7cc8e8304823d6a23bc477047a090c73e44779cda08fc7a9440788ca002c621840688c3086c19240b39ff202cc11f8460807f00fc3b441b5836a08da0a8c29d0589051e23b8151028e370a4e4cb2913922d12668c371005d333e204856106e2162a666c27f06bd332613b8238988719d44b58c42998b0ddc2014cbb827e0be2305c27f0c1530be65d89b495ff0a6c17dc2fb05e51cc63988c2f15fd31b62808c6c99830be40828640997f3eac7ae823d1f3932ee5cd821b152d22563358894996f04640174caf853e0a84017497b854a32ba278c97b133613c44c14caf854e00ba583c4fb0a022a8257ec5251651226644c8afc93eb148457d47b38f6627d45834cab82460b2a653c66b094e0a9c3204ca38a363fd4017811b09753276403866b193318fc17a4afd95e214ac57e4a9f89ea2a7a647c5170f6d31c607e80ff0c8131962ed86750d15318e15382f48c9f193c5a04c4986b2034a5bbcc4909f22dda624cafb09da2aa25bbc4e5156d2ac618d8c1889d72d242758ad895472ac45514b4d969a13e42728ab496ab2c742728b4692eb13ec281897491cf008c4734af589f613bc4c0441f883e1a2a558c4f909ca2ac2551caf509da2a8a5a7c697156d2d3657c84ed154d26364c184e5131910c621882b0965b0c144dd4ac7827a1362521c64d0ca22d22520c64d0ca6297251dc517072e11fc83584c10942145c2a7818d0db210d24f8c5550b7527261f58ae2936f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182a10ec023003a05bc06980d502e638bc16f8449001e2f7473b87491b1506ae177860282df38ec1a98e3f02e638bc178821d1c6210fc1278e3700c60404715807d05be03bc15e8e4508be11747218e3d033606ac41f86e70d6a05bc3d38672857b06c421f81011c560b7c15e85970e0621f43aa819b0782390c1b7845b1c790d4e178821d1c6210fc063824f1c6e05cc71781011c560b7c011835308ae38ec7228e430b2e066c43e42f1801e3acc6c5421d887e05cc71781011c560b7c10e819b1c86117c22b800f1c8a38ec71f8d8b0b2e39dc3a4421d887e05cc7178063020238ac03e82df035620fc87a91330dce1ad4878813905e2391410e84551c7638fc2cb8e99078310fc73b83ba843b0404715807d05be10fc0b98e2f00c606ac373913302720bc472290f521e2031c0778015005238f41e08239063a05bc72184571c7638fc2cb836f043a0eec6c583c300f10f0671e8e45087e01f416f8063226604e487a90f1107e1aec2db83c10a0e390c22b8e3b1c7e165c1b785f7077611a41fa43c1887e1682178c43f01de00a422f845d1c76390c71e850702de0dbc752424f82e638bc03181011c5601f408182df01de00a41a58199049e0f0429a86e705e210fc22f845d226638ec7218e3d0272141c0b7836f064211341fc42f1849e0f040808e2b03320d2c0b98e2f00fa041408182df00522f845ef86910b1a38ec3498e3105e217242db85cb1c8638f422785070e9d1a4e0cc82df005606c4190887d015e112437d8e3d051640442db82268b930bc42e4864109a21502348c609049d16861fc836f1c7514d612783c1020238ac0cc81731c5e018c03e82df03563a8c12781011c56066403e82df02e638bc03183c10356008c00e843f1d7d0f0600e802301aa342c06984591c7d093e0808e2b02e638bc00e80231c8a093c06a8d0b01a638fc22b84551c76390c71e85071d3e0f02226c5b705e238c21e0c44d0b4214d2127ce45020238ac0cc81731c5e018c03e82df06a243d4878824f098638ec2cb8d550781093e1a88e3b028605cc7178597020238ac03e82df0332093a1a8c4511c750bc611c8857046505ce71d8eaf05d638dc09d81011c560074011817301aa342c0698e3f08aa116422b8e3d1c8a390c28386931d3e2caa0b9ce3b00ca04047158eaf05d638dc0cc8103020a2f845ef82f10c820b3403e82df1d72391467a8e3f088620fc0b9819905be00a434883511c620c742e48da699eb04047158eaf059a0bac71b8e3b1d72391400e802319e93ae6032819900fa0b7c00e802308a220fc0b98eb91d763afe5ee80d29d7738fc0cc82df08ae435c7214eb9841239ec6c54eaf820a040c0148eaf03f93ace06e8e329d4b0fe418e8ea49d5f2f7c5f081430cce167c32042df84be3acc72280291d5e0b7c2d181fc85bf3abc71982651c6e0bac16f4eb7806e1ac2759c2671c653abe71782631c65342e06f8750909f0f1441e483b837e08e23decbe51b151d8606e8751801e362a37fc26122291ac61018e2c8b431ac43a842878a2612fa07ac2090406168c6c58e2d1c7620ec13e8608801f38ec0078e3704120a1c717400f9c820844104820f1c5e38b40d6800f1c66098c12587030eaa1684722827f01ea1ef4074884f058238e2143c20f1c5a084471a8d0b0d561c6c37f90d31c660b3c13785a11c8a0a1c7188279010e03a40338dab1c7e391c0694287841e38b411e8287050a02c43b0400f9c5a0b340748e2f00c638d41698e29130e04f4715801501de050c03c82c102da01f426183c31c7238ec71f804508860dac4a4800e9d5338a41758e368d1b1a3403947998986132c3cc4ea79076362a16fc2df1c6a38a40a78e409d4b16dc11c4ea3888638ea5e4c375179139e60ab8e409c8f06b413180e108be11747218e3d0102110c0328e771d4a1d4c87886b521ea07b40cf819b059a38a44c38e2a907739dc71980e1006e01cc35b89851cf6391422f845d1c8638f474f82348f33050471440f5889e03d472145a19c6603a41608e3906d616840b68e471c7d168607482c11c7220ec0258e2d1d4616842cb87530d6a1e6241dc0e9098620ec7148e7905820dac71c4e79827e00540b68e791c7d3a961b78449046a0eec3de8e450b2e3a8e1048e2e8f7b130c751883b0f7a38a241dc4c91c811ef6074813f1aba050c41d80151c560b3413f827904fa05b47198e371c6238bc71f80e103621ef2751c45f1d3e390a750c0df00e5391e73c8e46851308f41444e9f898a39021bbc45b06ed1d3e03191330e9e04e400683f890fb01fc43e4e9b8b2e114487886ab07763a6600682bc9d2339f4740c20f1b1539f60708271079a1b9207ac449088638f471f808901e9391e7238d8a9cf738cc723c26701c20f343728e2f0c22080c71680371c8e01ca73cc209041e38bc7168d251cef0f2c7204e759b1639be1e78e409c9b04f40808e2b033239261b18e368b43165c1b58451078116762d0859c960f2c1c70683cd1fb52c1e1e283c91c3d1ece3d98503160d2e96161906500aa04a24abc957048208f472649579c9208fc77948fd92f62e9247dc95711fa044c47d4957821e04444ab476d80b20eba238c40f08e216e43b690f907e904be02b812e88e3103c238492b8fd62e8a486c92b02262432736c1130222244a735c0eb1a0539a65ad83430255) (ReplayFast.packedGroup 6 0x7243cb87210eab386c2ba47538cde23d23a8c0190ade413400b812688630a54218474f9c161044704474990063c62388c08b12ae3bc41218efc8e13022c11f8c428e0b005c01481288e070afc51e46e7921a044408789da8dbf039405446bb81d22f5235ac455080508d61e4823487e7112c1f94235844a08d2358c21b18dd16f607f88d2864b16f461c83248d2703ec0b8469181ca1a3602780a482b3043c18081590dbe1dfa0b4c5d304b611740b4460593ae2df22fbc6230c5a26fa2e4c02d046208dc13c854c8b8f0d5c566810121750e861d0838c8a6b0cfc68e80551a71140619f846986160d9a00cc02b0032049a22dc45b0222044c487445b925a043c4ee4405880a249c08789d4880b0444089890885ef100417b84fb0a022bc21dec08908b6034a1b7c951021e281a1a9c68706cd0bde20082f716610d4623f901885ef100427a8af885e314845a442ef96a22c9c5b242e399d201ac1718e9d02a636e2171c14d0292368a167d02d0a7d09fe318863f05ed09f632288c284eb0cdc1b3424f84ce1d5a10ecb0707a6385a102c5650abe16d20d5c07b04c208fc86a417b852a0724701821b0c1e05ec15b4173872e36920b7c5df0b1505561a38a7a828f056c53440f58bb608b42e940c38c7a18bc17a406b828e053c0ab8154806310943f8401d8842029c00c8404801f0cfc69c400d8a8e182422e85d2800b05cc71d8e33035638bc131816f0986001435b8985214214d40078031003600341de400f82de130c00286b7130a14d471981ab1c5e098c850801d1c7e110c1dc800d05de07b2002c01d027a003c6c58e33035638bc0b784c300d6035406180c1003a2f845ef82cd0cd6001472184cf1c820f3c1a880731c5a00e407a81b7179238e2002c263001e362c035844f17ba39dc2268205000a252438141ab801e362c00e813d05c639e471a416f803a04fa035c06b1c75059601c83d31d4103d60078d8b003a055c09e82dd1c6900c62cb803080d703d471f806b006300c4722406b801e362c719806b1c5e098c3b0816e81eb38cc0358e2f04c6003c6c587611cfa06ac1e684431c8a1d242c680f51c62021c13c80d300d238a40b2821d01021d2c71e421d80be43d450d86d50d56000c09a81ec82cb06741278e3681eb01ac717800f1b1638cc13184430ec20f343a4858d1cfa39140d581b101ea38dc13f821d049e38a44528085011238ac71e836f0c160bc42db87090ebe089c0b283f8849f067c3fb8e42843b01ac71781b100fe110c0078d8b079a38cc131876100be007487a86d50d56130c0f68135043903d60358e2f036201fc221800f1b160f3471982630ec2017c00e80f521ea1b5435584c303da0b5c10ec13f1c5103d6221800f1b160f34719806b1c5e098c00e819d1c5203d40f6870321421adc6968005027e130c4a440f5833a38a40358e2f059a0b3c234406b801e362c035827d1c8a03d41278e3e81eb38ec07a821d200a38f207ac06b04ea38c412f8e33001e362c71c803907921d840078d8b040601cc71686bd047a1dea035c06b01ea38fc8658e3d043b38ec07a8e3f00d60d4c72184571a6238c40188e450b7200c472284571c66003c6c58e6f043a1ac21a9c00f1b1639bc224808101ea38fc7198761001e362c0188e4504ce0d4c75b8a1a86a700741a9819f027a38a207ace3b001e362c73d80f51c890a2613082888b430f7c20d84888a6b003c73a44699c9a38d2226c3cd1d410f0601b868c835738ec71781ab1c5a0f047228e7d0ea106ae13180651a1610fc00e8e911c8a117422f8e3d1c8602041b78e77089a20fc38890f50d6a1adc87883b90f320b340d58e80889b00740cf8e29001e3a7c6c582350ea61d5435a86bf05de06aa1e0ce471d4d0d4e0cf81a11d510d4601b80d500e50c86175814085e3098c00e83230d5608145f282ef859a04f2172c55f0b15087601b82670ec21b940398e2f0d6e01ac382826717821b947188d311c5d00c671982f11c8203b43b0845906a200c471886b70e0a0874717827d064100c60078d8b01da116400e8be117be0bbc0398be5006200e401b813d027e38e471682e505ba0f7c2c387ff1032123210ec01d214219cc166813d043a38a21a8c00f1b1603b422c808704f222945f2432180d6168c69882030c0a38c471685b717810bc671a8e41001e055c6c542ef879e38ea16fc5db04b90af6261900a849f39ec71d401d8ea200745f2421d85ae39220d5c1ab00e5081669681ab800607b20b9c00f0f79040e16b81ec803b38ec08181731c8a09f4717801d04f238c4719827f1c6e19cc1678e35020238ac1908761041a0814716401d820605cc722827d1c5e018c0808e2b04fe38dc13c8e31064206c47198761003a034403e82df00561bec355828b21ea089c22485b7035505ce0b98e328357404471e417382e638bc0808e2b020609ec71b82751c620c843b082050d6105ce1a887610ea2007403181011c5601f416f90f51c7639bc74d401d820603140808e2b05be007401180b1033606647218e370fa6003c13d8e451b1638bc71d816f9cde1b92081ce3b02063914011801d02de034c0b98e2f05be03540078bdd1cee1b946c5410382de18245ef8be10202040c082824f1c6e0af40d58e3d0b1a087471d41ab8b8e172c0d58640857b05bc1278e37020a040c5f08bdf0b3a)) (q (ReplayFast.packedGroup 6 0x13bc46148bb85460d5c45d8acc9bcf04740174c478d36311a565c35706222b2a55ccab91975373e4bd86ac8c4312943104dab853a0cdc81c831703be1d040a88da981f604a2401c8031f9d369e14e831719f905560aa84ba9b372064086817c9b2f41fc0d44aad893e135440c45238a4a148c2958aac9b1707e41af4d6b8d322afa6a7cd4f132d211618b8c4c90832fe442245fd8bfa17fc0694747821e2102388c711029a1d1a63ec49f0c412a1e31f83b090871ea425d41e58d0a09720eac345097e210c25184a103ca0754017474f852a31f23a4c7490e9e052c207cd6b150e10442078e84950f3ef420a8e888e9f1d3c543840f082a366a6b5ce8b1f96104c7df4ab5a0de0652382c34915690b2638282c897532ea46164719834e034a008c0110e311836008860c8d5b00443564a8980222a220aac01102a930e60088c3891fb004447e472380221c8a1dec011077916f600885bc8acf00442b34621802218826a5c01121952f260088bc8943f004450f46f580221bd26a2c0111c4129fe0088a7e9a4b00446a24ce7802236aa50ec011143932de0088d4a8ed300443b44c4980223122651c011194532be0088cae92f700444bd433d80220cf25eac01117a92fae0088bea93db00444f649a5802226923c7c0110f1d1f4e00887d281a700440694c8d80223fda017c011005d1ea60088ff48f331ea43d1479394c21e643c94c0584360c925d4c69b1ad526765d4899c906b178441a4bbd860a2672545c56519cd0c9e0b08c0515160c9a0c9c05303252ad62f080a104b52aae2838aaa93ef02ac3fa805105c925b6320831f80220c7a477c01111dd24264848ab487f31a1c734413982720fe246ac5dd203123461c888568f231a440c681270f2204aa3aec75d17792276265896c912f004408f8cb68e9f1d3c6cb487f8ab221fa43dc27113ed21be1b58d24909b177442648698bb2213628a8b5a9087362c164401190d216cc0084069811a1b740c14011802221a4831884310990046434886f00220bfc0348c1910f613b409a88970b563234468489780d21a5c2d58c8d11a921ee44b8697113921d61c1855310f5004643485b3002221be437869710e9368e3a38477029a1c426d0d0a10d6e34b26c5c63f097d36261a480a10bc209726bdc63f0589210e34b8842815b154c1db8573175e02b20bdc7950f3e1a9c37c86fd02f535ae34e8abe9aab1a144f54b6d840639624f5c5cd0ba609e46bd49e58a36130216fc25306820b7c0dd49e38d2a2db2223c9e313ca27aa100c447040134e669c8e8b01c239fa69cc0d901b63ea269ac23d1ccd34c634a8ad691f301ec0408e6491d723e434b87e711d523e63f388f88c9b194432647199fea12fa356c7190d59342e34b8b84871712ac021838a9a0f1a5434d8aea90073f4c3088faa8e93200c3a48e53082a3c8a23ac5e106a11176223861108e909a621789ce844703d422e86a882df157c0b741b1836209a411149ad867608b43c5496d909e26b44b6460d810e18323b8c07d0ee127de06b86e493cb27dc29589e499eb148c2908ab68f4b191c3d24ce98d2e2452660c9550d2e254263bcb470d2e2d2a637cdcf000931361a281d9059530e632082c501fe2f22484c4c318da13a4560466397362d9c5ca866315d9234e48488d282ab18fc25084a3067a055255acc6d156a13fc59844ad887212b4219416f83ba05ba40bc553102d2d4e115856d16a5027e251809e964b225431d8b24908321042974c35802636225f2c45d0805198e2ac8662926339b4498810f13c12f860958af1024d042e09d810a937b17fc4d04723819225ec391453180fa141c225853091fb073c0ed802e825f410c09747238cd6429447e46ed821e04444de46eb893e0ec2286c17d0dda1bac39190550a1a0aca4efc6dd20cd24be4978111021e277a1f8c4fb07e1027e04f812697bf06ec1294bdd8c6618ac31c863f10751936329864d14712f364eb8b6690a31e6442845c7854e171a5dec2631799040e13781028b4311542d046bb868237ba000c199000117de28a85f680cf019c35d484f8886213a30fc5190c3d02ce84d80b2971b00cc6d44b7d898a34d2327c66f0c9d1a460c6869096a306143494b0780f635aa578c49f1bcd2af628984c086f319ac1bc4ab9854e3302550c2711a0d195600a8654880f19dc203464f8c9a193a2b4c2a50ad114965558abd0a4a2ae254fc0e5139d0086072802095130154830442580a60dc421283aa8fb709e42e58a6487a318c43ed421d843a2c1c1e783cb078e382a10ec21d15120f541e88e1495133f541eb8e06843b08747eb48db91b63f0a502c5130a9d280e5de8fec90a30aa42f0885093b72814501487b93b621ea303c45f0c0d1eae0fd87aa94f7127c2694a058d2e2812530c5e114c12776277899893b730d43bc49d58aa6166210ec21d1fc5255e2ef8341151125266d084890a9d24b623683d8903715d440d87bc924f05844aa490d9f3e3a3c11f8fac921324245c885ef172d24262f485eb1719234e5ca8b9d0bce2e6a461c4fb15f522962e985cd04f2182243eca9f18ee2a842768af090af146425c47118e22255c725483f89b203e456347bd852a0ada3ddc21303fb09ec0fe47a7867e0c6416186330b291e662ec885085cb175c172477b85321eea3b0c1c90f2e1c8462685748eaf) (ReplayFast.packedGroup 6 0x121421487a4867b0c6418787a70b2a18b4319833d067e29922f7c69f16650bc634f8a4485df0bc41774501965e1a645a444e19bce0b12249c493169a0c3c3d38319041616543308b770a8e083c27088a11e22053470044e189c221fc70044e18bd2227c2f784e11679124e2498841062e140236bc69714bd140624985010acd15e6007877b0cd231c2280c33f0b4e15e414d86690a0207ec710457984163c342bc8af9026a28c22bcc6d7026a15e236bc9170ef2292a2bcc9390ef22ce22aec55d1f81124e2d584930af20c644f9820b0a8e1c2c78886b18bce04d45a745e78d2e2892249c5790b5616bc18c89f30416126c6d585e709261ac434b8b3a892716bc249899918661a5c52645e78632126c6d585ab13e6082c3cc86d714562bec535834d0532179a36bc1350dad1e662a38a87111e3c42358c8330f2a1b343bc893311fe1ac448d477982221de22f3c3190b56126c57985e713011b5e5168a0d12c219543cc86b08bcf15642f38c048af327cc36b892114462acc5528825022204d42bc46d793e62a4436b8937022216bc59b8779870629e441946d793e60c6410586d7122a04d42d589530a8e251c2f78f108daf27cc54888250ef21b5c2d585af092630cc5c38b7f0caf195c5b94a9195ee2c7c18c820b145e04d42d58a878a8e227c78848e591422b62233c46715d121fe1e78fc885df2cbc5bd852b05dd0bc659382f105dd0f1647283c51be914fe12b853e80bb21fc02e4a7f85860b1402a901a90ff16cc10b456791a621fa2aecdfd07923f1202ec05d14fe2b4c27c84ed09fe2c645a28b75062e237c40c811d0dd62a1c2da855d0acd2a1e2c38e430ff929fe19f831920c61e9c60c8595154618b4319833d14cb0b140738367035203145328b510c05017602e821694e716142c18803950e1ff202ec05d0632418c60c820b14aa26645a1405d80ba0c642ca86610a8e200c50ed02d11692116332829b1a3a0c6419f8501040638821a3c3470595126e19f88451b4e076424d889280bb0c6419f87a71a5216543198661058a151c7e9833d00ba1ace3598ad4867b0cfc18c85950c660b1431887a720c6144c1d8811d16b6161c6c980e703a20cf41c885e280bb0154094802b1f8a16bc10783ad00b9268e34b894f1522268c5b049f386320cfc68e800f053619943bd80f921bd247653f897b0f8522e62a888b891f30714124425b810e020c12d4107820e3932343c6890d0e29ca471c5550ae6238c35248ed8d2640c2254c4a9105d21fe2a38fd290d318cc72546678cce127c720480b8222044c48347e98922215a3a0c0d10e81126631f84988f2714743c9445d81c211721fcc67d07f11f9e4f18aee896b12d46e747e18cea21a23efc3010fc11b5603e88f88c3f128430f447180ca1b520b4c1690b9d110622084708177018c05d437980560de20d5c0d903551dee14d8ba48e83032c50e46e5867232da11ac0390469196e7148b3e84e309c437246558cb621fa02ec05d1bf9159e6c982db068a20621a3c05711250d16333883e841735340a082a116b1039e18b8c4d024a369c10583468037006c6d3801b03b216b45fc8317108a126c10581d9062e211424d87e90b5a0d142d38347074e039c449449b809e01245ef8212868f211418b81d9068e049424d8bdf01ca0292105c1d9041606ec24d40e799fa18f431f8c4d0b5a076444b811f093616b45ef820906f6039c10e449b99fa0764109804700f21f7c0628bdc861b0dd4182c057075d006e2d3801a85f309bc1d842e18d2a230a00dc01b0cd20a6c0fd830d05f20cfc68e8655053619a418681fb05ea0be419f82e10fce157200dc01b0d3616b45fc8503148219bc34a897314ba159c5c3401b862e0cfc00d829d02a2164409187408037202c34d8a410b1a19bc48e8695042e2d2454a88ed14ba2e1c478855505320c1433887c70f8a1e5c3bd8c5d105e126c022801a923b19bc28185ad1081202e18b891c8acf202c5de4347868e32aa2aecd1d03a214d400785bd0a6a0a6c334830d03f60bd42b388071bb627ca0aace5d0246055219ecde7067a0b2a24cc29f1bce0e8465742db862e0cfc31f84a3094223ba137c39d071e379c3d4873e80371cac09a8c5105b606b4137801b0df61a8c2ae84990d49277618289dc9cb305046a684a30e7d247624f891d0cce1a24725883f058928d632886531469394e1498a14887b0e5c21e44e3824e00bc1c7801083e741742718b2a81e703cc0f94d13802e073c68947418d261d02726c13105892476333849f107e2d7244bc91d03be074444b4e4b8c7e0a84563491d868e2474165811f195d225e1a38897195e0b12164c29f059139260e4808d1ccd391e40c80191bdd39162f087a49c870e5414f8de698fb191c63e4e41907e206271fcc71025138f62538cde9c77128c7194e398cde25ca71bc517209138d610d81611e7d38ce0f181d3005d38c61ad82f29b9f03fc56f448b818a034424543938726373a717c0ed091538b622f854e9c5702cc0054ca78c8a19d42af8ca699bf19ac66f4e2989f613bc5794ca3871e328a415c3370bf5174624f882b16b907060e085d09c430b8417c4e1b8f52190270ac6470c8219ec25d4e0b809212fa703c04f04b90d761ae80d285c30a6c170813f01f20b126f3c1251bcd377e6ef84ba9bdf2bc41d586ea9187))) (q (q (ReplayFast.packedGroup 6 0x21c434d887286bf16d410187d880370cfc035801b0ffa0a7c165812501ce34742c882d103fa18e41af8e43096e0e442f18b5a86bf006c3d3806b0ffa18fc42b833d890a087442042c986be37f426f8fce8037006c164869280bb1494512401b8b562ea410187d904160b8c03585ab02ee006c330805d067a0cfc0e881df04061f646c981fd06e20b6c105852d0c920aec2ce83270a760d7e169834789be052c793433d80d616ac330894a82ef05dc48441d783ae0e540fe40e781ce01aa164c33d00d506ae0d586b283fb32bc27041f99af612fa0bbcc6d0ef1041e289902e80bb159c02e406b80d60c5c19f8825041e01aa066cc490bf21bd42ea406b862e01ac19f81f9019a3474164834712c20b942da40cd83f20c5c083806b067e07840ef81d103b20d7c06681770a9a02ac449884506ce07f446d87491cc205344c089a31bf637dc6fa842d1b29268e48a814f1b7a36ec2168d8c930338346cf84151c3d224e0fc869383c216d22a6c1e103b201ac18b81df03a20d7c06681070fc221f429d85231fa238940a58f2a82ef01ac0f081f90a9a11540bb833f083a351c2da454d80d607840ef81d903f215340558485034e12242f884590b6a0cfc18b836703c201ac0ef81d103b20d7c06681f9020e21140fe825702a21a4c0a6887b076a37dc7008dff0a57165c29543b585a6053c6db8dbd1b6236ec6e28d8d04c603641da42d39c2e370c7138e251c3a132c1698aa090f737746ec814f1b6505362bc8893130205347858e4f10f63c424c0ce8d1f8a21ec7e9489382ae052c7908f2d10f6395a2bcc5791efa053477a457982ae052c77c454d8fc228721afc3a7075a0dc42ec854d005615ac2e982791301033610e8a1d00d60c5c3f081a70912115422c85f1020e03345bb84ed09f20c2e34b8af683f30c5c0358675067e159418585790ffa164416582130c66224c0fc85a3009e2664545835f06a526662ed89968af316ac03585a7062e077c0e881d9133215e442049998aca0e9c1d683710bb222ac01589bd130308c409481508af3087403585650cea0c2c6c985a70b562d3418b8107143a1f840d383a7091217f422b84551082033610185790aba033470b8dc31c3a389c712891b09962a82295cacf155e14ac55d43ff83f20ffc069825706a525862d587ba87ff17f40fc89a107fe034a079c59701e5252e10e8ba889bf0f34790814b1f890dee318802b028215ac10e837b07d20ffc812852309be2f542498f2b05a63e424a3cf77079a3dea006c00d0b9d033e70780cf1c3124ce6eb8f67079a3d92450c41d15f922263fe829f0f7515e64508ddc864f37747c683cd1f1d01ae193806b0f4e085a193c31700d60cfc0ec8367042e0d2c6d5806b15460c3c2bc894b14aa2c5c546832716bd15e64d1888886170c2c2bc4901801e14d46d48acc80d701ac0cf83171a7e041c472c69b0d2a29744ee8b4888ef11dc83648a19f120f247c6489f818a06a244ec25720fe1232249cb291e1a3f447468fc51f9e22747e0419f8cde006c2da4107867e082c14d8a7e80d7067c24982ff067e01ac48082cb11262d341058049020e169c2a388d30e2b3cb40a58e26820f124c17f833f00d60b2c44980491202067c2c885b50426362c1b3406b833e124c17f833f055607840ef8203041e07642da8dab169a06d43ec820b113e069c420810706ce33340358257025200ac1d6821d0be21224808840d019a1c5244fc2ff0fb2082c50e8c2d00d604a401583ad04391f6619f829b0cd20bd414d86691c411d7e34f899a8af30cfc32485788e17287c1b881d70759149634b8a228a47148c2928cf515851ac6711814b1e5116e66f48e270b72387224dc8b5043906ae38588e4833f227c2d5875f0a8e124c17f87d90936067c0ab814b108a082c3d381df040603b40518e571e423be443d8f2c833f124c3ec875f0f4e16ac17f849b1b56151c0ef81b50be203b442280a3028601844508dc31bd2389c70b8e251be6367c3588451033e06aa3ecc5ab0a8e124c17f87d902ae052c3d388450416080c7938f091e423be448bce7d1e591f662d5875f0a8e124c17f833f0f4e16541018633058a10dc45087d91c4e377470b8e9b0e3522865bb814f1142371a48ace1f029e370246dca990d2e2a723afc33f09260bfc46d81a70b5e16ac155849b1b560c3c3d385950416077c101820f036a18cc2a38367058a25c412b812900560eb410e85f109124044206871502ae03360a580cd1e411c5648a89170ebe1c54184891b1b860f1c6de491b829e0b4c6ee4917922e0f1c1b58dcd1c3a0fcc71249179c2638646e5836d07e524566f28e110b7238223ddc7bb06cd23fe059836691df015c02c82ca91b7124c17f833f061e126c6d58d9706cd227e10787a68fb3387c6f987d91c4d159e249833d062e159a447c69715d921fe5a38b630a562e72419cbfd00f204941654567867e159c1078825a0560b2a2b3c0e70ace1e64289847316b629cc6fe8fc50bc60f242148fc08f3337f47e783cd1f890f1646d83c5135e37ea2b3c5670ef313fc2768b308cc3121424c80c10196123224cc519067e0b6c42b84bb0722047424c88ee826704cc6fd83cb1bed04ce1e781328acf0c5c2b3858d1f8a19846fe8047041e08247468f5d1efa3eac27ec1ad0eca13f2330c33f1a520f341e48fcf1f82) (ReplayFast.packedGroup 6 0x144c0fe81df011208145ad85e3072e11fc0a842058366002a0a5c33903fa240204ac11f0fc201840aa81e1067e0c5c00d82050ef6008c04a836706b6052a102c11f02aa006c2d981d111d607f20efc5ad0035018608f81a502aa083c00d811f02aa077c0e88d9303fa04a403081d91b560cfc07d82bb20621f840f08095045e052e64681d680c3047c0aa81d11b2607f40f0801b062e0cfc1b381df025203ec15d81d90bf2180c13d85b30b5a069c12b86f5210602cc0158a7f07861924102854b04de0ebc21187e1053e41dc4698217121a1ac40308b07029a052c5d5429f829a0a7c27d8972853f16e410b426f823e0554102854b03ae006a102c01b062e0cfc08f836702aa077c0e88d9303fa04a407d82bb03b217e4301827b034e095c37a9083005629fc1e1820508fe0f7c35a814d10f60ed46fe8e011bc637dc3ad8df4840b006c08f815503be07446c981fd025207842a7851503ff02540eb41fd8036144c13782db0971055608f833f00360c5c32490391442164431f86390c6618f414f81ff05f2069471f8075067e288400d83170b5a05520fcc9f1170216ea0ebc20f07cd06ce33a8547013106ae1fe88aa833f0e1458e419797262ecc5c341398d322c0a092c9d70c0a2f342908b4a823f006c08cc5b311e9006e18b801a81e7094c12e85db1075006e00d820f00360cfc412401b81e6069408f80f3062e003c00d833f0249006e08f8d3f023e006c079831715ea0a6c29a86490232306433587ff0182032c246821d09bd046608f85350536006c0798317001e046409c411f862e03cc08f8639067e0b14092c18d11fd047e6c9811f01e60c5c00d889719fa00ac2528633158d047e00d811f10d241ca08fc0f3067e0c5c09282c5023e04640d9801b0273306432485b50c42225a092c2a10c6618fc563801a81e70cfc18b80f30c720b0c0ec833f062e03cc31c8197058903ce079801b0cd60c5c09c8125067e303c71e877a824b0cfc00d8d1d0cd60a6c60c8649027629fc24f86eb0f8606dc5e48581186a1f840cf8d8e81e704940ec831700360cfc07981ab058a18fc66d41ab8366049402a833f062e03cc00d8c1903c207442de876b0b69049618b833f024a0b2a0cbd08311fd055619f888882a310cc21a85e1210504e618b88f51832006a092c01b0ffa18fc319883e81e70d3c67c813c81cf0024452406b92ea13e44c1401b80d60c5c00d833f1cbe0b2a035d02b003704942d7801b024a0c640d2833f0b2a18cc162812310fa047c08c830f04161e9c2d58649040607641b38191031a01ac6a388510a8e06d444e853f01ce1c2c0798523029a3892073c493043a039a035c1250632165431687a7067e18cc162801b032219241b38361031a068c1878d930f1e076410181a5024621f4086806b090a0dec2f141259316006a079c2c9064d01ae0358155074d039e2a381ab0e29033656b8a9b08d62b02035c51b0a3a0e9a00dc31700d60cfc00d80e9106501c6566835700bb3574179401b803619d4035833f0c92039c477805d040a01c43fc8d1d0ffa16441658d930c7e18cc14f8e4303fa1da42da80cd13d6084c1a981f91b2d03362ed89a1014b168c109407180d6006c073805d040a0cfc47786750c9207640f081d106be364c0fe82db06e201c40a882c5097618cc6aa4071867e039c47781d900d6006c02e81e106be364c24c80ab03a207f41b8836905b616d41058203040a19d42db8649057616744d085d506a62ed42fc80a5034e2f5421f88410a860c7403840a5859e04945d4405d8f4e0cfc07388ef0b5e01ac00d8df107560da46b38c35063e1ee43b485ab0cea16dc0ec8203108a02ac1b3820b00c2165431982c5096e1edc0528543034e033421f825716a20c7436a90310b8601c402e88db029a03cc22b81971bf637ac6e48e01027236e20cbc915123636fc2088d8c81e721ec079891b026a37fc6e48aab1bf103ce6e28dbd0a56371a038c6d500e203cc0abc1330f3103ce03080f3122a052c19e8dc28297053c6f98dcd1c4e04e60cb820081e715e40ab814b1e123c8448b8f2680e317c403881391bfe37646e48df71c0236e40798df8827315e41fb8fd11e1a3f147e98fcd01e63d02038c06100e221ec16984ed029e35cc6cc8dbf1b8a36340cd826301b214c2038c6d500c201c42bc815702963c246b98f251e56098c0cd8507027244ca052c89f205a0b3c30480a5024b1214092813305920472092c485024a075c43d82c9029e0cf61e58dbc83af0f5c1a34125922a055c1a340e780d6039c0eb8d1d0ffa364c31f812483f3069c1ff41d781ce01ac0f0835f1b260b6c092c49907620cf2073c7a700d60cfc00d8df10b5607640ef81d1040621140d980ab0f52082c1d88595113e40b481286090936029602e8523029a37fc48d8dc4803701ac19f80e70036144c0528d1d0ffa0b2c0d98639053e04945ad81fd03ae0e4472185e283af01ac00d80a5100504764a38dd8814b039c035833f023a01640fc81b303ae039c0fc81b300d6006c08e80590a260cfc0e881a7093207f405285e306e238ac5ad41f9823a161c187835e823b01ac00d80e70762047416d81b386720b4208ec3b10c621654250863b0c6e0cfc28981f9057604740928649157206cc0dc8541129221341af4233846608dc06280d10dc900ee01d875c89bf)) (q (ReplayFast.packedGroup 6 0x1a2184ca7d1351078600784a50631053e34d814f001e068c0f084231caa1a545c382db8a2629040d58b9914ba1c9438f82930d9e238a0f0c2f9001e12940f04279927e27e43ef8a4883c3003c63a86710f8e1c8434a869b035728244a9887714b9053e25b8319029e0ff418c851303c2053c0d386df16ba1bac1a782c10426163c0d541e1829e0c640f08f5d0dbe3a3401e81a304f2152c7e781a707fa31d433887c70f2e003c26186eb06fa0b0420388f31f8a0efc6fe42798a2628145568fd1068e11f41f28e591f820ec47e28dfd1e1a331426580d7046a3f320f0c1a30cde16d20a7c1e10346003c33783190a26053c18e82790d2a15045ae86eb021a0df434d833084f32ab4167414f8632144c0f0814f01520c74304827908ed07860d1800f040e084418482db03c20cec167c6950d360b3a19dc5130cde2d74375810d06fa1a6c34a8331909641b44188b8683c31b7c203854b18ea19c43e3869503c20e4483642db85f20b6a184c309001e19bc18c8513068e0d941b184b9098218fc084810d06620ed218cc1a305f2003c16dc2db06750c260d1800f06120c6225bc00f094b1a5418f449b8976377c25c8d67024d0fe634483f88933128446844938cea27aa247c00f0f4112360cd853088830db4220446b809e1e42226c20317bd10160bc84048633101c63a86710f8e1e5c34a844d0eae0c62226c9d31402205c4e5431993560c644be440798ea19c43e387210d2a101a18cc81712fd0c261848e4706310cee34a833b161d0e463ab8390880f250c4fe87df1499100e4b982ab070a15ec3cf86fd080d03d607a8223080510ce6a9902d01ca2f5216dc66f0d36290416d44238c8e19d42ed8106880f24c415c43fd9cb223921cac3850af50e46489808d13a50cee4a1833f13f90c0e27b897285d71a6c22d420b892e348202ec66b00b906ae34d86950e2226ca0d1c5b1023504be1d283951239046e09783fd05d60d0c28d811b0bbe097419d8c6d031a2d7208dc51b025e082c181866f034a21b463681ab16ba0e941ca811b123a19e46678407034601e2175c3fd025e0c0c007842318da127c33583110722059c3a184d901d20bac1094423801e04bc1fe8303075e0c621ffc513159a042439f8ddf13250ff6184812e87ef146c00a812115690f8634a866f0d36212c4b9833f12a50ed634a869b10962a544a98cf116c904be2d3812f06bf19bc4c5412f825e082c181835f0bbe0d0412e80e304aa0ed40dd8326876b177c1a0825d06ae0c440b38a9f0d22343a1afc66f11ea0d7c097820b0606003c1d7864f065e1a6c34a895314122a5418387468723127c5ae8ddf07210ebe40c8af1093e0e4666f812686d30d5c664412f825e1d4a197c2a3066e0d5c197848f00b90d7e1888302864f0c44109412f834a082c181812f0bbe0e44188835312d61b7c23b412f825e082c18186450b1618f4317856306be0c9c1a082550376332450943278c8a0c0c097858b0c5e0d7c36f820b0b16158c193435f8b8e0d7a097c1a5025e177c1b4439186ae0c441a94327846e11da097c58304160c0c2a387f5001e04bc82183a90c8a19bc1af8237199e1a5434d821720da341c22d832716ca0fac5f3824319a10dee29d8fd11f8a3f3c6fe83cd0a45082e3a983030416175c2d382e50c8a144c41c8675020e157c188820501ce084c06382c08417175c33a86451c6e0b94105836986822a7c12e420b8bae19142af82e5060616c42d3904306be0ea4105435f907237b456643038cde23d40d28302868f0f7c2a7433f822a185c45b8670867b177c12e433b8b4e177c32281070cea333c2a385048673003c43343278256116c0024303860616c4337850310810c0e007869b148219bc34a884b12a6297418186710f8e1c843ef431f860e2cb218ec4591c590c6634d850309de2aca18bccbf1f3a3d741f08faa861f304c6714169867608b40b442f98d2a13ec17c43098d2a140c27d8aa885f31a6c58f401f89ee007a16dc69512e613ec34d8b1f133a341a169c67512d90b3e2778b4885970dd416142c9804a009c2b740ab900a02aa0d8c67312de06c2162c5650b490b0e0db895a85771a6c54642a1890a3f3a14fcae509ea2b82141c47f0d6909be66b8ada846741547f74231818201e20cbc3b7032d08be57c8b13076e2a9a105c06101a2039a102c1f503ee01820cfc19f15d107fe31d856b075612fa0fec8df0fde2194408888510be22ba0f9c02f0b7a03e426b41e19d2e3a0c6cf8e951d2639f473941df806e11320eccc6f1d59017602e833082a30c7c0a8802e83a30f8c25c40958bb202520d5c78702ed065e2a98599175e15d20aac56b02a317240d5414f818a031c30440cd9fd603320a5c47f0bb2406209cc1391629047e33a8282812b19d43d2406184620032007c33f062e018400782cb058a21a4105820f05c5018608f81a5003601842d982cd02aa0aec0f081d903a20714086833f062e047c0d386490556420c0a58095046605443bd8a7f00460d9c1ad80d3191a077c28a854f0c0e0ef429b80990b5a10d48268c3905da065c83b88d3121a0c2439690a103e62d5434b814f185e3c120f9cf930ce63e9a0cbc2e10d361a544b981f3118a065a0efc33f062e01840a8877b0046006c08f815506ce0d6c64681e103fd054608f815503a202540f081d90036) (q (ReplayFast.packedGroup 6 0x2b6c4da8b4b172a25541d48aec865f191441c85d7065d11d613a86df0b5e169c34b8ad713622d1c4a88b9115d20ea61db84ed011a3a4a13ac5af0b4e17741cf83a9138a11d44698547046e09d434b8adb16962e5461783b71f4909d656b89b1168e2e445498b97076e09d223ac5dd073e27141d4855f00c210dc55e4291802e418c4fd8b850d2e0a421d4c5130c8e20e42ec832e80c3081471880608747157c0064377852227f2192c155005e38cc1d182e4863f12645928e3b11290a461838b8884eb086c7d242218d2e24da10fc51d044107661d48060833f18fc15282a71bbe12ec1bb8126802f0cfc2b8800f002e0214009802309be20a45668865033e06943f78127021e07641a08c3b1ba2071418f88de83b3020c0098087004a232c40881e903b1067e19f801709be22fa0bdc3411ba105760878904802f119c0d2906308ce0bfc19f801702f501060b0818a802f003c4258cc1021e33046a983570612003c425834b06820a4410b804112e6005c3de8bf10e4e0df41c283830dba21040c1808b08ea223c0cf40178682354c1a5800f10960d5c1848cc1052201044b9812b042e15541ad8571038a072c00b85e104aa09d40dd83fd1a9d005e10b800f10960a5411d8017078632342d688d30a8e0c947718ec9042a087c309886b04a6038c6d74041842e15546a983570612003c4258571008207140e781db0f7a1ea439286cf10462fba020c4ad034e354c02085ad02ba005a020c513042e003c425835706120a541a5834111a601041928e45042a094c3468a9f09810a462ed82910f7a071412e8255011608540c18a770f910a4638f87270d4e1b743e48183042a022c3c5427584ba095404582150f921cd439c87770dba060c470893882f7418c17f800f067e09d4258884b052205ea258c8090cd60cba184c309152d05ee42590770392085c2aa817b10360c2634b8a9284eb418c007833f109609d4148c36f0d2e043c4aa4275801e0bfc233906310960cfc83b829112e609d42d681c910820e0c1844275801e0cfc17f84b106ae09d2148c00f109641dc0e4867509ea19a40fd85651baa0a4415b87250d9e19d433481fb0aca375431f8513186e15ea27ac00f07fe12c64259077039212c434b8a931722154c27a44b1952e12c45ca45278d2e17ba292c0190c3d14863ea84d88a0b03b444544f5940e228c40d44ef89de0dda253c2a5094d13be090839d1b5912b600784ea82f726d45cd8955141605ec54b43fb8bb2031c1fd847b095913ae0d283ae832f07240cb44e18c7618fc55c44df8cca21e2265c3811406205a252c2a701f212920bdc1c902f512c62a9881a88cf418c47a40cd819a2de42338ad6895306fc12a44a7839e2d4a137c26f17290b1e57183b715cd0a6e14d8945058d10c634a8430894b07ec410447780aa07a2220c9310d2e116a085c4a702150fde04e83f687330e641f34431860e20b20cdc1fb0cd21eac631813e82bb17840fd8d4f041e19a41c88acb0b1a0b3432384310846041c6a98813013242042e28d6f0a4e11942058cc91bb603842c98c9502ba066c29944318a3217840fd8d4f18461264334839103f6076c3d4897b0f82101e21b8820858b17f416244038026009c1d6843a87fb17840d3851508fe354c2a7835b0a6e0ef44f69020877f034c6a28537100e230431f86ac876b0d5c42c439180520a940fa8cba86ef328c692436584aa06ec109433f801e09e218fc5551035027e007839720d605cc04f847485f33b2c7608ebd1da23b3c76a82f90c22110217cc0e101ba37ea16dc20d1aa50a763168890844719bc47a81a5012b003c252800f012906ae23f8397140a0ec455e8377210610d204ac66f11ea06ac11185190c8e02542db8695053a17840838a6105f21a6c16d42f99026244c4e089ef02c20fbc1088c68853b219c04a86950d3629744c889b2844738e411180950d2a360434a82f90539088e34a89e10d2a1f9427d822313dd0be614986530aaa186419f87250e3e1b3c25486a4812b19bc10b831f05f206ac1a08094813719d42f085150e1e40bc315862701350c7e337897309f60f8217cc75305f2219c4db81ab0a32191c34a85d9107206ac83685d90eae072418f869b0f8e2a54338843106fa1bac6d284eb21060d4218fc1c90c290be6433906d0eae1a6c3e38a4105f219c214eca3309f60cfa111c9e10ce21f1c312893120b9026e1168a6d0446026c62441ab801e06aa00fc383003d05c614e8b2301ea00ac0b841ab8356341a0bdc17b18b906ae34a831f0d2a219c0d5875286630a5472941ab83560cc219dc7b917710cc60a781c50cde100a18cc3850961053e0a7875283c3038c4e783e6829f053c68e81e104f30c1c43341f3860e2c6a0f0c1e104f2053c1888d1d034619bc1988d53002e0d5c0f988670d2a1a6c5a484ef06310cc60a783111a3a1b7c43386950d36341c8368e4912a507ce289866b0dd62bc45ae838f024e00a401180f903e61c8c29b87188633290c54a874712a509e60a783111a3a04ac34a893105f23b4a00bc3111aa6069c1ab80171cb6084a00bc0e300f226641298017199107860d18c46829f068c0a781e10cce003c18c869b0e0e28d413c8b370dfa13bc40e431983c206ae34d800f0356108c18c869505b50c660078e548357395434a81ab15d6254c4d98727021e) (ReplayFast.packedGroup 6 0x5c1808a2283272adc34b8ab282ef24cc62983d70796374a0aec013046105560328081089243d2098c263049504960418089087104662f48a5e80df1914037410586221292070c41d083d03365628697159101c63d484bc80df17747fd406180de157202dc0770b620c4400b8061019a016c0d2807080b70c44066807700c2016c32282df01c204640d183271cd60e7c02388d481c3161c1d840cd98f601da038c12b05c10186188807700e2005c2d78061169a0694095892f1da5018618880770c8a016c16f807100c2144c0d3815480e316bc188801702ee0492030c31100ee016c06685af0a260a4403885a7034a0c9c0e981e30afe16142c380110262018411b827880b7082403b85b100b601dc2d7864501c22d3409583f9020a080c10f81a2820b0c440d285af002e0492070c077020a0c7c070410580ee03340d2807700b60c44066851305220cbc2f685af03f6080c0988105074a160c2be806104f104161728278819b16bc188801702ee0c7c06682a080b701dc2d880770b5e0c4400b805b169a3b4c082898b05d504162d78b4d0622005c49781a5061d016e0fa8077020a144c02d8193023309b40d1405b80ee04140d2831100ee0414289829103ea046417382ed0a261914101826d0dbe016c2be83a51c35016e02d801082330c4403b81050a260a4419785ed03f607dc2d7801706a60d9c0ae81188327078c421415d84060e8c343854711a6064c7008fad1ebe24347cf815d039904660fd85af0622041400b8ecd04de144c1488474820b16bc188801702ee0c7c09280e18406068a03bc119033e0b8c03b81050232067c0e8828706b6323418885b3002e06941708311002e0b344978eb51d823b4413180e102da08ec142871b0d56092c1078eb082db0c4400b8ec11d6a2e2c00280a384c6005c166820f1d621d941254077850e07440cf8119020a01d41888d5300ee069405182f30b66005c1a9813f005207a40b683e306a2053c4978ed11da63b34765842d00090a1e08c819f0622005c0d28441050e067c18881050b6604640e88317034a110400b835b191a3b447698ec10c262d5218bc3111aa60dea0e8c19f023204140e882e3834a04aa0e8c209062207441ab86c705c50b86175828785c23b4a0e8c28705c20742143c1a503ee16cc4978311002e3b4c2d981671d82323438c8ed1063a2d543088ed483a3069400b83e0833f0c4408c81050b66005c3238513034a067c1b4828705be101c1d8906b1bbe0df4093802901f20bcc1ad8719063a0744348810d0786084c0e2847708460c5c43382b90e4a1b3c2bd8c46862f234c0a68e00850f08241888119020a07dc0fa81a506d2144c32385b3002e0e441ab86c7191a0d842358d39050e080c0d585f9029e178c2db83170e2241da1c8c1a7062206941b48d5318c207d423b81fb03ee144c2d983ff06a6323421b81310bda10f461f800d029e09e21b4c5130e7e2af431884a3073a0e44271430f8a763f44223811311322c044fa8b08824b14ec0928fd085bf18c4270428784060b7a08cc119020907c61888d52833736146604105872607ec0cd835706d2418c1888017034a069c08280471cbe40ac03c82c1002a04fc0ba83d1050e2d34187410583360da40d28311072619a41c881fb0b1a418c1098105104217cc171410586ae0c4400b8d5d086e04fc082873f169a3d0476981f10dda0584202419b8622066c1c9d0630b690dee1798213027e0dde014801503d10da6831831102ee0da40bc834312be16d42c6866903f60e440f8c311002e3df41ab835b059a3eac13181f10d561c6c1bb80471cbe338a1bbcf7d1f56098c6fe821301ba0a1411d8c030e1a2ca21b4d01f20c60c440bb8017035203b41bd42f9914e0be2192c45b126217ac373415580f20b04705401782aa169c00b4155801e05540428acd002e021c4ab85af08ce06947318431010e021413c401782aa005c5e888c682ab003c0aa427991a6151c83b8cc10612085c71a8788819f033c62d41e785d624ba067c0cf079a0f4c7ec416f86d207742d885df1a9e255c33581f503ee05bc45d823882df191433a855f02de079c1c9415582aa16c40aa85b3002e08ca0aac46702aa0bfc13c83250a2e0a42192c15504f20c9423382ff06d3177c1a089571166354c0d38d13139e05bc1b4432588ce09e417f81550a2a0a462ef81dd0c8a255c6a78c4b205d09e600b9063046708cc1488b8482ab09e40aa41ab88fe145450281ab07f61502148c30713f108be2ff8a8a840b3814069410b854e042a0ecc55f03b20b920aac46705fe08bc14880ab834a306433585a7075e24bc095820511763304192800513ee02ac46985470f1205547554325a0ee0234163c88f15d108160d285a7075e04ac60c892f0c8a14542ee883900ce234c2a388011d561e24660815582c20c22033c5150c8a177441c81a50abe329c1fd820502aa0c9471982a50386084c03382fa85230bfc1178c19002e09d66858b8880c3049c21b802900c108be11785b1045e16cc00b8b850b66005c119c69706ed08be23382910b5e169c13a81a502562d3449783a91dba09bc117823313ee001483b88411982023416343a991a6151c77342338bba14542af83fb114a1cc41f484af0d2e1dcc5a38b6310fe08ca13ac467034a119c17f829104ea1b7c2d385af08ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3df40a98eb5001215e40d481851e6a06440bc8437069e19ac07c808f1ce200cc06b80431ef632c4659835b05d20d846a58f7920123dfc2e880671eea10a402b8adf061a162414d40b98a9602c46ec85791efa054c75a8437193a0d3a058c0431ef603dc7ba80b101723ad455e80c700123df40a48ef500f2005409f8c191efa12ac5fa8f76818f010c1f28f7a8173010c05c8f7a8163010c7bd80b11d6a02e61f28e6a816b04ac09380ff097102c67be80431ef603dc7ba8009021a12ac80f89e5016214740c48f35016a3de41f288a0816b3df40478e7108262b741f88507053e3dfc8128594816304347be81491dea407c004888b011e0654080898700ba2ad2047c08f031a3ad40218f7b1efa054c6ec83e5008d023e0218f7b0012023c6ec81a91efa15e40a98eb50d2211fc06a408f80863dec02380e308fe407a021c009011e010c05880b51bb21d1407140b58162010c0478009035214547be868d024502c60218f770886023c2318cb11966031c2a180db016a376408e80b101ce010c05a80b1017232cc658808f01b63ddc11d82511ee21e040a840b5818e150c0218f770886023c2318cb11966036c6ec811d01be02d4073d0830dbe307475a840d002a014c0a2846f1eea3bd43b7836b027e43c426183b8816b32cc658808f0086036c6ec80df1eee110c0328251205e3d2c12680b481b7038c4df8b8a818f010c00481a88087023c0c68eb50086031a05acf711ac23daa021c1a5011e011c1e1818d1d6a061c79a80f100fa05e47bb8009058216cc4f28f7d0802019400482c1041e3dd47a5836b008612ac427874d0d5e02d4351838b038e045a06ac04f031a006c81b40c781aa3762047c0c71eea002416080c71eea039c0078e7101b632c46598dd9042600cc75080590b0e1ae48638f7d0af2054c75a8437069e40dc25a866b02f2023c24740e780120b046ec83d71ef9031e73880c71ef90396007812c81ab054c7be400981da3dec00484431eed00267be80d5001203a46ec857902a60ba41a78eb481ab00247b980e51ce203a46ec8f7104ca3df406a8199033a3cd477a8153130e3ad4151897081ab3764019807b01ce035450d4009828e3df40768f7b00123dd4063c42d1eed002608d80c1001203a46ec8f7d01da3dec6588cb30af2054c75a843701f2134426783751512031c7bb411b801203b47bd840d082210547bc8d791ee9031e7b88f4b02a23054049400981da3dec7bf80090a8a3df2004cf7f01ca39c4074800902363de2004c0e91bb200cc0768f7b088a039c37480ed1ef6031c206841500123dd20a8cdd903be3d2a0a3c0e51ce1048e0a98eb48237376401980ed1ef6111427980e781da3dec7be83d701d23762068c195042a051a051c80b123e043c4e140318bbe18dc33a862d0c6a18e433e85a703ba151c0518099001600c412e40c38a36048c0ea40ab8c160262052cb910d2e2e52051c6450b1619e432040758fc6088c497406786da104c1f983130121016e22b80d2804f296c1118a48801b16bc47a8005801e19d4013805b000a0d6c188882b034a12b403a855f0bae16c42d3816f001a019c60181d880eb003c18881a50cea009c02d84ad02563064002835b002e028c25383410bb6069c03a81e7184a16d480683fd077e07843fd40758cd601d2051c00f0cea009c02d866b034e01d44158311000a0d6c013800f0cea016c0d284ad034e028c0698c190256079c2da80a50bda05b410940a58a6e211c34288c10019028e06985370cd6306403a85b5191a211c0eb8515100e0dcc3b6407583f60b12013c17b105600140d28e630026003c012835b0622005c0f480750d0a17640a780a3004e16cc6c740278112021c2ea80130046049c73180cb0182009c0ae83ab091207fc3ee82f88147032c18886090b5a0574052407581960224043885d038100160028311001e19d402d8023027e30fc3d584cc800b0c44335800504fe1362002c31106a60c441b38311043e08140d38689049607dc64c80052012201a002c13b062220ac0d281a71aa612b410f82050d12092c0fb82fb054a30642a780ab000a054403a8398800b003c09580171af202a40eb83e7029e24bc0028eb501463b02055c82b0622354c335822f062207dc06180d1001e005c6a9821f183216d403380ab0236039c72f83c51081092e1de8d4b0a9d087e00780250622354c731801303d2008c60c81a5002e12b43ee81270e1e3ac40a788ca840b19ac1888d531056081431f862b0c7a0d4c24942058622354c3358c19034e20ac17a81fb03ee17b43e88167040a16d202ec357066e0a8c02e83b483a3378418f41cd839a05fc00d88b0839b05fc00b83010bcd05fe56c817f1a61067e10d88cd0a5d05fe56c8d6b034a248400d89c720c6288c149817f033e1f7c38f872b18a22ac40c9417f8b5e2b64321906314460d3453183370cee07340e8817f05521e4c2f18c8e82ff074456885af158a2b648318a230036271c0e6897903920a4c32c892102fe087c552810f046315540e482b70d821c7c1be87e90d49087e08a877d056d074656c906314460d34531833703a205fc6a385151ad505fe49081cd12f22b648318a230036271c1a68a63066e0d2c2d78ac515320234180810f02fe30ac14041d195b21a640d28abe839b0d2c35d41698bbe157c0b482e4833f) (ReplayFast.packedGroup 6 0x28c831811100ae353409380fb06023c347a081a7026a064c0ab854b0b423f447e68507165504461808ed280b3069403082ab0b2a18c460c81110b0e01645bb85130e7e126c09385f71b3904462ca8631055616bc0d28c190b56418c5bb851302221cfc24d85f7210640ac109858f0e22263c276897c81c316bc60c9063147201841be80ad149a154c2b9879d0dc616cc51280e1148a139c49640e1815a418c526855300c20df42b987950d9616543258c19147216cc51283b70b3607ac4ea85e50caa29643ce86e3022a038423184ed07b104560568c1920c628e41db806d09da0f6a070c0ad20c629342a980a3022a206c0708337143104560e2821281c3069c0d29063144a02b452685530556028c2ca862f0c66206c0bb8a190d520d9c19d816906b22faa030c0ad0b2a18c460c906300c21a5c51c85af149a03842d98a2481c3038452283b110ea28ca070c4cb145221d442b8a3280c31a7c2d9830101c201842ca8631015a16bc051864b183203340c985530d2e0a4c56183b115521efc3bf40e181463064831902b1d963b4c76683c7032613240a18e9c818f40ac25e40ad815a16ac06380e0815b02b415585950c5a18c40d281150a2604cc1a08e45011e16cc24d41338b2a18c408a873f0762015c1be8513034a02b415580a30b5630648318127005235d42d985af093604fc09c8159166a291c49e8133019905660b7898912c6240c4bb8133860204d4099815882df07244188177039904e608a85950c6216cc28981a5015a0aac2d7849b027e1cfc84183b100ae049c0148d750222028c325862f0b56418c321847b200a10a44528839046e05bc09c8da3134d05be6d1899e82731a5c5298b8f13560a4c11841158b5604545888115015a16ac60c9063167a1b845284115815a16ac60c90630d2e2d0452986e11629044660c90631cb103865b8869716dd02b600780ac818f1a6406340ad8b560382051c0a30b2a18cc0868b590b5602b4070c0e1140102b605680a30b2a18cc0868b590b561b9c0d281130271038634b89fe815b04342ca8631014616ac39f80ad16e2031e34f8b92815b04342ca8631014616ac39f86970d322dba051cc19014603842ca810d0c6202b439f85270a0102b61858afa8147038408680a30b2a18cc5ac8631110e1cfc46c40a381c204342ca8631014602b43e08928815b04348318c190b2a18c406380e10b6616bc0518929097a359c0a080ad01cb0edc18084ed1f8902b629d81cd0a4630f2051c5af0b661654319810d16b218c40d2873f01ca116c05187e302de02b449840e5821a1654318873f034a16bc2d9863316b2192c2d585f7064a028c3f1819711f5038608980e10b2a18cc0868b59183227a42d985af139621d44fe40e18226038407281a50b2a18cc0868b590b6616bc088890f120e242c1c180ac81c303940d280e1022a306411040e18b2a18cc0868b5918320382072c1130b2a18cc0868b5911b1031e0c490630322031c072811519d103960c7818920c603920c8c18f034a24a408980c6831f1654318810d20c61cfc0c486991029031e83185950c6604345ac80c703131654319810d16b2418c4dd863114ba062448c811514661cfc17841898b2a18cc0868b5920c626ec3188729022628ca09fd02b01d20e8403c409f813e04fa094c52f0251061652883b7146d012607d8971030a01220a6cc5d13b5030e72e80c281ff053c46983e703c20df412982150452085c07f82b51a15001e0078d3b0c46008c01484db0786001c6ba82031aa609443e9814c82f743cc39d4175964a068a0b7c7e307020e0c491810f1399046e183811a82db0d241fb41698a2a0fea04dc4230135041e323810680d70f0c035415d806e36840984151893e206457881a5206e135a0a4c49f09dd051e14a81c9216e1c9438f86db0d4e207c3478460828b0d042fd413f90aa06aa096c4f9161504a654186971501048e14982d90efd04764ae81131305046e00b8301147d045e1a08c648203145453040b58736144c5c18055016903fe5b38a97124e198a07bc01b0a2641d45ad40e7801e212a072c697145d038e52d80170dad038634b89e681bf07740b440db866e08a41ac833281a3005c11140258a3a0d2405080d10e09004e0128087002602240f485db0ba5035606e8bc1006e1d62063c697137102e668b8e0081630d0419e408f868209f2042c45f0c15019e1968cc880bb003c0934049825604a402a8590808703e402480e4801310d40f78b8a8003010c7bd80b11bb23df42bc81531d6a10dc1a7866b0002002483187b3093e1d0445a4009801e32cc0218f7b016237642bc8f7d02a63ad421b834f0cd6000407c805d031e32c404281790012152c7bf8f35011e39c401980d711ae2b7c7ba80671ef2038435a40858a9629ea02ec01b17c100260c2805d02e900060588dd90af23df40a98eb5069e03e40218f7b0012000423e80b9018e02140c2835d02e9031e7b880b11bb215e40218f7b000211f400480b917aa3dac130854b1efe150c7be81531d6a10dc261834f011e39c406b805f196232cc79a848d1ef20de414140b980863dec05c80018012010c7bd808f1ce202c46ec85791efa054c75a8f71086e0d3c33580f9035205e40c28f35018e3dcc64c8aff00021d047b58e2f19ce21547c08a3d049e3d2a063c0b11bb2)) (q (ReplayFast.packedGroup 6 0x2c841cf8882806318ec25184a1006203d40b6802e80af088c4f1405580ae0c0402a405780ae015417f805880af0154183801701c5015617f806101cd014e09488d88033021c04480c90196197a003c5ad0b66001c21188f4800f015c5ae800f00aa0e7400c812701fa004c2d9800704460e6c1be88550682014c476821511a601743668c85042d017611180a50f2a23ca029c10d014a23cc46982170f2a1e7c36686fd03f2014c184884b07d6046c29740578b66144c47a40198b66262a003c019000e176c4ac800700aa0e3c42a8013093e015c11680f50c7a18bc19a898709b1015e02a839b001e001c21185b30026127c4f189fb149625045ab8a8500ae0c04678400780aa0e6c2d987e710aa01541cd85b3001e0e74009849f1032144c26a8537069e069409380ad00461c6406d8007188e0292003c0c50d22147c2a383df07c6113407f820d000e08cc05c4057821a043c394894080ab1bac0674053924a27443ef8a26806300b42ed856d0061013e04380fa806308ac07d4019802619dc33a88550cf61e1c3f8800b04ae18b424f86390c6a38541a280aa8027004c041803100a6006442a804f071e0154204800b0b5a06ca02ac0190026020c0188053009e19ac24f86470b5a0b2a027c7871742322433d80550f86015c24f804f0ed5006601883150b6a014c0ed80670682391424f80830c8e019c5e2866b00a606dc01883151bde0eac02e84bf020a2a240dc80c1090e006202ec51b010a041402e4085893e020c3238067178a00c41d58ba080cf005c029820f041a11ca02bc00f0ea1014e02980310106004c3358341093e191c02b80670f8602145ae81090d0a0482042c01300ce014c041805700621f0c1648d1d0ea205240de8c8907c60c9a033c05700a62154009866b093e19ec25c87f10016134c042809880af16b4029c05700620d0424f80530cf612fc00b867904ba011c212847306c6002a029c0b100ae00c4041866b0682127c3238bc500ce1a142f084bf0756014c0a281f106b603ca033c34104aa0d0412d80b101061f0c2cf849f0c8e15a402b801300ce31f41a080571032097404e80970351019e335813b0216019c17e4057816200c402b85e1093e020c33c8647178a37bc18a88f4816300c418a85b480af03841a0825b0062020c009866b002e127c323813b0162015c088812f06ea0eac01781bf0e0a04b6007812c825f04bc1b886d8825f11cc527800a816332241a08e07009f04ec02e403181060d042ef80310f8615840ee825b026604ec48e812f009e02c2097c03103ba177c1a0825b026604ec0978ba08267020c0188c1f0f8504b671e8126824315bc16184a8822b0ac440640838c720d04188863d0cd6127c323852106cd00660448083002e0c4420788810d362212009c6750bb6003c00c82a7002604544ac8126822b004c02a85db009e265a009c01303b6004c4cc8053174103ee2e78be50ba501c62ed867512b1004e2ed867512b2006415282a70bb6004c038863d0ed2174c40c80fa8223011c12e40fb93320c44219407180320a941a085db0026096c0384013803218f4007801301f504261c78ba08027398c00940fb80320a940388019054a0a9c40c863d01f6176c3b48c570b9903ee00c80fb05ba0ba46a940fb893e1372072c2b111b1006633a87c30ad60d0400c8e3d01c9006671e801881cb374447e40198032176c3358341093e191c12d82d31332025c0298743097d0066335800f01ca0d0424f86471ba20b4c090801881cb04ec070c66b181d00662ed8dd10cea00645448e07024d033e05188f4819b3094613868a818f13040268842815b04246ef89930975028e18d8061801e018402c906301461a5c4dd40a3a0c6306405180ad00b201842d988b1018e1a5c4f440c7826a0332030c00f018e016405680a31832418c4dc813500c203361db84ed1e42353476e40c780b2306400789e680c316cc0bf405980c201642ca8631183216cc0bf80cd0762215c063848505de14ec06740cd80b216cc2d780610556028c60c906301c221f40668b77034a04ac07283011d9503960bf812d070613b418540e180b216cc0bf85af00c20aac051906301c206940958ed301ca0c0452440e180b216cc2d58c1920c60382072ced31db20e0c1808a2e81c305fc177853b1fa20c040c28fe6819b28dc2728a2e80c303840308059015a30642d985af019a039459b40e180c2016483185af149101861be8059015a028c2ca864b0b563064831855300c2297407089670ec207244d4881b0f461e7c37e82b7052e26a43cf86f9039228dc2a985b302fe06140cb86570b3617d40f686fb0d560a2c38d82271902091406c828c81c3306402c806120c628dc52e80ad0aa615c41be80a30b2a192c31785ab0b6603840bf81c5030a15dc3ca879f0d961bf432b89d50f7a29542f286a914290186180806081c3165431680e1106a1784217899681c30d042d985950c6216ac83183a70f721eec81580e90e5212ec13481e480c30a4c056855306fa028c45440598d2e16cc07080ad014630648318059022201840728b3280c3418c60c80a301c2018402c81110b2a18b4236830109fe3f3c24280fb084e14143db411183260734561813509d23c346a6811081f710a4242405981c2028c02c80fb2056044207dc059034a306403080e10556) (q (ReplayFast.packedGroup 6 0x2eb45e98bb70d02191434186470cfe0e9c215840d080609745cf8061012611ec24086c50d56034c586827b176101ae3228643007216d42c680f70c8a191c070806b016d016667f8b0d197900f602c85ad0079035e1e1864900e6035c0a9846b184103661e1858d17a634246b183df006e03746a8807306d61adc4c290a1077611446c185a3198e02f60d680bc807b01642c680390c8a191c07b80e1007a2f4c05bcd091ac60f246a883a70856302c02a8d2709fa081c663403d81ee00e4322864700d62edc5df8bc704ca01941e38bc3074e106c215840d17962e7c224803d01b2090c05b81a10be22f5a035c0f70c8a1a0c32186470cfe0f541e78d4919fe0e9c215825d1802090c03540e1975a324c1e78c9e80c303dc32380f309e101660308b6b0c4600e434086450c8618a42da83c308fe0d1c26980450216038402c8ca11a1a35941328109033a066462c8d5d18f1042668680dd00e60c8c05c815508a235c46c3874b0a8e046c67540598342042467d8d491aa20374132844f098a0162070ccf701c203741124109834204246848d6301ba099422780b88213068402f811500e61adc4c28b7d19fe324c1328109181235a46ad874b0a8e337408dc5b701a9045606e80d70d221fac610410b976e2f0c5df8bd3178e2f5c1328065089e2df40d087eb21e2029c5d180d90d222e7a084c1a108a602e2082cbc3178e2eb44378bb081af037406b8bf281c70f0c2a380390c46190c31483df008a134c03986b7130a038c46982cf1ac609c466340e39ad2360c6ab8d8706d61dd2070cd331a6e35045be8d428033190c33f801911ea021e341862b19aa30ec32286430c8e19fc32480e080c300e432286270c561a0c32186470cfe192422b8061010e022461d8cd50ba614f4070c0e101c6053c0fe40618c8619142da83c30072042402289a50a96122c2068105176e34240a98c2102422fcc06b8b8d182a0182082c03902120114082810b1925041601c8109008a191432185b50786041406e80730d72431c4d2854b09161034049811b022a300208dc9a50a96122c20680390212011432286430b6a0f0c08280dd00e61ae486380930235041601c8109008a042c5e34045820a2f0c0228bac821726942a5848b081a190c32285b50786042401c810b175a324464f80dd00e61ae486386af070e305c0308be90243048484140618a9602440bc8060821726942a5848b081a097c084810b0237046c08ac1150243152c0508060822b152c3a986430c8a2bbc32186490229046e20686430c8a16d41e180390d0619fc324825d17fe2e7c1b580dd00e61ae435783890ea60456451875f0d2e0724505410b81261b2438e80f48073083402a80388213191432183df0b6900e601c8d1917760f7c07b8d1b079e349a01cc03900aa2eec101800119e6037469786450c4e188c3218b6d1a360f0c138403980aa080c311862b19e62eec0008d1b01ba00e41e480f71a5a16b435b8d27130a2df469587f705ea3454084874b19a61e6c16b8c45069e0142084cbbb19e6037468f82bd0469041e68c842b17ed041601c8037192103fe6af83cf1aed03f61eb8d6281f7010c02840f78146210207ac0d90ec503ce27b892881c7145c47340e18a2a100c23f812481b7165c00040839886020c69a8e7e819f0df4207407f8e421a6c337807f10cd032e34a8a70819319bc47a869b002e032452182cf0ce1032634a869b019213ec0d28b1f10322bc409640c9802e1a5434d8671001e219c06484eb163d0326089861680b3016423840c180b2080205dc059017502e602c8a1a816301644b440ad80b23032055c0590d41029e02c90f481370164846405180a2349a04bc697010b2d94051869b16cd020e621870904823d52028c7eb18490076028801d08a6113c7f4405d8e060afc3da4051889e11147f1401d889e112c11d8fe11f6600747498243047e3d943ed8fa2803b08ec02e801d00a2172c7b2823d1f450206007801300ed01fe198811480fb25444a685e912a901ee086802480cf2744488808d12b9018644f89a480b3016434a869b11e1017621080a680b3028c04187ed013623744748097101e0164446806700fa01ec03f81810dde09cc36d8837048d016604187ed012e203c04d88dd00ba0214464864500c201f4040807b00fe144c07b8839104e218c701873704e61b4c36d8059049222e42e04097810a2324030805d00fa02041a088ad012e1bdc05585110a1e223424b851f0a2603dc44d829d02a1025e474809b11ba020403f87af012d0216030809b11ba017450887b10f5e1c04042880f015a02ac431888d0cee041a042c08500cd026e03380830fda026c407807d00f601fc155841701620cdc43185bf0e6e1ce413986d30dba183c0c088c9111a016447c82e48163026c40780b10cea020c3f6805d00fa020403d868b0a2622b43c1888c816301ec03f86490c8e1914413888d119202ac389860e8137020c02e8423111a02ac39c80ad10c6026c44187ed00fa020403d88ad141e1e343798181104e05c426385510abe07144648385083102b61a0807d00fe16fc194832b104e0d2c14c8469109102ae03e80810dee283c4564097951e23da042c07b00fe2182041c1a500b9019e007882680bb028c02e4061801e105a02ec8f70d3222f202cc37d010201ec03f860f1192) (ReplayFast.packedGroup 6 0x151a005c0590cf20d0c12a8c4b04ba02746c4823b08ca016c205806304c619d41b1802100160fbc8798601055e444402b4059841e016402dc473002e006433a8677034a0d0c1b380b304ae027405080210a7a05ea02cc36305b5015e21f809a807f178428a803e80a3072415c4049843a0f9c07b4045a16e14bc0e2807a8007000c08f4043800636d201fc003205d00f60018838806f16cc01b88f48073000c08b4037813e0e5c47a8a3b02e606340a54035952e282c5c489b50e9e2e6a00dc01b1cbe00ca013c1dd0065006e33788f5000600cc00d81d303ba078c1af84b7001e19bc28985850b0e15fc10685a710721bac239866d05a2009a019c35f003605d425b800f01ee19bc18183e0803703dc28180570446006c0f980330d2a293432986710f8e1c843ef81a5128500ce00d82231635009e6be8010803b000c0804019812e028c5b186950109000e00186470066010c001801d00aa009c00c86230c86191c31482110b5a08246978d1b09b2036c32d4033800601541088050803b0074001805520560142013c0030422016200cc019003b0844001401980aa006400186230c86191c32486291a4e0bdc26c805101f2356200cc01d01ee00646918d1b0796349a00ec0191a4633cc00186810d06190c323867f0c920f8c68d8d270a9e3464074860d19a600742168bf708d6083c0668c8b04aa08f408e401d8006349c31186470c521a5446180fb09b1006600183e508b2000c0758cf30c8a190c07b8489041e16d46458d1b0412163400084fd020e0f1c6934003804e016c01f803d006e006432386490006330c00e8c31025600cc0bc818d19361d9c603401d807a006401b80031986098c013805b1ca200fc32286430c8e192401a80730d6e1af410680bf0e3a326c01c815d059a197403a836302f20a1407a8d3d180e0b540c38c7301e2066405880b902d61fac2ad83ed003a127439740339ca219143238649025601740bc818d047600cc6034003807a184c00140278006006402d8e51007e03dc01e80370b5a015469180010c22098c69780550d021a0c33f83670fee34ac22280270d6e1c5c5c68073050a2fdc01a823b21060332013c05500be191c3b88c6700920142001c01900b6394401f803d006e1914321806b06220d8c01380890476000c65a8265051a1c6c1918b8d00e600d402240038c8a1924131828d0e360c8c3558965171a01cc0018035010e305c614837705ae04f460840899ca20a3c38d83230d5625945c68073000600d40228087041a305a043c6470c9204ac1a7818d17c6040c5fd40458c8e19245f68045183500ce0198bd9171901ae00c805b007e00f401b8e5101ee1a04341867f0c9201540008263051a1c6c1918b8d00e62fdc01a846b019901860898b1e80b7016c106806a80b700fc02d8bd301ee19243f5846b1745016e5e98037175a2ec401e86230d06190c323867f0c5209745cf82430eca263409882cd107e24aa01fc03f00322f3c5e383cb17a500fe00c80ff079a03f201ec0191a0a2edc728803d0d72431c01f8c2102a6342201fc6450c8e192446b812b02f2016c5f98033007e024467d840d0609016e3238649008b0634095403d8c8a191c324816519f600f44b28b8d00e6321c5f9803500aa3084679805d11ae04ac0508304807b0f5c6844039806e00645e78cc31a0a326c72883c1161900de01c8019012600dc6828e510c8a190c2da820704060f0c6918c9b12ca005c35e858f0e3a1bfc6724037840e080c00c80931ca200e432286430b6a0f0c01e858f00aa33cc6458cd3006e035469785b70a8d00f632286430b6a0f0c00b8cf3191600f411d823d19a620ac2f6403d92ca1af438e8cf3051e184c6794039812600642d6820701ee00e41e680551a3500de01b86430c92184440682670c8a21ac69681c90d7e2e14361869d08b900e602a8d2280330064030847d16d5006605b8061078600f401c8019193e0f7c6a880d9008a331c103805980aa349a022c0371a1234b435b89851ac60dac19180dd00be188c314826302ba21bc05682cd1b0603bc3fb8d7f09a6113c0a080a7107a04dc62a4019816e01841e1803d007200641ef804500b6022404386830cfe09544c290a1015e02ac32180dd1a5a2c3402c86bd197232a438e87d716fa08f414484c319961a7c2a582cf133502be63f80af190502ae67f8cad19f60dac05e405b8072018401e80b700320f7c022805b011303b45ea405b80b6021e35b83c31a5a035a02dc27b07be0f0c4c2808700b6336466e87d716fa0dac6b684c319d60eec67084510112323429c8cee810f0f0c6498c911ada2df464b8ca10112269202dc98500be0f0c0d7805b19fe33ec1b587d70156130c26480ef0642310202dc3c301ba098411e878100e500665b58039007a018405b83df0b1a01143e783c30c4e19fc23f848300322f542e7808700b6097c06981a5029d034e33f86270b9e1a0c12a858d0c86234c6888ca519de08f483c886a8033018424180b7007a00e431386230c8619fc31484d300322f5464685cf04f6038c16780dd11a6344205bc061016e2f1c5e986270c46190c33f862908aa116422b8479179617345eb84d3059e13144e440b780c20f7c01c803d078616b43d68bdb020a024e103806b80aa2eea030c03d0072191432180f70b6a16340358bd318be)))) (q (q (ReplayFast.packedGroup 6 0x1540068039002a008c4254039801e028c42580a30bb2085c2ee800100aa0a4c02787f2805712544b9401b80aa1a5c4258123005500260518055034a006c0048353002a039c00c800d004500d600b82b28013003c051801b006a002442540358a2a00fc01c8ddb0131002600d85150146069402a800d006a010433b833706b2069c001806f0a960ef410b800100120df402788528013002402440418696005c159871f0d4e00c40cd8041003100d61a5800d1056001410b907b033e00c200dc1a70146003c42580a300aa006c0d2800d006a15242a580391bb60264047803d0e4a1c9c36786dd006601140c1819a808b022c000821700aa20bc30080ce807b00343bf802706ae004201ac0a300aa006c0d280a920f6066c019808d1cfe147c006803508be0064286815f1d1e3a1c032845701823a2a01ac1a5015200345ea8083038a0ae439386dd005f00d40c1401b834a003c0068d5302ce0d4c054854b007a00bc00d819b006b41ec0468032804f00342978030803739fc7458613004e006c6768182805f20340228e7f0c263a2a010c04d004212ca011c19b19e200c2009c5a7000200d4425821720f6051c018401180221a5c011400d834a003c051802f0d2e004c087800c809f072483d404d89f203da00bc2950526005a025c1c90efa0142023c5550b5100060008274806b000401a40458002019a021c00100f900ee00080a480670004163403180020c22017c00106dd00b600088d2805700045a340298002289a013c00112a100960008b4a8047000452f401f8002299a00dc0011525005e0008a168027000450540118002296a006c00112a9002e0008a570232296a003cc7700030004012800d1056006a000c753004a002c00081d1188d000600980f700220c440d28005059a001c19f814f0dbe06d42818e8d1f3a083c1018dfd00022ca47d580dd007606c2009c1a5004a00dc0a7800f001602d46234011804a006c006c5b10045001e005866f001a005c00381a50fcd001e00680250036001c3268011001e0cfc0a781c5059e19c403f87c6801b0034012801300160b3c4678311004a004c007833f1a5201da006c3110b62177c0ee8957001a007a012c695004e38e40118339067e1a6c415802514ba29040e28028804f1a6c0118027004a071471c8339067e290452e802996d21bf43e684fb0ce1009e19c833f01921f1c390869b152a018429740258b6200ca011c00b188d007e0dd8d4e802f16c401340158a2a00f2008c0370035002e068800f044603243e387970022002c0a781c50aea18743908015002e007c21180e4803f088c06487c70f2e0044005814f038a007a005c22301921f1c3cb80150046004400b83490a360094005857b06fa030c0a689d9021a31ac014400b802e00541118571038a002a014c223004618dc00a80170ae20202012c4a10c76176c02780308047005400880170ae2008c0a7800b0445008e0e28023002e005403881c5002a025406487c70f2e15ec1be83b1012a03243e387970aea1874390800f01c9008e007822301921f1c3cb801f8e42015a005c00b1876020200ac2231c7203243e38797002219bc00a8395038a262c0a740159a0e0046008867700b9004602f8339044603243e387850e661c843e282cd081a005c00c8011008a005402c84970aaa155c34a894f02c2413c534818b0a2214a40d0826b06aa0fd487c873c802b0ce411180c90f8e1c840088733002e011400a8013003e1a5449d401f8672088c06487c70e42043c2974015844603243e38721067200442978733002e0114312804301ee006400f810f10b5004619c822301921f1c00a810d13b2071402f801700221784188805a802b088c06487c700be1e5c0128023002a017c1c682bb0aaa088c00b801300521a6c53a40298c6e124419c82ab044603243e387210f8a005c32886a5055a1a7401f80528047088c06487c700be1e5c62e82ba8023010c19c822301921f1c00b85e1002204344ec81c500460d24088402380be088c00b80c90f8e1c8419c8011021a14bc00a89d9038a010c1558797004600961be882f0575008e2928024802b088c06487c70c4a010c07b8019003e032a008c05f0086005c2f08571002200a400a802b00460eb40238079132a031411c8258804b178408880470d122652011c011004600a428c80c6802301b400c804301ee088c06487cb0da21f1c3cb80170ae200441be804d105e3404017802d075a004c16783db0672072c02f804301ee088c00b82bb03ea0a940e280c90f8e1ccc39087c5004a14bc02581c30aa201640878934809707d4166821514d21f240788161126a0ecc05d8211000100be11180c90f8e1e5c4178625008603dc00c801f00be005c58280c90f961b442f080130a32187c167802f07ba118c0924011844603243e38625008603dc00c801f00be0ce43908797002e178403181c50096073c62e90b7002229ba031c0630086011a031c0170bc2265a008c5190876004202fc67500bb005c01f875280b70d040a283648087005c02d800b0085016e19c822301921f1c39080170ea6016c297869b0d2a007454a405b806e0ce415582ea802f41b4111801701921f1c3ab833880b3194410540578eaa0532010c37f01ed002e02c867906860954625825d013a19d4005821106ce09dc10c809902c6) (ReplayFast.packedGroup 4 0x641f5802113e20d2c1ab800b155a0a4c00d401d8e4e1b748338018802f028c0198029001e028c4258055001a14bc3bf82b3003a005c00f80390622069c01f80371a0611ca014c00f0146212c0d28055001a04ac01580330a5e1dfc1598039003b00740a280288073003c425800d002e007c1888c27007d00ce39386dd001a00cc00e801920ce00c2015c0a300aa003401c81f1008200ac01ec00f007a212a020c00f10961c7c01e40398146003c4258055001a010438f80388083028c007884b00aa003401c802b8056006201cc77f002100ae36687270dba419c0188041000200ac01c404192ae037c2d38215042e00b47fe40398e4e1bc418c897280430d040c1817d0116056c45989ad0666000402382168013028c007884b014600e40198019014601540048311002200343bf80a30082015400483110022008410b83eb034a0d0428f800d0e4a1c7c36d90550a1e142c0ad861b189e16ec10a804319e200c41b1833280430154006842300321dfc39386f112e6125401083190b620002020c0a3001e212c05181a500120c4401c8011004b003402a80410efd006e02a801b18a20092020c727006641ec034819a8073069405180090622004400c80a300120c440078055001a00e400e884b006a1c9c0cd89df006100e600780a30032)) (q (ReplayFast.packedGroup 3 0x85c02a800d0036004483d800b000e004c2ee804b0001004e0078055002a004a003c00d0efe1c7c10b803b0ab22e9c39386dd0e4a1b6c01685bb0032364424a8509000e366c4b9401b8146000c10b81a500160024002c055105641ec01380310e3e086c3538a6902c20062001c00f0146212c00281a501460154006851500060cdc0118018800b00140518011014600240d28025002f028c073400b8146066a004c009014606940cd4009801e028c4258055001a00240058035007a07c2005c77f028a0042004c017014600a421182170a26003c425834100120034392871f0e4e1b6c39586dd003a00c433b827d0002) (q (ReplayFast.packedGroup 1 0x28c00481a50016000c00b8001000a085a000c017014600040d2800b0012001c39386dd001a00ba003c7df00210006051800f1096002405181a50006) (ReplayFast.packedGroup 0 0xa311ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33002 : (runProg 6 (evenMask 217) (s33002,get4 s33002 0) p33002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h79 h80 h84 h88 h96 h99 h108 h109 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33002 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4222 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z999 84),(R Z5411 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1918 u109 109),(R Z6074 u99 99),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6847,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4544 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1177 u88 88),(R Z5569 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2071,Z6352,Z2071,Z2071⟩,⟨(R u126 Z3205 126),(R Z6983 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4929 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u12 Z1397 12),(R (R Z5767 u109 109) u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2261 12),(R (R Z6508 u88 88) u99 99),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3505,Z7232,Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5268,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1724,Z5855,Z1724,Z1724⟩,⟨Z2596,(R Z6692 u108 108),Z2596,Z2596⟩,⟨Z3722,Z7596,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4284 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,Z5447,Z1044,Z1044⟩,⟨Z1954,(R Z6126 u88 88),Z1954,Z1954⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6875,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z293,(R Z4623 u109 109),Z293,Z293⟩,⟨(R u121 Z1271 121),Z5665,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z6390,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z7046 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z484,(R Z4999 u120 120),Z484,Z484⟩,⟨Z1461,(R Z5788 u127 127),Z1461,Z1461⟩,⟨Z2402,Z6548,Z2402,Z2402⟩,⟨Z3564,(R (R Z7274 u99 99) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),(R Z5300 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,Z5956,Z1756,Z1756⟩,⟨(R u116 Z2644 116),Z6731,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3784,Z7654,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4356,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,Z5490,Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z6190 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),(R Z6897 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4670 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1331,Z5691,Z1331,Z1331⟩,⟨(R Z2188 u108 108),Z6428,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3372,(R Z7118 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z543 u76 76),Z5045,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5810 u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z6586 u108 108),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3610,(R Z7358 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z856 65),(R Z5339 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z5996,Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),Z6759,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3840,(R Z7744 u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4412 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5524 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u99 99),Z6244,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z3046 121),Z6922,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4718 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,Z5715,Z1373,Z1373⟩,⟨Z2244,Z6470,Z2244,Z2244⟩,⟨Z3439,(R Z7163 u108 108),Z3439,Z3439⟩⟩,⟨⟨Z609,Z5212,Z609,Z609⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R Z5834 u109 109) u127 127),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u121 Z2541 121),(R Z6636 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,(R Z7542 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u84 Z905 84),(R Z5381 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1857,Z6032,Z1857,Z1857⟩,⟨(R u126 Z2818 126),(R Z6818 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4068,(R (R Z7819 u99 99) u108 108),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4236,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5416 u120 120) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1922 u109 109),Z6084,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6857,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4563,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u20 20),(R Z5578 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2079 u120 120),(R Z6360 u88 88),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3209 126),Z6995,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4944 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z5773 u127 127),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2313,(R (R Z6518 u88 88) u108 108),Z2313,Z2313⟩,⟨Z3521,(R (R Z7244 u88 88) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u80 Z682 80),Z5280,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1735,(R Z5862 u127 127),Z1735,Z1735⟩,⟨Z2605,Z6708,Z2605,Z2605⟩,⟨Z3738,(R Z7608 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,(R Z5463 u127 127),Z1051,Z1051⟩,⟨Z1962,Z6134,Z1962,Z1962⟩,⟨(R u121 Z2952 121),Z6884,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z297,(R Z4636 u109 109),Z297,Z297⟩,⟨(R u121 Z1280 121),(R Z5671 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2138,Z6402,Z2138,Z2138⟩,⟨Z3321,(R Z7057 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z488 u76 76),Z5015,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5794 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2412,(R Z6556 u108 108),Z2412,Z2412⟩,⟨Z3570,Z7286,Z3570,Z3570⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z5305,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1760,Z5964,Z1760,Z1760⟩,⟨(R u116 Z2700 116),Z6743,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3803,(R Z7692 u88 88),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4363,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5496 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6200,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6903,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4687,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1339,(R Z5697 u127 127),Z1339,Z1339⟩,⟨Z2198,(R Z6436 u108 108),Z2198,Z2198⟩,⟨Z3378,(R Z7127 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z550 12),(R Z5050 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1546 126),(R (R Z5815 u120 120) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u80 Z2484 80),(R Z6602 u99 99),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3633,Z7489,Z3633,Z3633⟩⟩,⟨⟨Z882,Z5361,Z882,Z882⟩,⟨Z1822,(R Z6004 u99 99),Z1822,Z1822⟩,⟨Z2758,Z6769,Z2758,Z2758⟩,⟨Z3861,(R Z7753 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4478,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5541 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,Z6256,Z2042,Z2042⟩,⟨(R u121 Z3059 121),Z6950,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4723 u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1379,(R Z5750 u120 120),Z1379,Z1379⟩,⟨(R u12 Z2249 12),(R Z6480 u108 108),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3447,Z7176,Z3447,Z3447⟩⟩,⟨⟨Z620,(R Z5221 u127 127),Z620,Z620⟩,⟨Z1659,(R Z5840 u120 120),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z6650 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3679,(R Z7567 u88 88),Z3679,Z3679⟩⟩,⟨⟨Z915,(R Z5389 u127 127),Z915,Z915⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨Z2827,(R Z6825 u108 108),Z2827,Z2827⟩,⟨Z4108,(R (R Z7829 u99 99) u108 108),Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4248,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5426,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1928,Z6102,Z1928,Z1928⟩,⟨Z2888,Z6862,Z2888,Z2888⟩⟩,⟨⟨Z269,Z4596,Z269,Z269⟩,⟨Z1235,(R Z5583 u127 127),Z1235,Z1235⟩,⟨Z2083,Z6370,Z2083,Z2083⟩,⟨(R u64 Z3221 64),(R Z7012 u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4950,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5780 u120 120),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6530 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3531,Z7256,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z691 80),(R Z5285 u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1743,(R Z5866 u120 120),Z1743,Z1743⟩,⟨Z2626,Z6719,Z2626,Z2626⟩,⟨Z3756,(R Z7627 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,Z4334,Z35,Z35⟩,⟨Z1070,Z5471,Z1070,Z1070⟩,⟨Z1969,Z6150,Z1969,Z1969⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4648 u109 109) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5676,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6410,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3327,Z7085,Z3327,Z3327⟩⟩,⟨⟨(R Z492 u76 76),(R Z5020 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1496,Z5800,Z1496,Z1496⟩,⟨Z2423,Z6568,Z2423,Z2423⟩,⟨Z3589,(R Z7309 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z5310 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,Z5978,Z1764,Z1764⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6748,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3809,(R (R Z7708 u88 88) u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4384,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R Z5500 u120 120),Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z6212,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z6909,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4698 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1347,(R Z5702 u120 120),Z1347,Z1347⟩,⟨Z2234,(R Z6452 u88 88),Z2234,Z2234⟩,⟨Z3386,Z7132,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z560 12),(R Z5054 u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R Z1574 u32 32),(R (R Z5820 u109 109) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2507,(R Z6614 u108 108),Z2507,Z2507⟩,⟨Z3647,Z7506,Z3647,Z3647⟩⟩,⟨⟨(R u84 Z892 84),Z5371,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1829,Z6012,Z1829,Z1829⟩,⟨Z2769,(R Z6795 u88 88),Z2769,Z2769⟩,⟨Z3868,(R Z7763 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4504 u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1148 7),(R Z5550 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2053,Z6272,Z2053,Z2053⟩,⟨(R (R Z3095 u52 52) u58 58),Z6961,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4727 u120 120) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,Z5754,Z1387,Z1387⟩,⟨Z2253,Z6492,Z2253,Z2253⟩,⟨Z3456,Z7203,Z3456,Z3456⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5231,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5846 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6662,Z2560,Z2560⟩,⟨Z3696,(R Z7578 u88 88),Z3696,Z3696⟩⟩,⟨⟨(R Z942 u20 20),Z5399,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1888,Z6056,Z1888,Z1888⟩,⟨Z2837,(R Z6834 u88 88),Z2837,Z2837⟩,(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4256,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,(R Z5430 u127 127),Z1028,Z1028⟩,⟨(R (R Z1949 u46 46) u54 54),Z6116,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z6866 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z287,Z4614,Z287,Z287⟩,⟨(R u57 Z1248 57),(R Z5660 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),Z6380,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7037,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z472,(R Z4965 u127 127),Z472,Z472⟩,⟨(R u96 Z1433 96),Z5784,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2391 126),Z6538,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,Z7266,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),(R Z5295 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,(R (R Z5870 u120 120) u127 127),Z1751,Z1751⟩,⟨(R Z2634 u52 52),(R Z6724 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3778,(R (R Z7639 u88 88) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4344,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,(R Z5480 u127 127),Z1075,Z1075⟩,⟨Z1974,Z6172,Z1974,Z1974⟩,⟨(R u121 Z2960 121),Z6893,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4663 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5680 u109 109),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z6418,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3352,(R Z7103 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z519,Z5027,Z519,Z519⟩,⟨(R u126 Z1533 126),Z5805,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6576 u99 99),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3595,(R Z7332 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z847 65),(R Z5324 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R Z5988 u88 88),Z1787,Z1787⟩,⟨Z2735,Z6754,Z2735,Z2735⟩,⟨Z3833,Z7740,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4396,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u88 88),(R Z5505 u127 127),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u71 Z2013 71),Z6222,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z6918,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4711 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1364,(R (R Z5706 u120 120) u127 127),Z1364,Z1364⟩,⟨(R (R Z2239 u99 99) u108 108),Z6462,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3422,(R Z7148 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),Z5203,(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R u96 Z1581 96),(R Z5828 u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 Z2518 57),Z6628,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,(R Z7516 u88 88),Z3658,Z3658⟩⟩,⟨⟨(R u84 Z901 84),Z5376,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1839 u52 52),Z6020,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2806 126),Z6808,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4056,(R Z7800 u99 99),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4523 u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1171 71),(R Z5561 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,Z6282,Z2057,Z2057⟩,⟨(R u126 Z3197 126),Z6973,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4732 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z5759,Z1391,Z1391⟩,⟨(R u12 Z2257 12),(R Z6500 u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3498,(R Z7223 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z652,(R Z5255 u120 120),Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z5850 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6676 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3712,Z7591,Z3712,Z3712⟩⟩,⟨⟨(R u84 Z950 84),(R Z5405 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1897,Z6064,Z1897,Z1897⟩,⟨Z2849,Z6842,Z2849,Z2849⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4224 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5412 u120 120),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1919 u109 109),(R Z6076 u99 99),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6852 u108 108),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4547,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1198,(R Z5571 u127 127),Z1198,Z1198⟩,⟨Z2074,Z6354,Z2074,Z2074⟩,⟨(R u126 Z3206 126),(R (R Z6988 u88 88) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4932,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1398,Z5769,Z1398,Z1398⟩,⟨(R u12 Z2262 12),(R Z6512 u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3506,Z7235,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5275,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1726,(R Z5859 u127 127),Z1726,Z1726⟩,⟨(R u116 Z2598 116),(R Z6698 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3733,Z7602,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4303 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R Z5451 u120 120),Z1046,Z1046⟩,⟨Z1956,(R Z6128 u88 88),Z1956,Z1956⟩,⟨(R u121 Z2949 121),Z6877,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,(R Z4624 u109 109),Z294,Z294⟩,⟨(R u121 Z1274 121),Z5668,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6392,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z7047,Z3318,Z3318⟩⟩,⟨⟨Z485,Z5002,Z485,Z485⟩,⟨Z1464,(R Z5791 u109 109),Z1464,Z1464⟩,⟨Z2404,Z6550,Z2404,Z2404⟩,⟨Z3566,Z7278,Z3566,Z3566⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5302 u127 127),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1757,Z5958,Z1757,Z1757⟩,⟨(R u116 Z2646 116),Z6738,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3786,(R (R Z7669 u99 99) u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4358 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R Z5491 u120 120),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R Z6192 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6898,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4672 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1336,(R Z5692 u127 127),Z1336,Z1336⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,⟨Z3373,(R Z7119 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5046 u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5811 u120 120),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2454,Z6590,Z2454,Z2454⟩,⟨Z3611,Z7359,Z3611,Z3611⟩⟩,⟨⟨Z859,Z5353,Z859,Z859⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨Z2749,(R Z6760 u108 108),Z2749,Z2749⟩,⟨Z3854,(R Z7749 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5529 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6248,Z2030,Z2030⟩,⟨(R u121 Z3047 121),Z6923,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4719 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,Z5723,Z1375,Z1375⟩,⟨Z2245,Z6472,Z2245,Z2245⟩,⟨Z3441,Z7166,Z3441,Z3441⟩⟩,⟨⟨Z612,Z5217,Z612,Z612⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z5835 u109 109) u120 120),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u121 Z2542 121),(R (R Z6638 u99 99) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R Z7547 u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z906 84),(R Z5382 u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u116 Z1860 116),Z6034,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2821 u120 120),Z6819,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z4082,(R (R Z7823 u99 99) u108 108),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4240,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1010 84),(R Z5417 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1923 u109 109),(R Z6086 u108 108),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2877 u127 127),Z6858,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z247,(R Z4580 u120 120),Z247,Z247⟩,⟨(R Z1206 u32 32),(R Z5580 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2080 u120 120),Z6362,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6996,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z436,Z4946,Z436,Z436⟩,⟨(R u96 Z1421 96),(R Z5776 u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6520 u88 88) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,(R Z7250 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z683,Z5281,Z683,Z683⟩,⟨Z1736,(R Z5863 u120 120),Z1736,Z1736⟩,⟨Z2611,Z6713,Z2611,Z2611⟩,⟨Z3739,(R Z7613 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4311 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,Z5464,Z1056,Z1056⟩,⟨Z1963,Z6136,Z1963,Z1963⟩,⟨(R u121 Z2953 121),Z6885,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z298,(R (R Z4640 u109 109) u120 120),Z298,Z298⟩,⟨Z1288,(R Z5672 u109 109),Z1288,Z1288⟩,⟨Z2151,Z6404,Z2151,Z2151⟩,⟨Z3322,Z7067,Z3322,Z3322⟩⟩,⟨⟨(R Z489 u76 76),Z5016,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5795 u109 109) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2413,Z6558,Z2413,Z2413⟩,⟨Z3572,(R Z7287 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z811,(R Z5306 u127 127),Z811,Z811⟩,⟨Z1761,Z5968,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6744 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3805,(R (R Z7693 u88 88) u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4364,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z5497,Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6204,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z6905,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1340,Z5698,Z1340,Z1340⟩,⟨Z2207,Z6438,Z2207,Z2207⟩,⟨Z3382,Z7129,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z554 12),(R Z5051 u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1553,(R Z5816 u127 127),Z1553,Z1553⟩,⟨(R u80 Z2489 80),(R Z6604 u99 99),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3642,Z7491,Z3642,Z3642⟩⟩,⟨⟨Z884,(R Z5362 u127 127),Z884,Z884⟩,⟨Z1823,Z6006,Z1823,Z1823⟩,⟨Z2761,(R Z6772 u99 99),Z2761,Z2761⟩,⟨Z3862,Z7754,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4486,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),Z5542,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,Z6260,Z2044,Z2044⟩,⟨(R u121 Z3060 121),Z6953,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4724 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,(R (R Z5751 u120 120) u127 127),Z1384,Z1384⟩,⟨Z2250,Z6482,Z2250,Z2250⟩,⟨Z3451,(R Z7181 u99 99),Z3451,Z3451⟩⟩,⟨⟨Z621,Z5226,Z621,Z621⟩,⟨(R u1 Z1663 1),Z5841,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),(R Z6652 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3689,Z7568,Z3689,Z3689⟩⟩,⟨⟨Z917,(R Z5390 u109 109),Z917,Z917⟩,⟨Z1879,Z6048,Z1879,Z1879⟩,⟨Z2830,(R Z6829 u88 88),Z2830,Z2830⟩,(R Z4111 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4249 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5427,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1931,Z6104,Z1931,Z1931⟩,⟨(R u64 Z2898 64),(R Z6863 u99 99),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z270,Z4603,Z270,Z270⟩,⟨(R u57 Z1239 57),(R Z5584 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R Z6374 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,(R (R Z7018 u99 99) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z456 12),(R Z4951 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u96 Z1427 96),Z5781,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2386 126),(R Z6532 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3533,Z7262,Z3533,Z3533⟩⟩,⟨⟨(R u80 Z692 80),(R Z5287 u109 109),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1744,(R (R Z5867 u120 120) u127 127),Z1744,Z1744⟩,⟨Z2630,(R Z6720 u88 88),Z2630,Z2630⟩,⟨Z3763,(R Z7629 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4336,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R Z5472 u127 127),Z1072,Z1072⟩,⟨Z1971,Z6152,Z1971,Z1971⟩,⟨(R u121 Z2957 121),(R Z6890 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4651,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5677 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6412,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3328,Z7095,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z500 12),Z5024,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1497,(R Z5801 u127 127),Z1497,Z1497⟩,⟨Z2425,Z6570,Z2425,Z2425⟩,⟨Z3591,Z7320,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5311 u120 120) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,Z5980,Z1767,Z1767⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6751,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3823,(R (R (R Z7714 u88 88) u99 99) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4388,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u88 88),(R Z5502 u127 127),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u7 Z1997 7),Z6216,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6911,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4699 u120 120),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1349,Z5703,Z1349,Z1349⟩,⟨(R (R Z2236 u99 99) u108 108),Z6454,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3388,(R Z7133 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5055 u120 120) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1577 u32 32),(R Z5821 u109 109),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2509 57),(R Z6616 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z7508 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u84 Z894 84),(R Z5372 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,(R Z6014 u108 108),Z1831,Z1831⟩,⟨Z2770,(R Z6799 u99 99),Z2770,Z2770⟩,⟨Z3875,(R Z7765 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4508,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),(R Z5551 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2054,Z6274,Z2054,Z2054⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6967 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4728 u120 120) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z5756,Z1388,Z1388⟩,⟨Z2254,(R Z6494 u88 88),Z2254,Z2254⟩,⟨Z3458,(R Z7204 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z5234 u127 127),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5847 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6664,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3707,Z7588,Z3707,Z3707⟩⟩,⟨⟨Z943,(R Z5400 u120 120),Z943,Z943⟩,⟨Z1893,(R Z6058 u88 88),Z1893,Z1893⟩,⟨Z2839,(R (R Z6835 u88 88) u108 108),Z2839,Z2839⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4260,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,Z5444,Z1032,Z1032⟩,⟨Z1951,Z6118,Z1951,Z1951⟩,⟨(R u57 Z2945 57),Z6869,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z289,Z4615,Z289,Z289⟩,⟨(R u121 Z1265 121),Z5661,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2099 57),Z6382,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7041,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z473,Z4970,Z473,Z473⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5785 u127 127),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u126 Z2393 126),(R Z6542 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z7267,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z720 7),Z5296,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R Z5871 u127 127),Z1752,Z1752⟩,⟨(R Z2637 u52 52),Z6725,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,Z7643,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4348,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5481 u109 109),Z1076,Z1076⟩,⟨Z1975,Z6180,Z1975,Z1975⟩,⟨(R u121 Z2961 121),(R Z6894 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4666,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1322,(R Z5682 u109 109),Z1322,Z1322⟩,⟨(R Z2185 u108 108),Z6420,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3353,(R Z7107 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z535,(R Z5028 u127 127),Z535,Z535⟩,⟨(R u126 Z1535 126),(R Z5806 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6580,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3596,Z7333,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z849 65),(R Z5326 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5990,Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),Z6756,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3835,(R Z7741 u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z87,Z4404,Z87,Z87⟩,⟨Z1127,(R Z5506 u120 120),Z1127,Z1127⟩,⟨(R u71 Z2018 71),Z6224,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z6919,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4712 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1365,(R Z5707 u127 127),Z1365,Z1365⟩,⟨(R (R Z2240 u99 99) u108 108),Z6464,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3425,(R Z7153 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z599,Z5204,Z599,Z599⟩,⟨(R u96 Z1584 96),(R (R Z5829 u109 109) u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2521 57),(R Z6630 u99 99),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3661,(R (R Z7518 u88 88) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u84 Z902 84),Z5377,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1842 u52 52),Z6026,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2807 126),(R Z6811 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4058,(R Z7808 u108 108),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4528,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5562 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,Z6284,Z2058,Z2058⟩,⟨(R u126 Z3198 126),Z6976,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4921,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R Z5760 u127 127),Z1392,Z1392⟩,⟨(R u12 Z2258 12),(R Z6502 u88 88),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3500,Z7226,Z3500,Z3500⟩⟩,⟨⟨Z657,Z5256,Z657,Z657⟩,⟨(R Z1706 u99 99),(R (R Z5851 u120 120) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6680,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3713,Z7592,Z3713,Z3713⟩⟩,⟨⟨(R u84 Z952 84),Z5406,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1900,Z6066,Z1900,Z1900⟩,⟨Z2850,Z6843,Z2850,Z2850⟩,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4227,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),(R Z5414 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1920,Z6080,Z1920,Z1920⟩,⟨(R Z2874 u120 120),Z6853,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4548,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5575,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2077 u120 120),Z6356,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3207 126),Z6993,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u12 Z1404 12),(R Z5771 u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2308,(R Z6514 u88 88),Z2308,Z2308⟩,⟨Z3517,Z7237,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z679 80),(R Z5277 u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1729,(R Z5860 u120 120),Z1729,Z1729⟩,⟨(R u116 Z2599 116),(R Z6700 u108 108),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3735,Z7604,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4304 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1047,(R Z5453 u127 127),Z1047,Z1047⟩,⟨Z1957,Z6130,Z1957,Z1957⟩,⟨(R u121 Z2950 121),(R Z6878 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z295,(R Z4631 u109 109),Z295,Z295⟩,⟨(R u121 Z1276 121),(R Z5669 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z6398,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,(R Z7049 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z486,Z5010,Z486,Z486⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5792 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2407,Z6552,Z2407,Z2407⟩,⟨Z3568,(R Z7279 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z5303,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1758,Z5960,Z1758,Z1758⟩,⟨(R Z2665 u99 99),Z6740,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3789,(R Z7672 u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4359 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5493 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6194,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6900,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4683 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1337,(R Z5695 u120 120),Z1337,Z1337⟩,⟨Z2194,Z6432,Z2194,Z2194⟩,⟨Z3375,(R (R Z7121 u88 88) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z548 12),Z5047,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1544 126),Z5812,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2459,Z6592,Z2459,Z2459⟩,⟨Z3613,(R Z7380 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z864,Z5356,Z864,Z864⟩,⟨Z1819,Z6000,Z1819,Z1819⟩,⟨Z2755,Z6761,Z2755,Z2755⟩,⟨Z3858,(R (R Z7750 u99 99) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4416,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5531 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2036,(R Z6252 u88 88),Z2036,Z2036⟩,⟨(R u121 Z3048 121),Z6926,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4720 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1377,Z5736,Z1377,Z1377⟩,⟨(R u12 Z2246 12),Z6474,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3443,(R Z7167 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z615,Z5218,Z615,Z615⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R (R Z5836 u109 109) u120 120) u127 127),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u121 Z2544 121),(R Z6642 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3675,(R (R Z7548 u99 99) u108 108),Z3675,Z3675⟩⟩,⟨⟨Z907,Z5383,Z907,Z907⟩,⟨(R u116 Z1863 116),Z6036,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2825,Z6821,Z2825,Z2825⟩,⟨Z4083,(R Z7824 u99 99),Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4243 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5421,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1924,Z6092,Z1924,Z1924⟩,⟨(R u64 Z2886 64),(R Z6859 u108 108),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z267,Z4583,Z267,Z267⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5581 u120 120),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2081 u120 120),Z6364,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 Z3217 64),(R Z6997 u108 108),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z440,Z4947,Z440,Z440⟩,⟨(R u84 Z1422 84),Z5777,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6522 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3527,(R Z7253 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u80 Z689 80),Z5283,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1739,Z5864,Z1739,Z1739⟩,⟨Z2613,Z6714,Z2613,Z2613⟩,⟨Z3741,(R (R Z7614 u99 99) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4312 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,Z5468,Z1058,Z1058⟩,⟨Z1966,(R Z6144 u99 99),Z1966,Z1966⟩,⟨(R u121 Z2954 121),Z6887,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4643 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1296,Z5673,Z1296,Z1296⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6406 u88 88),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3325,Z7083,Z3325,Z3325⟩⟩,⟨⟨(R Z490 u76 76),(R Z5018 u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1487,Z5798,Z1487,Z1487⟩,⟨Z2415,Z6560,Z2415,Z2415⟩,⟨Z3581,(R Z7289 u108 108),Z3581,Z3581⟩⟩,⟨⟨(R u1 Z814 1),(R Z5307 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z5974,Z1762,Z1762⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6745,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3806,(R Z7696 u88 88),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4366 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,(R Z5498 u127 127),Z1112,Z1112⟩,⟨(R u7 Z1993 7),(R Z6206 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R Z6906 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4691 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z5699 u120 120),Z1341,Z1341⟩,⟨Z2212,Z6440,Z2212,Z2212⟩,⟨Z3384,(R Z7130 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z555 12),Z5052,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1566,(R Z5818 u109 109),Z1566,Z1566⟩,⟨(R u80 Z2495 80),Z6608,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3644,Z7502,Z3644,Z3644⟩⟩,⟨⟨(R Z885 u20 20),Z5363,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1825,Z6008,Z1825,Z1825⟩,⟨Z2766,(R Z6775 u108 108),Z2766,Z2766⟩,⟨Z3864,(R Z7755 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,Z4488,Z141,Z141⟩,⟨(R u7 Z1145 7),(R Z5543 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,Z6264,Z2047,Z2047⟩,⟨(R Z3069 u127 127),(R Z6955 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4725 u120 120) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1385,(R Z5752 u127 127),Z1385,Z1385⟩,⟨(R u12 Z2251 12),Z6484,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3454,(R Z7184 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z623,(R Z5227 u109 109),Z623,Z623⟩,⟨(R u1 Z1666 1),(R Z5842 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6656,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3690,Z7569,Z3690,Z3690⟩⟩,⟨⟨(R Z938 u20 20),(R Z5393 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1882,Z6050,Z1882,Z1882⟩,⟨Z2833,(R Z6831 u88 88),Z2833,Z2833⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4251 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5428 u120 120),Z1023,Z1023⟩,⟨Z1937,Z6108,Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z6864 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z271,Z4608,Z271,Z271⟩,⟨(R u57 Z1242 57),(R (R Z5585 u120 120) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z6376 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7027 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z459,(R Z4963 u120 120),Z459,Z459⟩,⟨(R u84 Z1429 84),(R Z5782 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2388 126),Z6534,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,Z7264,Z3534,Z3534⟩⟩,⟨⟨Z703,(R Z5288 u109 109),Z703,Z703⟩,⟨Z1746,(R Z5868 u127 127),Z1746,Z1746⟩,⟨Z2631,Z6721,Z2631,Z2631⟩,⟨Z3775,(R Z7633 u88 88),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4340 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1073,Z5475,Z1073,Z1073⟩,⟨Z1972,Z6160,Z1972,Z1972⟩,⟨(R u121 Z2958 121),Z6891,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4659,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1312 u58 58),Z5678,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2171,Z6414,Z2171,Z2171⟩,⟨Z3333,Z7097,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z503 12),Z5025,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1498,Z5802,Z1498,Z1498⟩,⟨Z2427,Z6572,Z2427,Z2427⟩,⟨Z3593,Z7322,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z843 65),(R Z5312 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z5984,Z1771,Z1771⟩,⟨(R (R u116 Z2713 116) u120 120),Z6752,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,⟨Z3824,(R (R Z7723 u88 88) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4390 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u88 88),(R Z5503 u120 120),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u71 Z2007 71),(R Z6218 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),Z6912,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z334,(R Z4706 u127 127),Z334,Z334⟩,⟨Z1352,(R Z5704 u127 127),Z1352,Z1352⟩,⟨(R (R Z2237 u99 99) u108 108),Z6456,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3390,Z7136,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z562 12),(R Z5056 u127 127),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R Z1578 u32 32),(R (R Z5822 u109 109) u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2512 57),Z6620,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z7512 u88 88),Z3651,Z3651⟩⟩,⟨⟨Z895,(R Z5374 u109 109),Z895,Z895⟩,⟨Z1833,(R Z6016 u108 108),Z1833,Z1833⟩,⟨Z2771,Z6801,Z2771,Z2771⟩,⟨Z3881,(R Z7798 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4510 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1167 71),(R Z5556 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z6276,Z2055,Z2055⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6971 u88 88),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4730 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1389,Z5757,Z1389,Z1389⟩,⟨(R u12 Z2255 12),(R Z6496 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3488,Z7217,Z3488,Z3488⟩⟩,⟨⟨(R Z650 u109 109),Z5248,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1695 65),Z5848,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6672,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3708,Z7589,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z945 84),Z5401,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1894,(R Z6060 u88 88),Z1894,Z1894⟩,⟨Z2843,Z6840,Z2843,Z2843⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4274,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,Z5445,Z1034,Z1034⟩,⟨Z1952,Z6120,Z1952,Z1952⟩,⟨(R u57 Z2946 57),(R Z6870 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,(R Z4618 u127 127),Z290,Z290⟩,⟨(R u121 Z1268 121),(R Z5662 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),Z6384,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7043,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z476,(R Z4971 u109 109),Z476,Z476⟩,⟨Z1447,(R Z5786 u120 120),Z1447,Z1447⟩,⟨(R u126 Z2394 126),(R Z6544 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,(R Z7268 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),(R Z5297 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,(R (R Z5872 u120 120) u127 127),Z1753,Z1753⟩,⟨(R u116 Z2640 116),Z6726,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3782,(R Z7648 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4354,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5484 u109 109),Z1077,Z1077⟩,⟨Z1976,Z6184,Z1976,Z1976⟩,⟨(R u121 Z2962 121),Z6895,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4667,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1326,(R (R Z5686 u109 109) u127 127),Z1326,Z1326⟩,⟨(R Z2186 u108 108),(R Z6422 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3357,Z7108,Z3357,Z3357⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5042,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u126 Z1536 126),(R Z5808 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6582,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3608,Z7334,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z853 65),Z5330,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,Z5992,Z1789,Z1789⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6757 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3837,Z7742,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z88,Z4406,Z88,Z88⟩,⟨(R Z1128 u88 88),(R (R Z5507 u120 120) u127 127),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u71 Z2019 71),Z6232,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6920,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4715,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1370,(R Z5709 u109 109),Z1370,Z1370⟩,⟨(R Z2241 u99 99),(R Z6466 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3430,(R (R Z7154 u99 99) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z602,Z5206,Z602,Z602⟩,⟨Z1590,(R (R Z5831 u109 109) u127 127),Z1590,Z1590⟩,⟨(R u57 Z2524 57),(R Z6632 u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3663,(R Z7527 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z903 84),(R Z5379 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1844 u52 52),Z6028,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2815 126),(R Z6814 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4060,Z7809,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4540,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5563 u109 109) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z6292,Z2061,Z2061⟩,⟨(R u126 Z3199 126),(R Z6978 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4927,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R Z5761 u109 109),Z1393,Z1393⟩,⟨Z2259,(R Z6504 u88 88),Z2259,Z2259⟩,⟨Z3501,(R Z7227 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5257 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1712,(R Z5852 u127 127),Z1712,Z1712⟩,⟨(R u116 Z2589 116),Z6688,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3715,(R Z7593 u108 108),Z3715,Z3715⟩⟩,⟨⟨Z969,(R Z5407 u127 127),Z969,Z969⟩,⟨Z1903,Z6068,Z1903,Z1903⟩,⟨Z2863,(R Z6844 u108 108),Z2863,Z2863⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4228,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5415 u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1921 u109 109),Z6082,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6856 u99 99),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4551 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5577,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2078,(R Z6358 u88 88),Z2078,Z2078⟩,⟨(R u126 Z3208 126),(R Z6994 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4940,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u12 Z1410 12),Z5772,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2310,(R Z6516 u88 88),Z2310,Z2310⟩,⟨Z3519,(R (R Z7241 u88 88) u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z680 80),Z5278,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1734,(R (R Z5861 u120 120) u127 127),Z1734,Z1734⟩,⟨(R u116 Z2602 116),Z6706,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3737,(R Z7605 u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4307,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,Z5462,Z1049,Z1049⟩,⟨Z1961,Z6132,Z1961,Z1961⟩,⟨(R u121 Z2951 121),(R Z6880 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z296,(R Z4635 u109 109),Z296,Z296⟩,⟨(R u121 Z1277 121),Z5670,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z6400,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3320,Z7056,Z3320,Z3320⟩⟩,⟨⟨(R Z487 u76 76),(R Z5013 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5793 u109 109) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2409,(R Z6554 u108 108),Z2409,Z2409⟩,⟨Z3569,(R Z7283 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z5304 u120 120),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1759,Z5962,Z1759,Z1759⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6741 u99 99),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3801,(R Z7684 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4360 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5494,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6196,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6901,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4684 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1338,Z5696,Z1338,Z1338⟩,⟨Z2196,(R Z6434 u108 108),Z2196,Z2196⟩,⟨Z3376,(R Z7122 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u12 Z549 12),(R Z5048 u120 120),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u126 Z1545 126),(R Z5814 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2482,Z6600,Z2482,Z2482⟩,⟨Z3620,(R Z7392 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z873,(R Z5360 u120 120),Z873,Z873⟩,⟨Z1820,(R Z6002 u99 99),Z1820,Z1820⟩,⟨Z2757,Z6763,Z2757,Z2757⟩,⟨Z3859,(R Z7751 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4420 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),Z5540,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6254,Z2041,Z2041⟩,⟨(R u121 Z3058 121),Z6949,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4722 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,Z5745,Z1378,Z1378⟩,⟨Z2247,Z6476,Z2247,Z2247⟩,⟨Z3446,(R Z7169 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z618,(R Z5219 u120 120),Z618,Z618⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R Z5837 u109 109) u127 127),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6644 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R Z7557 u108 108),Z3677,Z3677⟩⟩,⟨⟨Z909,(R Z5387 u120 120),Z909,Z909⟩,⟨(R (R Z1866 u99 99) u108 108),Z6040,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2826,Z6824,Z2826,Z2826⟩,⟨Z4084,(R (R Z7827 u99 99) u108 108),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4247,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5423 u109 109),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1925,Z6100,Z1925,Z1925⟩,⟨(R u64 Z2887 64),Z6860,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z268,Z4594,Z268,Z268⟩,⟨(R (R Z1208 u20 20) u32 32),Z5582,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2082 u120 120),Z6368,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 Z3220 64),Z7000,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4949 u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1424,(R Z5778 u127 127),Z1424,Z1424⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6524 u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3530,Z7254,Z3530,Z3530⟩⟩,⟨⟨(R u80 Z690 80),(R Z5284 u127 127),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1740,(R Z5865 u127 127),Z1740,Z1740⟩,⟨Z2625,Z6717,Z2625,Z2625⟩,⟨Z3754,(R Z7623 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4316,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,(R Z5470 u120 120),Z1064,Z1064⟩,⟨Z1968,Z6148,Z1968,Z1968⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4644 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1302,Z5675,Z1302,Z1302⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6408 u88 88),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3326,(R Z7084 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z491,Z5019,Z491,Z491⟩,⟨Z1495,(R Z5799 u120 120),Z1495,Z1495⟩,⟨Z2417,Z6566,Z2417,Z2417⟩,⟨Z3583,Z7308,Z3583,Z3583⟩⟩,⟨⟨(R u1 Z817 1),(R Z5309 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z5976,Z1763,Z1763⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6747,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3808,(R (R Z7705 u88 88) u99 99),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4368 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z5499,Z1119,Z1119⟩,⟨(R u7 Z1995 7),(R Z6208 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z6907,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4692 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1346,(R Z5701 u127 127),Z1346,Z1346⟩,⟨Z2228,Z6448,Z2228,Z2228⟩,⟨Z3385,Z7131,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z556 12),(R Z5053 u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1569,(R Z5819 u109 109),Z1569,Z1569⟩,⟨(R (R Z2501 u108 108) u128 128),Z6612,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3645,Z7503,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z891 84),(R Z5370 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,Z6010,Z1827,Z1827⟩,⟨Z2767,Z6794,Z2767,Z2767⟩,⟨Z3866,(R Z7759 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4502 u120 120),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1146 7),Z5547,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R Z6268 u99 99),Z2052,Z2052⟩,⟨Z3071,Z6959,Z3071,Z3071⟩⟩,⟨⟨Z387,(R (R Z4726 u120 120) u127 127),Z387,Z387⟩,⟨Z1386,(R Z5753 u109 109),Z1386,Z1386⟩,⟨(R u12 Z2252 12),Z6490,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3455,Z7185,Z3455,Z3455⟩⟩,⟨⟨Z625,Z5230,Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z5844 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R Z6660 u108 108),Z2556,Z2556⟩,⟨Z3691,Z7572,Z3691,Z3691⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5396 u109 109) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,Z6052,Z1885,Z1885⟩,⟨Z2836,(R (R Z6832 u88 88) u99 99),Z2836,Z2836⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4252 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,Z5429,Z1025,Z1025⟩,⟨(R (R Z1948 u46 46) u54 54),Z6114,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R (R Z6865 u99 99) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z285,(R Z4610 u120 120),Z285,Z285⟩,⟨(R u57 Z1244 57),(R Z5586 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),Z6378,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7033 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z465,Z4964,Z465,Z465⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5783 u120 120),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u126 Z2390 126),Z6536,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,(R Z7265 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5291 u109 109) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,(R Z5869 u120 120),Z1749,Z1749⟩,⟨Z2632,Z6723,Z2632,Z2632⟩,⟨Z3776,(R Z7634 u88 88),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4342,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,(R Z5478 u120 120),Z1074,Z1074⟩,⟨Z1973,Z6168,Z1973,Z1973⟩,⟨(R u121 Z2959 121),Z6892,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4660,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5679 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2180,Z6416,Z2180,Z2180⟩,⟨Z3351,(R Z7100 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z512,(R Z5026 u120 120),Z512,Z512⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5804 u120 120),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2432,(R Z6574 u99 99),Z2432,Z2432⟩,⟨Z3594,Z7329,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z845 65),Z5321,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5986 u88 88),Z1773,Z1773⟩,⟨Z2719,(R Z6753 u88 88),Z2719,Z2719⟩,⟨Z3830,Z7738,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4392 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1125 u88 88),Z5504,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u71 Z2012 71),(R Z6220 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),(R Z6913 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4707 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R Z5705 u120 120),Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z6460,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3413,(R Z7145 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u12 Z566 12),Z5198,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u96 Z1580 96),(R Z5826 u109 109),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u57 Z2515 57),Z6626,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3656,(R Z7513 u88 88),Z3656,Z3656⟩⟩,⟨⟨Z899,Z5375,Z899,Z899⟩,⟨Z1836,Z6018,Z1836,Z1836⟩,⟨(R u126 Z2803 126),(R Z6802 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3939,(R (R Z7799 u99 99) u108 108),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4511 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1169 71),(R Z5559 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2056,(R Z6280 u108 108),Z2056,Z2056⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6972,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4731 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1390,(R Z5758 u120 120),Z1390,Z1390⟩,⟨Z2256,(R Z6498 u88 88),Z2256,Z2256⟩,⟨Z3489,(R Z7220 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5253,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1703 65),(R Z5849 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6674 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3710,(R Z7590 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R u84 Z948 84),(R Z5402 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1895,Z6062,Z1895,Z1895⟩,⟨Z2848,(R Z6841 u99 99),Z2848,Z2848⟩,Z4197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4276,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R Z5446 u109 109),Z1038,Z1038⟩,⟨Z1953,Z6124,Z1953,Z1953⟩,⟨(R u57 Z2947 57),(R Z6874 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z292,(R Z4620 u127 127),Z292,Z292⟩,⟨(R u121 Z1270 121),Z5663,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),(R Z6386 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7044,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z483,Z4992,Z483,Z483⟩,⟨Z1459,(R (R Z5787 u120 120) u127 127),Z1459,Z1459⟩,⟨Z2401,Z6546,Z2401,Z2401⟩,⟨Z3563,(R Z7273 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),Z5298,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z5954,Z1755,Z1755⟩,⟨(R u116 Z2643 116),(R Z6727 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3783,Z7651,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4355,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5486 u109 109),Z1079,Z1079⟩,⟨Z1977,Z6188,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6896,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4668,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1328,(R Z5690 u120 120),Z1328,Z1328⟩,⟨Z2187,(R Z6424 u99 99),Z2187,Z2187⟩,⟨Z3359,Z7109,Z3359,Z3359⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5044 u120 120),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5809,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6584,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3609,Z7342,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z854 65),(R Z5332 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z5994,Z1790,Z1790⟩,⟨(R (R Z2743 u54 54) u61 61),Z6758,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3839,Z7743,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4408,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z5508 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6240,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),(R Z6921 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4716,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,Z5710,Z1372,Z1372⟩,⟨Z2243,(R Z6468 u99 99),Z2243,Z2243⟩,⟨Z3433,(R Z7155 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z603,(R Z5207 u127 127),Z603,Z603⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5832 u109 109) u120 120),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2538 121),(R Z6634 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3665,Z7530,Z3665,Z3665⟩⟩,⟨⟨(R u84 Z904 84),Z5380,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u116 Z1856 116),Z6030,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2816 126),Z6815,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4064,(R Z7812 u108 108),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4543 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5565 u109 109) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,Z6350,Z2067,Z2067⟩,⟨(R u126 Z3204 126),(R Z6982 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4928,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R Z5766 u109 109),Z1394,Z1394⟩,⟨(R u12 Z2260 12),(R (R Z6506 u88 88) u99 99),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3503,Z7229,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5267 u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1723,(R Z5854 u120 120),Z1723,Z1723⟩,⟨(R u116 Z2590 116),(R Z6690 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3716,Z7594,Z3716,Z3716⟩⟩,⟨⟨(R u84 Z998 84),(R Z5409 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1909,Z6070,Z1909,Z1909⟩,⟨Z2864,Z6845,Z2864,Z2864⟩,(R Z4221 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33002 ok33002)
