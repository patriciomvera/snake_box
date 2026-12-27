import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s27361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391851) (lf 57349) (lf 57349)) (node (lf 127005875298467) (lf 7822284272944942678060) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125705) (lf 9371927891819419615318) (lf 119310502125705) (lf 119310502125705)) (node (lf 58830516477995) (lf 7453376403172240179226) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 106507) (lf 864785690750451723) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 1035944469373550644) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 7453160220494521352200) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 909828291610361904) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1117010364661170262) (lf 14161207443) (lf 14161207443)) (node (lf 11584834533905444192282) (lf 954868679756480570) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691900407449987498056) (lf 828743704692031500) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3244301)) (node (node (lf 1302559) (lf 1080958476085461032) (lf 1302559) (lf 1302559)) (node (lf 55530505150531) (lf 9372026958916594040896) (lf 55530505150531) (lf 55530505150531)) (node (lf 9371950412022486253726) (lf 8781559987581718446100) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522881))) (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 58826892337187) (lf 864791188308672564) (lf 58826892337187) (lf 58826892337187)) (node (lf 8043708269824413548682) (lf 9150593986731289870426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974501) (lf 882806693040783396) (lf 1974501) (lf 1974501))) (node (node (lf 7526974222789667537028) (lf 117653515960331) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 1080987063388209204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522515988) (lf 6494001586253917896712) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 891820490707484740) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777044238822162438) (lf 7084324429206577840156) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823350956079) (lf 1144026463994478650) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272265) (lf 8781343810401557757964) (lf 15101272265) (lf 15101272265)) (lf 3227927)) (node (node (lf 1302685) (lf 105557411708968) (lf 1302685) (lf 1302685)) (node (lf 125907571875973) (lf 9371909869724328706120) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 7010510428015306260502) (lf 1876069) (lf 1876069)) (lf 3244363))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 3288703013) (lf 136347495383092) (lf 3288703013) (lf 3288703013)) (node (lf 647243) (lf 9150666047623862812768) (lf 647243) (lf 647243)) (node (lf 110621361578709332567638062) (lf 855785095410728998) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1433739) (lf 105562176487482) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1080963973643714614) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 7969786148149640167432) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905708208312) (lf 7969885260326791331908) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1515669) (lf 1144000075715215388) (lf 1515669) (lf 1515669)) (node (lf 1144019871287656606) (lf 1144040757645852730) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 122060489244826) (lf 7969903243938975268876) (lf 122060489244826) (lf 122060489244826)) (lf 3408169)) (node (node (lf 87650737709102135901454371) (lf 954875276826345512) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630151012419) (lf 8855392030659290234956) (lf 56630151012419) (lf 56630151012419)) (node (lf 15504007367) (lf 909828289865531414) (lf 15504007367) (lf 15504007367)) (lf 3359063))) (node (node (node (lf 73735) (lf 1026906483658555403) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 963880277192015924) (lf 4228259887) (lf 4228259887)) (node (lf 5302231113) (lf 6124985639985762959368) (lf 5302231113) (lf 5302231113)) (node (lf 1974385) (lf 828759099868315690) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 1026926274868150283) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 8043744286519220420662) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 8191237149027105013768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260675)) (node (node (lf 85232590957989897410068490) (lf 7379562406379015110684) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 8412670166292385923136) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424395685918) (lf 6493947549655459119124) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244337)) (node (node (lf 55528894308389) (lf 819749693805723692) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 9150639015030982262860) (lf 1646665) (lf 1646665)) (node (lf 16712081639) (lf 7969741122048971030554) (lf 16712081639) (lf 16712081639)) (lf 3342687)))) (node (node (node (node (lf 548869) (lf 3539307) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 9150449846254446313516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270217) (lf 9150593984532266614870) (lf 14564270217) (lf 14564270217)) (node (lf 1630361895557480490) (lf 828753601907441700) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155211) (lf 1053936877918584843) (lf 1155211) (lf 1155211)) (node (lf 62125695688745) (lf 1026938369496236084) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698586323) (lf 6125012661583527231496) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 8781505959779352690736) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 1117012562409111563) (lf 46732801187861) (lf 46732801187861)) (node (lf 483357) (lf 1026926274868150330) (lf 483357) (lf 483357)) (node (lf 14564384981) (lf 7453151215494289850380) (lf 14564384981) (lf 14564384981)) (lf 3211535)) (node (node (lf 4228112407) (lf 112155286732840) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 8855355999663247949896) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321433) (lf 6493947550754970746902) (lf 15101321433) (lf 15101321433)) (lf 3195205))) (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 1144014369366392884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058124478159274122) (lf 8855491117547673960538) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1876141) (lf 7453340379872779288612) (lf 1876141) (lf 1876141))) (node (node (lf 253969) (lf 126450682724363) (lf 253969) (lf 253969)) (node (lf 1080969475564863632) (lf 1080989262411497524) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 117112149942421) (lf 7453232278088559411208) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783959) (lf 972888582535184458) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429905047) (lf 864776894657495068) (lf 14429905047) (lf 14429905047)) (node (lf 69823216672799) (lf 1026938369496236090) (lf 69823216672799) (lf 69823216672799)) (node (lf 1794139) (lf 7969741114352389636108) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 1843357) (lf 900825483422728232) (lf 1843357) (lf 1843357)) (node (lf 8412670172896167502018) (lf 8855419050058031251528) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 195719848296484) (lf 8781397859094644441110) (lf 195719848296484) (lf 195719848296484)) (lf 3457357))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 954868679756480564) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 9372063010803357253738) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735783) (lf 972878685722574886) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695879) (lf 126450682773515) (lf 1695879) (lf 1695879)) (node (lf 65424633159703) (lf 8412580088802280210486) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511405016791359471638) (lf 891813890416492552) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563640382) (lf 8191327255104513048646) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1515657) (lf 900805692213379100) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 6051207677487115059220) (lf 53332690034775) (lf 53332690034775)) (lf 3162411)) (node (node (lf 15235063971) (lf 1080976068271767592) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 8855401037858544992332) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781959) (lf 8191210135125922136086) (lf 16577781959) (lf 16577781959)) (lf 3178841))) (node (node (node (lf 1122439) (lf 3489988619) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 1080973869248479284) (lf 7449468971) (lf 7449468971)) (node (lf 7584096333) (lf 7231790284410349322248) (lf 7584096333) (lf 7584096333)) (node (lf 16175194289) (lf 972878685991010346) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456905) (lf 1008916274136809483) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 8634058111277509328950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 8191246156226359771144) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 981870491076804746) (lf 8412580074508629049372) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 97322144410151951708749891) (lf 8412679173491640680512) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025162911) (lf 8781343814799604269076) (lf 123710025162911) (lf 123710025162911)) (lf 3473717)) (node (node (lf 1026915284114751620) (lf 954857684640104492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286983) (lf 9150593983432754987092) (lf 5973286983) (lf 5973286983)) (node (lf 16175112393) (lf 7969759136447480545306) (lf 16175112393) (lf 16175112393)) (lf 3375461)))) (node (node (node (node (lf 286731) (lf 3260783) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 7896125292435443646508) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 9371972927815693402198) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 6494019616045590200356) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 3892740107) (lf 1155085) (lf 1155085)) (node (lf 35737416572945) (lf 1117010363385823284) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430134467) (lf 7453178234893030866952) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 8191246178216592326704) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 1144037459110920203) (lf 14295408787) (lf 14295408787)) (node (lf 434221) (lf 1116998268757737530) (lf 434221) (lf 434221)) (node (lf 16711885015) (lf 6124994649384040972300) (lf 16711885015) (lf 16711885015)) (lf 3326223)) (node (node (lf 1302679) (lf 125351036878888) (lf 1302679) (lf 1302679)) (node (lf 97926090784102505085681668) (lf 9150539933640156676168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 8781343815899115896854) (lf 7181492323) (lf 7181492323)) (lf 3211591))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 116553870164020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167947789) (lf 9372026973210245202010) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574827) (lf 828755801064947750) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647199) (lf 131950724382772) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 1144046255204073524) (lf 3959873587) (lf 3959873587)) (node (lf 117112082825364) (lf 7231889363602151653384) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577650871) (lf 7969876249829001691198) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376981) (lf 963856087936040988) (lf 12416376981) (lf 12416376981)) (node (lf 96114251522628260181950494) (lf 1144031961552699450) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558297154224275482) (lf 7453277316283856453644) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293467)) (node (node (lf 1581201) (lf 1026926274868150312) (lf 1581201) (lf 1581201)) (node (lf 8412670172895966150788) (lf 8634085142770878251080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 7969759134248457289750) (lf 15369543845) (lf 15369543845)) (lf 3244369))) (node (node (node (lf 11074084997) (lf 774704900767711243) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 1026926274868150324) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 6051162634893771505672) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 7453340380972290916390) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581133446) (lf 136348770959418) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 7896107283534492270646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441649815) (lf 7231979435594699227144) (lf 119311441649815) (lf 119311441649815)) (lf 140204243271902)) (node (node (lf 972878684649324680) (lf 981870486714007580) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953575609) (lf 7896125303430559924288) (lf 12953575609) (lf 12953575609)) (node (lf 69825498701855) (lf 7231799298206673846292) (lf 69825498701855) (lf 69825498701855)) (lf 3309867)) (node (node (lf 12013887651) (lf 1080987063388209192) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 8855419052257054507084) (lf 127008023060679) (lf 127008023060679)) (node (lf 127008828350631) (lf 6493992588950267789338) (lf 127008828350631) (lf 127008828350631)) (lf 3391835))) (node (node (node (lf 40134926016521) (lf 119852807553035) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702699) (lf 1008918473160097844) (lf 11879702699) (lf 11879702699)) (node (lf 12396716463577138528272) (lf 5682272789415183171592) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 974899) (lf 7969876238833885413418) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1053954470104891403) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 9371954895824997842998) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 8191327221019652587528) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 1946378261) (lf 8265042150715703230492) (lf 1946378261) (lf 1946378261)) (node (lf 15235326147) (lf 8634085138372831739968) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099679) (lf 7453250299084138692628) (lf 122610245099679) (lf 122610245099679)) (lf 3424567)) (node (node (lf 1368103) (lf 819749694074175532) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 9371981933915436531796) (lf 4899512329) (lf 4899512329)) (node (lf 131956832239816) (lf 7969786158045244817434) (lf 131956832239816) (lf 131956832239816)) (lf 3506533)))) (node (node (node (node (lf 548899) (lf 3408241) (lf 548899) (lf 548899)) (node (lf 1333088032240467976) (lf 9371954890327439704108) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99740291233317385788735498) (lf 9372026971011221946454) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974507) (lf 7305703376888051138596) (lf 1974507) (lf 1974507))) (node (node (lf 81000834017446539126980612) (lf 105557411659787) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645491191824) (lf 1117012562409111604) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48933972369429) (lf 7231862342004387381256) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 8191327243009885143088) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 85765799608348) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 1080973869248479290) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762026697) (lf 6125012663782550487052) (lf 136903762026697) (lf 136903762026697)) (lf 3277077)) (node (node (lf 12819095707) (lf 100059450884136) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 8412679177889687191624) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 7010501420816051503126) (lf 15369789635) (lf 15369789635)) (lf 3342663))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 125351036928052) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 8855473106447699329120) (lf 13758980237) (lf 13758980237)) (node (lf 62129856897071) (lf 828759099599880230) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302673) (lf 100064886734902) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 981884780365168694) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 7010555456314998652936) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161176) (lf 8191264200311683235902) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12416376969) (lf 1035913683047710748) (lf 12416376969) (lf 12416376969)) (node (lf 140200551833775) (lf 1117012562409111610) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245066955) (lf 7453340366678639755276) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 1335331) (lf 954873077803057192) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 9371981927318366765128) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808136231) (lf 7305703369191469744150) (lf 61029808136231) (lf 61029808136231)) (lf 3391829))) (node (node (node (lf 13221601413) (lf 85771235524636) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 1116998268757737524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 7969624018563054534664) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 7969876236634862157862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 139277) (lf 963875879145439243) (lf 139277) (lf 139277)) (node (lf 105015777091735) (lf 8855355989767643299894) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 8191210127429340741640) (lf 135804116066455) (lf 135804116066455)) (lf 3162371)) (node (node (lf 32437673615379) (lf 1053928081825677340) (lf 32437673615379) (lf 32437673615379)) (node (lf 1597507) (lf 8855355995265201438784) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 8191029990041315360788) (lf 69825364451359) (lf 69825364451359)) (lf 3440941)) (node (node (lf 55528088969251) (lf 1144040757645852712) (lf 55528088969251) (lf 55528088969251)) (node (lf 8486430125394151096454) (lf 9150593979034708475980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 828753601236353050) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162463))) (node (node (node (lf 9740205152082650513412) (lf 94561490010123) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745452199) (lf 1144026463994478644) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 6493929528659879837704) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 8781559999676346351658) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403094675) (lf 1117009265149542484) (lf 10403094675) (lf 10403094675)) (node (lf 3959775259) (lf 9150666024534118629430) (lf 3959775259) (lf 3959775259)) (node (lf 66526426865737) (lf 6051198665889813790732) (lf 66526426865737) (lf 66526426865737)) (lf 3293449)) (node (node (lf 10537361549) (lf 94561892663336) (lf 10537361549) (lf 10537361549)) (node (lf 14161633475) (lf 8855464081656258527296) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 909828289731313684) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244351)) (node (node (lf 88858040197222780681601030) (lf 981879282807029804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502125765) (lf 8412697199984778100822) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 7453340374375221149722) (lf 1925227) (lf 1925227)) (lf 3424615))))) (node (node (node (node (node (lf 90117) (lf 3441003) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 8265006130714777223212) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512009) (lf 8412724221582542372950) (lf 13490512009) (lf 13490512009)) (node (lf 1630363545429098570) (lf 7969903251635556663322) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 221195) (lf 918828887084204043) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 1080980466318344244) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 7969669054559328321544) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 1071957878195994672) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1144031962425442390) (lf 12013756563) (lf 12013756563)) (node (lf 532539) (lf 963875879145439290) (lf 532539) (lf 532539)) (node (lf 123709622509781) (lf 7010429357724455305228) (lf 123709622509781) (lf 123709622509781)) (lf 3293453)) (node (node (lf 2080595991) (lf 3892740136) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 7822338331533634011208) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 8781623037976501747732) (lf 1843297) (lf 1843297)) (lf 3547567))) (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 981884780365135924) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 9371954915616207143002) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974477) (lf 891813892295540772) (lf 1974477) (lf 1974477))) (node (node (lf 7527046280383705464964) (lf 119852807651339) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564880044) (lf 1117015860944044084) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1531270608053633044) (lf 828753600028393480) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 909834889216999492) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777044239291965446) (lf 9371720694350722990108) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576148527) (lf 963886874261880890) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711950553) (lf 828752500785184780) (lf 16711950553) (lf 16711950553)) (lf 3277079)) (node (node (lf 1581215) (lf 109955995090984) (lf 1581215) (lf 1581215)) (node (lf 125908377247941) (lf 8265123239698251857992) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848542276) (lf 7231871356900223533078) (lf 195719848542276) (lf 195719848542276)) (lf 3293515))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 139646432919604) (lf 26941055082509) (lf 26941055082509)) (node (lf 647239) (lf 9372026976508780085344) (lf 647239) (lf 647239)) (node (lf 110621361578709332299202606) (lf 882806693175001126) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695883) (lf 105562444922938) (lf 1695883) (lf 1695883)) (node (lf 34638307680279) (lf 7527136373262611120182) (lf 34638307680279) (lf 34638307680279)) (node (lf 65427317907527) (lf 8781442887394336833544) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089087) (lf 7969903274725300846660) (lf 2089087) (lf 2089087))) (node (node (lf 1777813) (lf 819740897981153308) (lf 1777813) (lf 1777813)) (node (lf 1144019871287591070) (lf 7527172407557188288576) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122060489179290) (lf 8781559983183671934988) (lf 122060489179290) (lf 122060489179290)) (lf 3424553)) (node (node (lf 11208532131) (lf 963882476215304232) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 8043744298613848326220) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007335) (lf 7305766419586253045782) (lf 15504007335) (lf 15504007335)) (lf 3408215))) (node (node (node (lf 188423) (lf 1116978477548142603) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 981894675969933364) (lf 7449485359) (lf 7449485359)) (node (lf 7583948873) (lf 6272559592575707807752) (lf 7583948873) (lf 7583948873)) (node (lf 7584210993) (lf 7453277332776530870314) (lf 7584210993) (lf 7584210993))) (node (node (lf 1187981) (lf 1116998270033264704) (lf 1187981) (lf 1187981)) (node (lf 135802505322663) (lf 8265105215404137693238) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 8781532959386884407304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3285391)) (node (node (lf 711654513434574986) (lf 7527136358968959959068) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570617411) (lf 8855392024062220468288) (lf 5570617411) (lf 5570617411)) (node (lf 123710025195735) (lf 7231817312605183361044) (lf 123710025195735) (lf 123710025195735)) (lf 3309873)) (node (node (lf 55528894341157) (lf 94561892728876) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 9372062994310682837068) (lf 4899528773) (lf 4899528773)) (node (lf 16175128777) (lf 6494019610548032061466) (lf 16175128777) (lf 16175128777)) (lf 3440993)))) (node (node (node (node (lf 155655) (lf 3162479) (lf 155655) (lf 155655)) (node (lf 1035927981531652230) (lf 9371810775139363586092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972888033719779464) (lf 9371954913417183887446) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 7305658340891777351716) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269899) (lf 100059182432267) (lf 1269899) (lf 1269899)) (node (lf 35737416605737) (lf 1035945568885194804) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916739) (lf 6272586614173472079880) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 7453367408067613327408) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182836931262867980292) (lf 1026943867054456843) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 532533) (lf 1035933474257109050) (lf 532533) (lf 532533)) (node (lf 123709622509769) (lf 7969660049559096819724) (lf 123709622509769) (lf 123709622509769)) (lf 3244303)) (node (node (lf 6375596055) (lf 116553870114856) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 7896161336625625464904) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101313240) (lf 7010456384819777716246) (lf 15101313240) (lf 15101313240)) (lf 3227973))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 105557411708980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 9150639022727563657306) (lf 1679437) (lf 1679437)) (node (lf 1679533) (lf 7453367401470543560740) (lf 1679533) (lf 1679533))) (node (node (lf 385041) (lf 126453166161972) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 1144039658134208564) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 7969741112153366380552) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783927) (lf 1071967774337515594) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551422750854) (lf 900805692213329948) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 96111964126363120197550110) (lf 1035945568885194810) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 828755799320117260) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 12953297041) (lf 918839882200645672) (lf 12953297041) (lf 12953297041)) (node (lf 7822338331541218279556) (lf 9150566955237920948296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789637) (lf 6494019608349008805910) (lf 15369789637) (lf 15369789637)) (lf 3490125))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 963875879145439284) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 5460866824533992112136) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735759) (lf 999900283486847014) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1433759) (lf 128649974464523) (lf 1433759) (lf 1433759)) (node (lf 11437260579116744491030) (lf 8486367065097252634678) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748167) (lf 909828288926007304) (lf 119311441748167) (lf 119311441748167)) (lf 1720444884563509310)) (node (node (lf 1777801) (lf 918820090991296540) (lf 1777801) (lf 1777801)) (node (lf 4362592305) (lf 8486403099391829803072) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701915) (lf 6124994653782087483412) (lf 69825498701915) (lf 69825498701915)) (lf 3195179)) (node (node (lf 11476983971) (lf 1026937269984591912) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 9150548943038434689100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 7969903249436533407766) (lf 16577781927) (lf 16577781927)) (lf 3277145))) (node (node (node (lf 1237127) (lf 9328558120) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 1117002666804314164) (lf 4228243495) (lf 4228243495)) (node (lf 7584096329) (lf 7305577260705321746440) (lf 7584096329) (lf 7584096329)) (node (lf 1974449) (lf 7453340383171314171946) (lf 1974449) (lf 1974449))) (node (node (lf 1450129) (lf 1026930672914726923) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651826838) (lf 9150566945342316298294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 7969903241739952013320) (lf 48934106603593) (lf 48934106603593)) (lf 3482023)) (node (node (lf 981871590588432522) (lf 8486367050803601473564) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 9371909865326282195008) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862863) (lf 7453223277486374420500) (lf 140202833862863) (lf 140202833862863)) (lf 3522869)) (node (node (lf 125355399856260) (lf 1008900880973856812) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528713) (lf 9371954912317672259668) (lf 4899528713) (lf 4899528713)) (node (lf 16711983305) (lf 7010555466210603302938) (lf 16711983305) (lf 16711983305)) (lf 3391845)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 8634031084182186917932) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 9371981935014948159574) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 828755800930730020) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42334217707533) (lf 9328607284) (lf 42334217707533) (lf 42334217707533)) (node (lf 62126769446953) (lf 1144031961552699444) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134419) (lf 7969687068957837836296) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 7969903263730184568880) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295474325) (lf 1144039658134208523) (lf 14295474325) (lf 14295474325)) (node (lf 434205) (lf 1144019866924613690) (lf 434205) (lf 434205)) (node (lf 123709622493385) (lf 6272568601973985820684) (lf 123709622493385) (lf 123709622493385)) (lf 3178773)) (node (node (lf 1564831) (lf 126450682724392) (lf 1564831) (lf 1564831)) (node (lf 97926681079912863791333380) (lf 9371900862525073948744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024067) (lf 6125057705276382412822) (lf 6913024067) (lf 6913024067)) (lf 3227975))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 117653516009524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495237412451287052) (lf 9372063002007264231514) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929871) (lf 7453250308979743342630) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81605370723245044590002182) (lf 136347495333899) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405347) (lf 864791188308705334) (lf 3691405347) (lf 3691405347)) (node (lf 118761551593620) (lf 7453250292487068925960) (lf 118761551593620) (lf 118761551593620)) (node (lf 2039929) (lf 7453376422963449479230) (lf 2039929) (lf 2039929))) (node (node (lf 1237129) (lf 981870486713958428) (lf 1237129) (lf 1237129)) (node (lf 140200686117047) (lf 1008926169741606970) (lf 140200686117047) (lf 140200686117047)) (node (lf 1558297154224209946) (lf 7969786150348663422988) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359011)) (node (node (lf 1843345) (lf 1053947873035026472) (lf 1843345) (lf 1843345)) (node (lf 8412670172896167501956) (lf 9150593976835685220424) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 8781415873493153955862) (lf 1892455) (lf 1892455)) (lf 3293521))) (node (node (node (lf 13221568645) (lf 85765396856839) (lf 13221568645) (lf 13221568645)) (node (lf 11879686309) (lf 1035933474257109044) (lf 11879686309) (lf 11879686309)) (node (lf 7449862223) (lf 6124949611188743929864) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 7969849215037097885734) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187857) (lf 900825483422728203) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503480342) (lf 9150485880549023481910) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122609976631495) (lf 7305766411889671651336) (lf 122609976631495) (lf 122609976631495)) (lf 140204243271870)) (node (node (lf 1269787) (lf 1008892084880883740) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 8265060184905422045248) (lf 12953575601) (lf 12953575601)) (node (lf 52232909938767) (lf 7305586274501646270484) (lf 52232909938767) (lf 52232909938767)) (lf 3326251)) (node (node (lf 15235113123) (lf 1035953265466703912) (lf 15235113123) (lf 15235113123)) (node (lf 127007486173379) (lf 9150566957436944203852) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 7010501423015074758682) (lf 135805726941383) (lf 135805726941383)) (lf 3440987))) (node (node (node (lf 9740061023700435124228) (lf 123151745089547) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702695) (lf 1026932871938015284) (lf 11879702695) (lf 11879702695)) (node (lf 12396716473472877428752) (lf 6051207670890045292552) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 811091) (lf 7453376411968333201450) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 963886877818667092) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 9371972910223507357750) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882121) (lf 8781623031379431981064) (lf 66526426882121) (lf 66526426882121)) (lf 3211529)) (node (node (lf 1946378253) (lf 9150485866255372320796) (lf 1946378253) (lf 1946378253)) (node (lf 13624729795) (lf 8855446067257749012544) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 7969759133148945661972) (lf 140202699612367) (lf 140202699612367)) (lf 3522871)) (node (node (lf 56628540153895) (lf 7084369473998944649260) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 9150639019429028773972) (lf 48933166948361) (lf 48933166948361)) (node (lf 136354878750920) (lf 855785094605422618) (lf 136354878750920) (lf 136354878750920)) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732508168) (lf 8855464070661142249516) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 129207314784459) (lf 8412724223781565628506) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925349) (lf 7453277329477995986980) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136196747268) (lf 109955995041803) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 91882494649641645491159056) (lf 1144034160575987764) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 46734814781461) (lf 7305649318299359805448) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 909831590682116158) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650327059) (lf 864776894657396764) (lf 30238650327059) (lf 30238650327059)) (node (lf 35738356244511) (lf 963882476215304250) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 6272586616372495335436) (lf 14564368585) (lf 14564368585)) (lf 3326229)) (node (node (lf 14966579355) (lf 864791188308672552) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 8634040106774604464200) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772475619) (lf 7453223278585886048278) (lf 15772475619) (lf 15772475619)) (lf 3490121))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 3288703019) (lf 126450682773556) (lf 3288703019) (lf 3288703019)) (node (lf 13758931085) (lf 9371981940512506298464) (lf 13758931085) (lf 13758931085)) (node (lf 69826438324327) (lf 7305703377987562766374) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 954863185889493046) (lf 1433745) (lf 1433745)) (node (lf 100067571941522) (lf 1008906378532044854) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232775720983) (lf 7231916385199915925512) (lf 52232775720983) (lf 52232775720983)) (node (lf 25233924184) (lf 8781560010671462629438) (lf 25233924184) (lf 25233924184))) (node (node (lf 14563860617) (lf 1053928081825628188) (lf 14563860617) (lf 14563860617)) (node (lf 140200551833759) (lf 1144034160575987770) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245066907) (lf 7453367388276404027404) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 2617548835) (lf 963880277192015912) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 9150639012831959007304) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219142) (lf 7453277321781414592534) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424597))) (node (node (node (lf 11074183301) (lf 819740897712504843) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1144019866924613684) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 8781280757807751200776) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 7453376409769309945894) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3288473609) (lf 981890277923356683) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 9150503894947532996662) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 7305793433487435923464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3187075)) (node (node (lf 50031738740763) (lf 1080949679992553500) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 9371864829330008408128) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418591) (lf 8781325800401094754324) (lf 69825364418591) (lf 69825364418591)) (lf 3522861)) (node (node (lf 29140078338083) (lf 1080992560946429992) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486466154191170060422) (lf 9371954907919625748556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175128805) (lf 7231871359099246788634) (lf 16175128805) (lf 16175128805)) (lf 3244383))) (node (node (node (lf 9740205152083120300038) (lf 94567328546860) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12819226795) (lf 963886874261880884) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 828744803935240200) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 8781650071668893925418) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 1008923973604081750) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 9372062982216054931510) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769417) (lf 6124985642184786214924) (lf 66526963769417) (lf 66526963769417)) (lf 3326217)) (node (node (lf 86322065875085) (lf 864785690750451752) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 9371972915721065496640) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161194654) (lf 7453340371076686266388) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3277119)) (node (node (lf 88859811084653856798556166) (lf 1008900880973905964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 8634058128869695373398) (lf 13490512069) (lf 13490512069)) (node (lf 61030076801099) (lf 8191210137324945391642) (lf 61030076801099) (lf 61030076801099)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 8412580083304722071596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270277) (lf 8634085150467459645526) (lf 14564270277) (lf 14564270277)) (node (lf 1630363545429098538) (lf 8191264180520473935898) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 352267) (lf 1008900880973791243) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1117009263874179124) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 8781325793804024987656) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 7453340386469849055280) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1008926169741606923) (lf 14161240211) (lf 14161240211)) (node (lf 483381) (lf 981890277923356730) (lf 483381) (lf 483381)) (node (lf 119311441764553) (lf 7231790286609372577804) (lf 119311441764553) (lf 119311441764553)) (lf 3326221)) (node (node (lf 4228112411) (lf 105557411659816) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 8043699260418551283784) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338137) (lf 6125012669280108625942) (lf 6510338137) (lf 6510338137)) (lf 3457347))) (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1026920777309929524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478226456714) (lf 8855464095949909688410) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1974445) (lf 909828290805055524) (lf 1974445) (lf 1974445))) (node (node (lf 7527046286980976582794) (lf 123151745187851) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080961229026328720) (lf 1144037459110920244) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531272257522401300) (lf 7231871349203642138632) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130743) (lf 909835988728627270) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 819740897712701468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576148511) (lf 1008922871206674490) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711885001) (lf 828753600296828940) (lf 16711885001) (lf 16711885001)) (lf 3293463)) (node (node (lf 1286289) (lf 131948912001064) (lf 1286289) (lf 1286289)) (node (lf 117111747289221) (lf 8412697192288196706376) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848542244) (lf 7453232285785140805654) (lf 195719848542244) (lf 195719848542244)) (lf 3342667))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 3288702989) (lf 900825483422728244) (lf 3288702989) (lf 3288702989)) (node (lf 778319) (lf 9372063005305799114848) (lf 778319) (lf 778319)) (node (lf 110621361574202983892762670) (lf 891813892429758502) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302663) (lf 123151745237003) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 7896071254737473241142) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 855785093397463048) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 8781623064364780814404) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416360585) (lf 8855256896282189807644) (lf 12416360585) (lf 12416360585)) (node (lf 9371810785588483047582) (lf 7822320312737077985344) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 120410617757850) (lf 8781623033578455236620) (lf 120410617757850) (lf 120410617757850)) (lf 3457321)) (node (node (lf 11476967587) (lf 1008918473160097832) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 8265105227498765598796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 7453340372176197894166) (lf 16040911047) (lf 16040911047)) (lf 3424599))) (node (node (node (lf 319495) (lf 1144000075715018763) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1008916274136809524) (lf 3154468903) (lf 3154468903)) (node (lf 6510190665) (lf 6493920521460625080328) (lf 6510190665) (lf 6510190665)) (node (lf 202317723713584) (lf 855785095679164458) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879456909) (lf 1144019866924613643) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 9150548930943806783542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 7453376393276635529224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293443)) (node (node (lf 8043492070650799079562) (lf 7822284264148849655836) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644359235) (lf 9150539929242110165056) (lf 6644359235) (lf 6644359235)) (node (lf 140202833862875) (lf 7453178241490100633620) (lf 140202833862875) (lf 140202833862875)) (lf 3375413)) (node (node (lf 94569074278532) (lf 864785690750517292) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964805) (lf 8265105231896812109908) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711999689) (lf 7231889373497756303386) (lf 16711999689) (lf 16711999689)) (lf 3490145)))) (node (node (node (node (lf 548871) (lf 3211631) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 7896107278036934131756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8486529212276024311894) (lf 1663051) (lf 1663051)) (node (lf 15772442827) (lf 7453232293481722200100) (lf 15772442827) (lf 15772442827))) (node (node (lf 1400971) (lf 100064886702132) (lf 1400971) (lf 1400971)) (node (lf 62125695672361) (lf 1053959967663112244) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 6493947543058389352456) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7969876242132420296752) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 1117015860944044043) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 532525) (lf 1053947873035026490) (lf 532525) (lf 532525)) (node (lf 15101272279) (lf 8191020978444014092300) (lf 15101272279) (lf 15101272279)) (lf 3260687)) (node (node (lf 6375858207) (lf 117653515960360) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150469) (lf 8265096218100487585864) (lf 55530505150469) (lf 55530505150469)) (node (lf 6913040483) (lf 7453178242589612261398) (lf 6913040483) (lf 6913040483)) (lf 3342661))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 96218878664867) (lf 109955995090996) (lf 96218878664867) (lf 96218878664867)) (node (lf 5167996997) (lf 9371999951612480929882) (lf 5167996997) (lf 5167996997)) (node (lf 1957999) (lf 7453376408669798318116) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 128649974415371) (lf 647185) (lf 647185)) (node (lf 3691421747) (lf 1080990361923141684) (lf 3691421747) (lf 3691421747)) (node (lf 118761551708356) (lf 6494019600652427411464) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577781975) (lf 7305793463174249873470) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237141) (lf 918820090991247388) (lf 1237141) (lf 1237141)) (node (lf 96114251527134608856825886) (lf 1053959967663112250) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 50033349713947) (lf 7453250294686092181516) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 15100780689) (lf 954868679756480552) (lf 15100780689) (lf 15100780689)) (node (lf 8412634141899923931268) (lf 9371927884122838220872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876165) (lf 7231889371298733047830) (lf 1876165) (lf 1876165)) (lf 3178833))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 981890277923356724) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 5534653800828964536328) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485287) (lf 1071957877524906022) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695903) (lf 128652189450298) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 8633941017687197483062) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110881991) (lf 999900281473581064) (lf 122610110881991) (lf 122610110881991)) (lf 140204310257855)) (node (node (lf 1777849) (lf 954848888547131420) (lf 1777849) (lf 1777849)) (node (lf 175926223028272) (lf 8855337980866691924032) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701911) (lf 6272568606372032331796) (lf 69825498701911) (lf 69825498701911)) (lf 3244331)) (node (node (lf 12013854883) (lf 1008923970718318632) (lf 12013854883) (lf 12013854883)) (node (lf 118211393167559) (lf 9371909871923351961676) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 8781623039076013375510) (lf 15503777959) (lf 15503777959)) (lf 3342681))) (node (node (node (lf 1368199) (lf 100059182333963) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 954875276826345524) (lf 7449468967) (lf 7449468967)) (node (lf 6510157841) (lf 7453151213295266594824) (lf 6510157841) (lf 6510157841)) (node (lf 974947) (lf 8191210146121038413866) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 1053952273296474184) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 8855446061760190873654) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882133) (lf 8191264170624869285896) (lf 66526426882133) (lf 66526426882133)) (lf 3547567)) (node (node (lf 1286173) (lf 8855301932278463594524) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8412697187890150195264) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 828753600833699860) (lf 122610245099727) (lf 122610245099727)) (lf 3359031)) (node (node (lf 1026915284114751620) (lf 1026915279751774252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 8855464092651374805076) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081609) (lf 7231916395095520575514) (lf 16712081609) (lf 16712081609)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 8412724198492798189612) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 9150639020528540401750) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 7453250307880231714852) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 80999653353768227677749252) (lf 105557411659783) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 1008926169741606964) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 8781343808202534502408) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 8191264192615101841456) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295408773) (lf 1144042957541720170) (lf 14295408773) (lf 14295408773)) (node (lf 368669) (lf 918844280247222330) (lf 368669) (lf 368669)) (node (lf 136904298930389) (lf 6493929530858903093260) (lf 136904298930389) (lf 136904298930389)) (lf 3195157)) (node (node (lf 1826975) (lf 131948911951912) (lf 1826975) (lf 1826975)) (node (lf 117111478853827) (lf 8043744296414825070664) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913024035) (lf 6493992586751244533782) (lf 6913024035) (lf 6913024035)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 119852807700532) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13758980293) (lf 9150612004428334268512) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574823) (lf 7969759143044550311974) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187979) (lf 136348770959412) (lf 1187979) (lf 1187979)) (node (lf 3691405331) (lf 918834384642457654) (lf 3691405331) (lf 3691405331)) (node (lf 1761367) (lf 7969759126551875895304) (lf 1761367) (lf 1761367)) (node (lf 206716307161176) (lf 7969885257028256448574) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1515671) (lf 1008892084880834588) (lf 1515671) (lf 1515671)) (node (lf 140200686117039) (lf 1053962166686400570) (lf 140200686117039) (lf 140200686117039)) (node (lf 1558295504352788506) (lf 8781442889593360089100) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407)) (node (node (lf 1843393) (lf 1144019866924613672) (lf 1843393) (lf 1843393)) (node (lf 1630279) (lf 9371954905720602493000) (lf 1630279) (lf 1630279)) (node (lf 61029808365607) (lf 828759098526138390) (lf 61029808365607) (lf 61029808365607)) (lf 3342673))) (node (node (node (lf 10000375941) (lf 85770967089180) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 1053947873035026484) (lf 11879686285) (lf 11879686285)) (node (lf 13893198023) (lf 6493884492663606050824) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762366017742) (lf 8781505954281794551846) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1140957193) (lf 954868679756480523) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 7896125297933001785398) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 7453340364479616499720) (lf 135804653068487) (lf 135804653068487)) (lf 140204243140798)) (node (node (lf 32437673631771) (lf 1026906483658801180) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526449) (lf 8412634137495366893632) (lf 12953526449) (lf 12953526449)) (node (lf 69825364451415) (lf 7453160227091591118868) (lf 69825364451415) (lf 69825364451415)) (lf 3375405)) (node (node (lf 8338730055520019054755) (lf 1053968763756265512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 9371927886321861476428) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 7453223280784909303834) (lf 131407143297191) (lf 131407143297191)) (lf 3473755))) (node (node (node (lf 9740205138888510980100) (lf 126453166161960) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 1035940071326974004) (lf 12819243183) (lf 12819243183)) (node (lf 12396716473472877395984) (lf 6124994647185017716744) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 811059) (lf 7969903260431649685546) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 1008922871206674443) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261814) (lf 9371981917422762115126) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332425) (lf 5534689831825006821388) (lf 53332287332425) (lf 53332287332425)) (lf 3227913)) (node (node (lf 1946329101) (lf 8265096193911231774748) (lf 1946329101) (lf 1946329101)) (node (lf 14161600707) (lf 9150593972437638709312) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 7453277320681902964756) (lf 140202699579599) (lf 140202699579599)) (lf 3391803)) (node (node (lf 56628540137507) (lf 9371765739143089799212) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973286921) (lf 9372062998708729348180) (lf 5973286921) (lf 5973286921)) (node (lf 136355549855944) (lf 909828290133966874) (lf 136355549855944) (lf 136355549855944)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 1333091880732491784) (lf 9371981911925203976236) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129207314800843) (lf 8634085152666482901082) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925325) (lf 7969786163542802956324) (lf 1925325) (lf 1925325))) (node (node (lf 112711552868493) (lf 112155286732811) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 1026943867054456884) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 7453223270889304653832) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 972881985465417790) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856606773254) (lf 774704901304713244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956091) (lf 1008918473160097850) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885013) (lf 6493947545257412608012) (lf 16711885013) (lf 16711885013)) (lf 3162391)) (node (node (lf 12819095703) (lf 1035927976698888232) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 8855401035659521736776) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 6494001593950499291158) (lf 15504007331) (lf 15504007331)) (lf 3162443))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 128649974464564) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 9150639026026098540640) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030076833839) (lf 7453277330577507614758) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695889) (lf 1008906381418037302) (lf 1695889) (lf 1695889)) (node (lf 3557072917) (lf 1026920777309962294) (lf 3557072917) (lf 3557072917)) (node (lf 65426915254343) (lf 7305703361494888349704) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130777) (lf 8191327250706466537534) (lf 16712130777) (lf 16712130777))) (node (node (lf 14564139159) (lf 1080949679992504348) (lf 14564139159) (lf 14564139159)) (node (lf 864796144030826654) (lf 1144037459110920250) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245001371) (lf 7453376395475658784780) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 2885984291) (lf 981894675969933352) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 9371999941716876279880) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 7969786155846221561878) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473749))) (node (node (node (lf 13221666949) (lf 85770967138332) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 918844280247222324) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 5534689829625983565832) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 7969903258232626429990) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 139273) (lf 1008911876090232843) (lf 139273) (lf 139273)) (node (lf 135802102669479) (lf 9371864823832450269238) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 7453367386077380771848) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)) (node (node (lf 85231410240267290920763402) (lf 1116978477548388380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 7896161332227578953792) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424664186958) (lf 6125012668180596998164) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3178801)) (node (node (lf 29140078370853) (lf 1144042956669141032) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093574) (lf 8855464088253328293964) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16711999717) (lf 7305658335394219212826) (lf 16711999717) (lf 16711999717)) (lf 3277151))) (node (node (node (lf 13490004101) (lf 94561892663307) (lf 13490004101) (lf 13490004101)) (node (lf 16040452267) (lf 1008922871206674484) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 7231799291609604079624) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 855785096081817648) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 1053959969877868630) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 900825483422728250) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210438565960) (lf 6272559594774731063308) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3178765)) (node (node (lf 10537312397) (lf 900814488306286632) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 9371981922920320254016) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 7453367392674450538516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309887)) (node (node (lf 88859811120685952419553286) (lf 1080958476085575724) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 110514274869385) (lf 8855419057754612645974) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076801067) (lf 7453367395972985421850) (lf 61030076801067) (lf 61030076801067)) (lf 3539303))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 8855301941074556616748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 8855446079352376918102) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545428901930) (lf 8781559990880253329434) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 614411) (lf 1026915279751708683) (lf 614411) (lf 614411)) (node (lf 26941189365801) (lf 1008923970718318644) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 6051225685288554807304) (lf 14430150867) (lf 14430150867)) (node (lf 135255098540210) (lf 8191210149419573297200) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1220629) (lf 1026940568519524363) (lf 1220629) (lf 1220629)) (node (lf 483373) (lf 1008911876090232890) (lf 483373) (lf 483373)) (node (lf 136903762043093) (lf 7305577262904345001996) (lf 136903762043093) (lf 136903762043093)) (lf 3162383)) (node (node (lf 6375596059) (lf 109955995041832) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 8265060189303468556360) (lf 55530505183301) (lf 55530505183301)) (node (lf 193520556818520) (lf 6272586621870053474326) (lf 193520556818520) (lf 193520556818520)) (lf 3178821))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 1080963973643681844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 9371972930014716657754) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1876173) (lf 1071957877390688292) (lf 1876173) (lf 1876173))) (node (node (lf 139275) (lf 125351036878859) (lf 139275) (lf 139275)) (node (lf 1080969475564880016) (lf 1035953265466703924) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311307530437) (lf 7305658325498614562824) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783975) (lf 999907981276201030) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 85765799706652) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 1008923970718318650) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150593986187843240136) (lf 7453232280287582666764) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3326231)) (node (node (lf 1581213) (lf 139646432919592) (lf 1581213) (lf 1581213)) (node (lf 125908377182341) (lf 8634058121173113978952) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 7969741119849947774998) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375437))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 11068262641749675245580) (lf 918839882200645684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 909391) (lf 9150666053121420951658) (lf 909391) (lf 909391)) (node (lf 140203907735787) (lf 909828290939273254) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433735) (lf 125351036928011) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 8265006136212335362102) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 882806691161735176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640414) (lf 8781560015069509140550) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14563844233) (lf 864776894657544220) (lf 14563844233) (lf 14563844233)) (node (lf 1144019320927797406) (lf 7896107289032050409536) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1826911) (lf 5682272796012252938260) (lf 1826911) (lf 1826911)) (lf 3522857)) (node (node (lf 12013838499) (lf 1026932871938015272) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 8412679180088710447180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 7969849206241004863510) (lf 16040911015) (lf 16040911015)) (lf 3490135))) (node (node (node (lf 581639) (lf 94560953106443) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 1026930672914726964) (lf 4228243499) (lf 4228243499)) (node (lf 7583932489) (lf 828743704423596040) (lf 7583932489) (lf 7583932489)) (node (lf 1974511) (lf 909828291207708714) (lf 1974511) (lf 1974511))) (node (node (lf 1187977) (lf 954873077803057163) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925142) (lf 9371909859828724056118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 981871590655615114) (lf 8265006121918684200988) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5570650179) (lf 8265105220901695832128) (lf 5570650179) (lf 5570650179)) (node (lf 140202833862871) (lf 7969687075554907602964) (lf 140202833862871) (lf 140202833862871)) (lf 3391797)) (node (node (lf 125355869642914) (lf 918828887084269612) (lf 125355869642914) (lf 125355869642914)) (node (lf 40136939708425) (lf 9150548947436481200212) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081637) (lf 7453250302382673575962) (lf 16712081637) (lf 16712081637)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3244399) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 9371846803936382615596) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 8855464093750886432854) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 7969741127546529169444) (lf 15772246187) (lf 15772246187))) (node (node (lf 1663115) (lf 9060171828) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 1080981565829988404) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 7231817306008113594376) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 7453376415266868084784) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645083369476) (lf 1117015862219309152) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 532509) (lf 1080969471201902650) (lf 532509) (lf 532509)) (node (lf 14564384969) (lf 8781316788803793485836) (lf 14564384969) (lf 14564384969)) (lf 3293455)) (node (node (lf 1302683) (lf 123151745187880) (lf 1302683) (lf 1302683)) (node (lf 55531042021381) (lf 8855392028460266979400) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 8191048005539336503318) (lf 7181475939) (lf 7181475939)) (lf 3162439))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 112155286782004) (lf 129204361732267) (lf 129204361732267)) (node (lf 5167996941) (lf 9150666044325327929434) (lf 5167996941) (lf 5167996941)) (node (lf 62129856929895) (lf 8781559996377811468324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253963) (lf 131948911951883) (lf 253963) (lf 253963)) (node (lf 3557187619) (lf 1144040757645852724) (lf 3557187619) (lf 3557187619)) (node (lf 118761551708308) (lf 828755799051681800) (lf 118761551708308) (lf 118761551708308)) (node (lf 16577781943) (lf 7453367415764194721854) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659209) (lf 954848888547082268) (lf 10134659209) (lf 10134659209)) (node (lf 96114251527134608588390430) (lf 1117010363385823290) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1558297154224275530) (lf 828759097855049740) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277083)) (node (node (lf 15101075613) (lf 1008911876090232872) (lf 15101075613) (lf 15101075613)) (node (lf 8412670170696942895236) (lf 8412724213885960978504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876133) (lf 7453250300183650320406) (lf 1876133) (lf 1876133)) (lf 3211601))) (node (node (node (lf 10000343173) (lf 9060024331) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 1008911876090232884) (lf 11611234445) (lf 11611234445)) (node (lf 6375989319) (lf 5682227753418909384712) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 7305766428382346068006) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695919) (lf 131948912001035) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 8855301946572114755638) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415303) (lf 1071957875511640072) (lf 135804250415303) (lf 135804250415303)) (lf 140203773386943)) (node (node (lf 14564139145) (lf 963856087936090140) (lf 14564139145) (lf 14564139145)) (node (lf 106115691389105) (lf 9150485886046581620800) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690001951) (lf 6493929535256949604372) (lf 53332690001951) (lf 53332690001951)) (lf 3260715)) (node (node (lf 15235080355) (lf 1026943867054456872) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 8265123241897275113548) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 6125057707475405668378) (lf 131407143526599) (lf 131407143526599)) (lf 3359067))) (node (node (node (lf 1630343) (lf 112155286634507) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 963882476215304244) (lf 7449600047) (lf 7449600047)) (node (lf 12396644405983100600336) (lf 8781316786604770230280) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 974931) (lf 7453367404769078444074) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 1026932871938015243) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 9150593966940080570422) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348809) (lf 8781559980984648679432) (lf 53332287348809) (lf 53332287348809)) (lf 3383707)) (node (node (lf 15944730714125) (lf 7822320292945868685340) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 8412724209487914467392) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612375) (lf 7453232284685629177876) (lf 140202699612375) (lf 140202699612375)) (lf 3408183)) (node (node (lf 125355869642884) (lf 1080958476085526572) (lf 125355869642884) (lf 125355869642884)) (node (lf 5973286981) (lf 9371972926716181774420) (lf 5973286981) (lf 5973286981)) (node (lf 136355549855972) (lf 7453277323980437848090) (lf 136355549855972) (lf 136355549855972)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3342703) (lf 548883) (lf 548883)) (node (lf 1333091880732508196) (lf 8855446056262632734764) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291233317385855918090) (lf 9371999949413457674326) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071985919098699946) (lf 828759099465662500) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81000833945388945089052676) (lf 105562176487476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 1026940568519524404) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1744981) (lf 828752500516749320) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 8781560002974881234992) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848892909928580) (lf 85765396955164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 963880277192015930) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 7453160222693544607756) (lf 15101272277) (lf 15101272277)) (lf 3227925)) (node (node (lf 10671579287) (lf 139646432870440) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 8265105225299742343240) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 828752501456273430) (lf 15504023779) (lf 15504023779)) (lf 3293511))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 123151745237044) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 9371972933313251541088) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897103) (lf 8781415882289246978086) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187975) (lf 139646432870411) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 963870381587251254) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587207) (lf 828759097586614280) (lf 48934106587207) (lf 48934106587207)) (node (lf 25233924214) (lf 8191246185913173721150) (lf 25233924214) (lf 25233924214))) (node (node (lf 1777815) (lf 1026906483658752028) (lf 1777815) (lf 1777815)) (node (lf 140200686117023) (lf 1080983764853276730) (lf 140200686117023) (lf 140200686117023)) (node (lf 12765570287405265141786) (lf 909828289194442764) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211559)) (node (node (lf 1008911880251736208) (lf 918844280247222312) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 43435608825923) (lf 8634112164368642523208) (lf 43435608825923) (lf 43435608825923)) (node (lf 65428391780423) (lf 7231916392896497319958) (lf 65428391780423) (lf 65428391780423)) (lf 3375445))) (node (node (node (lf 11074117765) (lf 85765396856843) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 1080969471201902644) (lf 11611185293) (lf 11611185293)) (node (lf 14966972619) (lf 7453115184498247565320) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762366017710) (lf 7453367402570055188518) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3288473613) (lf 954868683447631936) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 8265060179407863906358) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 7969849198544423469064) (lf 122609976533143) (lf 122609976533143)) (lf 1148553160883421374)) (node (node (lf 50029725442067) (lf 1035913683047759900) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115624272048) (lf 8486421113790339317824) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825364451407) (lf 7969669061156398088212) (lf 69825364451407) (lf 69825364451407)) (lf 3391789)) (node (node (lf 1351717) (lf 1080990361923141672) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 8486511192379956658252) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 6494001596149522546714) (lf 135805189808295) (lf 135805189808295)) (lf 3490139))) (node (node (node (lf 79791760605864921497911300) (lf 128652189450280) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 1080976068271767604) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 6272568599774962565128) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 8191264189316566958122) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1008922874092453972) (lf 10134659219) (lf 10134659219)) (node (lf 4228341787) (lf 8855491097756464660534) (lf 4228341787) (lf 4228341787)) (node (lf 66526963769429) (lf 5682263784414951669772) (lf 66526963769429) (lf 66526963769429)) (lf 3260681)) (node (node (lf 10537361557) (lf 94561490010152) (lf 10537361557) (lf 10537361557)) (node (lf 15235342531) (lf 9371954901322555981888) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161194702) (lf 891813891221798932) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211583)) (node (node (lf 56628540203047) (lf 864785690750566444) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101460469257547055112) (lf 8265123247394833252438) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136355549839560) (lf 972878684917268506) (lf 136355549839560) (lf 136355549839560)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 100059450884148) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 8855446081551400173658) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925293) (lf 855785095276511268) (lf 1925293) (lf 1925293))) (node (node (lf 6346382602072256233604) (lf 116553870114827) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 1035951066443415604) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531272257522516036) (lf 7969732104954111623176) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114800375) (lf 1071961177267748926) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256777031044682629126) (lf 774704901707366428) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956087) (lf 1080976068271767610) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904298930377) (lf 7453178237092054122508) (lf 136904298930377) (lf 136904298930377)) (lf 3211543)) (node (node (lf 14966841503) (lf 1144014369366392872) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 9150548940839411433544) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442819) (lf 828753600967917590) (lf 15772442819) (lf 15772442819)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 131948912001076) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9371999954911015813216) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 7969786164642314584102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302667) (lf 1053942377691824182) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 1035927976698921014) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 7453277314084833198088) (lf 48934106488855) (lf 48934106488855)) (node (lf 16711884985) (lf 8781650082664010203198) (lf 16711884985) (lf 16711884985))) (node (node (lf 1220745) (lf 1116978477548339228) (lf 1220745) (lf 1220745)) (node (lf 1144019871287656622) (lf 1144039658134208570) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 122060489244874) (lf 7969885229540465754124) (lf 122060489244874) (lf 122060489244874)) (lf 3326247)) (node (node (lf 2886000675) (lf 1026930672914726952) (lf 2886000675) (lf 2886000675)) (node (lf 47834057990211) (lf 9372062992111659581512) (lf 47834057990211) (lf 47834057990211)) (node (lf 13208400238163494748198) (lf 8191147084731138834454) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490133))) (node (node (node (lf 13221798021) (lf 85771235573788) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 954873077803057204) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 5682263782215928414216) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 8191264187117543702566) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 401425) (lf 1008911878976176192) (lf 401425) (lf 401425)) (node (lf 105015642841255) (lf 8855392018564662329398) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 7969876220142187741192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227907)) (node (node (lf 85232590831888008332066826) (lf 1144000075715264540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570601027) (lf 8265096213702441074752) (lf 5570601027) (lf 5570601027)) (node (lf 105784551419033653416149022) (lf 6272586620770541846548) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211569)) (node (node (lf 55528357437477) (lf 1144046255204073512) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 8855473095452583051340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023753) (lf 7453232287984164061210) (lf 15504023753) (lf 15504023753)) (lf 3318163))) (node (node (node (lf 900799099506311300) (lf 94567328596012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 1026937269984591924) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 7305586267904576503816) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 891813893100847152) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 1117010363385823243) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 918839882200645690) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601495457864) (lf 6493920523659648335884) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3195149)) (node (node (lf 86321998758028) (lf 1008900880973791272) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734412128323) (lf 8855491103254022799424) (lf 46734412128323) (lf 46734412128323)) (node (lf 9371954918370892693662) (lf 7969903248337021779988) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3350935)) (node (node (lf 88859811120685952352403462) (lf 1144008871808286764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270279) (lf 9150566962934502342742) (lf 14564270279) (lf 14564270279)) (node (lf 61030076604459) (lf 8781532969282489057306) (lf 61030076604459) (lf 61030076604459)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p27361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x332a814ce47204f0b1c6e0502583123d3a3d2c77f0f49408e41d8728a04303bc08e501f8cd20a927f3c1e11dbd1c1e0598fe70e0d403e036900ea03b0644068501b80660ec280cc3d109c13e667cc822aa02f01a4028807ea02b116c2ec4fdd8bc601fa386c70d01653f260328fc89ef73dec04c4fc384ee3f0a38cc8130e311c2e03080b300c21c2c41587211fba0472809c3eb2023198c23846e988921ba2807c5c7040d40360428f8ea0171e3c37846e980c2021c3748fe8a01301841098072a00f208c3fb4fdf86c23f7a5fdcc2d183a15345fd500584ca3d0a3cfc83d0f3d400e046827101a110960478424a0030184059870710761bc403b800703dd277e03089de9ed302cc7b4811e93bf01d400483c48853023c21449d793ae276c31d89de9fff01b413980d09ffb0fc42374ff5830a020c7fa4ffb800e01ca7fcc0eb01a13fde1638f4e9feb03cc1638f8e9fe702f41534027804e10a27f8c03901313fbe1a5832c9fdb3e443a64fe9888201841b08fe89fd701847f4c3eb078d3f8e7f180b29fcf20ec3d68470804f009c0684fe581c603427f1c70b1f2201da7f0c2511ec91c4638880b29fbf17fc20c4fdd858208127edcf910f613f6638380b283df07bc0fd4823907e208c33c4999863a26627ebc82b0e423eca7eac061042200f40394fd385fa0caa7e8cf910ec13f3e79e807a9f9b0dac1eb432f830202e406586c50c860cbc3308349054d3d3e0308f6f0fbe1cf40fc8015000e3d3a7b7c0610df21c947b7477b90261dea7e5c23705413f260798183010a0bf4163815d1f663f1e7b5872c9eaf0d6c221801b01663d5c36e4fc58fbe1d423c5c82b0f151e663bf87989f8719a41534fc18efa3efe3ef87309f7b0c144a44f7b9ef602ca7ddc1c503c93ee638480b29ebf070c7af4fb780c2035404a80751f6b3e443804fb381e60472549ca93060a2cc254dc30515353cd60368f34844b02141124fb186160c0c51e4faf85160a345bf4a55947a0c0c52a4b0d860a0c2c5864775907e1dd2596c8130e9d2a36596830515193eb63da877f0e093eae3a887df0e053ea607282510541256618289589f4f022407282511f091b9e37387b49f4b09cc1024745903e1d1279ac2731e693c3e78785868fa320fc3e84fa39ed61d32782c5871e1e1ae2418c83310611c3e38780b28f7320fc3dc47498e923c1414a4f83837e3e0c7a14fa18d2a15343654f9f83320d1a79dc0e31e751c5638a883d0de53de60708f789f3b0c1448f4f9b844e3e660598f570e953e5e41d87489f2b06fc2dc81fe9f2720ac39c4f9190561bd27c5c06504263e2a7c7c06301663da40924f8d819a0d1a7c5c03b00e51bfe41e86fe9f133cfc14b4f878e0e1d24059815b04553d1e33c8f470fd13e1602b809e9ee3021403281bf1ee23e0e1138f818e6e3dfe41e874a9efb01947b84f7b8e0e20ec37e4f798112013404f4f67809a013c0bf46e98f321b9e05986e90e211b6e39a873d0db61b9c37887971ecd3dde38580b29ecf3d9c03b4f7586b602cc1e3870b0f2720ac3c94f738e6a3dc60df81fa9edf01cc002811c85330a640594f6d812a0a5437f883d0ebd1b8e37180b29ed720ac3904f698e4220ac38546e38dc61c3214cc70f05321d8e37387629ecf00241e34f6580ae079279dc08902fa3cea7b1c83b0e393d860398f3d81663cf43784f5f84fe01b416b82049ebb204c39746e38dc61c8c08e4f4b9e961cd27adc18302393d6641d87348e5720f4395478f90761e3a7abc83d0e113d561a9834282cf022c0b34f5381720a827a8c72310261cea7a7c11d00e63d3638e8f4b90761bc27a4c83d0e293d1e42188209df3023c77c4f458dce1cf2400c83f100107be39e80b30dce1c3a0f3c1e7004207ba7a1c1bf03f13d0614a8f3f81661d7479ec83b0e0d3cee02a809e9e73064c1a34f3780da09fc79ac1c30409207642486650dd71bac40e4f3384ea03ac1524f31804600cc0f2416b811605aa1a0c68b0d6d0cfe1a080cb067d3cbe06683429e5b1ac41768129056e0b9a3b9c39b09591bb637687729e57141c3604841839a073c34346ef8dde21023b3c83f0ecd1bbe377882d0d713ca635282ef0d813c9e34586b89e4b0a4c3324f23839200d2790c58708f21f8c3dd84a09e3f1a5c365476d90861db278ec4870a123c6e08984ae93db0c2c4f64f19855a07cc16647bb90661eea78bc69f0da51f3e42187ce9e2b1f3c421882c9e27131c3db87c190861f02788c27b04613c3e41888330fc53c3634b831f05993c2e2758f0988f2127a2bdc3730af53c1e047845506e610a2782c83b0eb9000600480050002110c1f484bf078a047c781c7951e03204c3914eff87b23bf62e085c90d0d032606180c9006907260e381c90d0d137635684dd00de11541ec4efb80de11541eb4ef988ae10a277bc45f01a13bd633d868109bd3bce0ca85789de3110423947d990761f62777c69f0d813bb61538eeb819606da774c069080e01fa773c0eb06aa0a9a772c2770cb915ee04784550841138e271867d09b915de2bd80cd0aed3b8e0e582309dc310443034edf8d6e169476ec82f0fd720fc3f54edb882214d276cc84310813b5e08281649dab1a4435c4ed392da0c245874ed18916123401a4ecf8a923b36240852e968f2d1c27884f316912d1e5a384fb16cd3b2e233846b17b1) (q (ReplayFast.packedGroup 6 0x70642181c08fff210c3ff47f590861fd23bfc77f102d1f863bf87e08f9b1dfc3e647b58efe1ed23c6c77f0f191f7e3ef88148fbb204c3ee47cb90261f2a36ec83d0db91e2641e87888cf320a433c4785904e19e2399c8250cf11b96410867886d31e141b441c18e66070200dc6e500351b86370801a8dbf1b7c00d46dd8dba006a36cc6d900350cae17e818504ce0caa7b9c06520093d6e07980631eb53d960368fa49e571a8c7954f11811a3c4277dc05f1dd11086047842081470224051420580da0812211c08f0845109e0478426841b01b4106420980da0822103c06d040d082e036820a846b023411a4231811a08c2119c08d04653b8e0468ee287b301bc1ec412b80d604aa050c0890141027e044809e814b0224052407f80d201fa76bc08b1dad0596045816482c7022c0b14169811605a21edc06f07b50f7603783dc87af01bc1eb473d86e63bea059c0b30e7a397a3a4c749044d397e09a8e9a8deb1d3441586f50ef12cb6636816f18ad08a60428d271ade08f4078816f04522cb40ae473d81661cf409a8e808e7b02cc39e8751826a399a39ec08504c21cf40598751037e04d40968e5f10561d3411582fd1be9397e37a8ccb1af21de606d8f8a8eef189c0f4475181661d2e09a8e468e7b04cc0594735810a0bf411587510fbe1c0c396800501291cb6042818505fa3f040ae41398272391a059c0b30e5a1cc60a48e9a8e5b1cb46f78e3d1cc636ec04182fd04d606fc39e472d8e5a1cc439c871d037e02141308189058e1d2c68f823d044e1cd43a6472f8e5e1d2e0df808504c20bf439ec22b0e9a1c8641587210aa51cc61308e331bbe36946938085030a0bf4079823d04521d443ef873102ba05bc09f8d6e8e5b118c39687398292399a396c72d0e5d1cd64158df500ca1c8481081451ac91cbe0a48df48e5b06fc042826105fa08ac3a6882b0e42154c38ec1491b81154e0c28065058e3eca231cddf1b4a018c0c28e3305fa0384130855302da1cf4231874c8aa736940798063030a0bf4042815d0e5a118e41587211f66052481440b388c602cc7288e851bf239ac66a8dc51d36154c38e87088e53020c378883b0e520be40ae471d81e6060c06d81bf0106084c12f806500763e2c378883b0db21c7439a8f870036047c0fd843f06b20f0425a8eb300de0f7e032872f07be1bc42d9883b1ee51cbe039807b007e0f847e68eae8aa703cc0c180db037e020c12f8553044e1d3441586f51f161c260a08d7a8aa7038c06d8083011208dc11c8f3b1c5235ec02b8f8b013e1bc40b6883b0e52057a059c4630e7238f47198ca91bbe369404282fd030a03cc397816102ba05b429480db00c2021413080e30e7a1d343a5882b107a1c8438487770aa602cc72f843f032a047c25a85810d863fba2a9c0db00c209842a9473d810a02241158229037a08dc7c28e0c8aa71d343a5882b107a1c843848553023d1cbe17e808504c21cbc409874f045608a40dc81bd046e3d947064723830a036c03082fd010a09847d9871d0e461c8441d881310561bc439e874f0ef208a41458fd28e7b01840428f6f0fbe1d447fd822a8e7309ac39c9029058e36346dd8c811b5e020c17e81bf04561d3441586f501b6050439e4f43810605b40be815d01e2355239ecf8b1aa91ce61358739192237bc6c680db0426409239cc26b00ca020c0c2873d05fa06fc115874d0e961d44415883d0fbe1c8439c87090eee1cc47a18fd306623e0c7fa8fb31b753fd629486c3030a020c135806504260a4481a4f83830a020c0b0902f01e636ea39ec18504d63fd4731446388c61cf48148f831c7a38cc6548ddf1a4e098404282fd01b600e411e82290ea21f7c381809502de3f5e0a08d6e9f070b1c8168d8c8e7b118c7c184630e7a020c0c290311c7a38cc6548da51a4e098417e8061047a08a47eb874ca0630614041806504d640c465f8e631b7634c417e81bf01e6035401c822b0e9a1d2c415883d0dbe1c8439c8709003604940ff80b306b20f0425a85b3087e3a3c81bc06f07bd40c61358065030a020c294903105fa06fc115874d0e9620ac41e87210e721c243bb8f431fa60cc410982910d8640d664080b301e604942ab843f206712d467681950b0140c613581851feb36bc6598213206d154e2a980b28aaf09ac2ab85551fe9118e7288e851bf239ac66a8dc51a72019412f8083037e084c06d8183007208f4113874d0e9620ac41e86f50e121d7c03b80b308c60a5a39ed0330e7a3e0e6ef8c911bde347c6f3806504d6084c040823d1f051cf68198083030a40c40c2808304d61cf47318dbb05fa06fc07981611f832cb4115473d84d6061439e8349206a06140418cb319020bf47e980f31f82058239ec26b030a1cf481c90358426036c7a79034a07332cc17e8ab28e7b09ac0c2902f206a03cc39e8cb3206f036c7a7473d84d601940c2808305fa1cf281ac26b00ca020c6d78d1705fa3d0c11e8f81045140be13581850106084c1458cb319020bf4079902ea06740cc6ef82c71b1940ce0418185205a40c671e8e331b4a349c13082fd01e608f4817c16104522cb6596872ea05b020c032826b058e36ec6408daf1a2e084c06d82fd037e00e4115874d10561bd4039477d8fbe1df27dfc26b00ca06147e9902d1e851cf67a181611f7e1cf2816c73910561de2815ce810426) (ReplayFast.packedGroup 6 0x3eca41ec0db07ea20f27d9c1bf04ba35e4078877900761bc43798f971e92089c1158237013e05b43a54d6b8dea015c06d8351028204d40a68fb31e8a1be46b54fb381c6064c06d81bf00ca097404281f905823ebc37886f31f2e3d24113822b046e027c19e816d05063ecc0788fb780761d2a7d9cd551b02060c22387e69f5f036c6b5c77900f60fd46bf46f58e6e389439b80e301b606fc032825d010a050409a8faf0dea35ac6cd816d046e03c43bc803b0306027c37886d90fce008c02c8f631eb210fc715811f1efa0d6c25a85b3206e38b27d7c1bf04ba1bd411c8d6b01e21de401d8fab8de21bcc7cb8f491f4b1d2c11546f581b606fc12e8f6f044e1bd46b54f958d9e0d0a3a4c2830da118de1ad83c68037037c00d43c3819e0cf200dc7290c6e06fc032825d010a1d2462b823d1016089c2d9874d1f8a3dac38189db025a32040c180f3023e1c3c25a83c3087e339481b835906d6006c0228cdc93b7315c59689db18d91d2609f81491a6e08f40df825d010a089c3a48fc50e0635e469b830f13b7010404a46378c6e04fc0a08cca8c6f1ca405989db0c6e332a7c5c36b07f60eba31bcc6d047618da3afc7e70e1a1eb4780847308e213bc08f463786a203c40c981bf00ca0974042880b044e1d347bf8fc51ed63e4c3af81f9052e0b0409a814d190233ac0c1811f0e1e12ec31b8ced19de3e1e36782830689276e7c382371ef2069c02680e301463e2c30e862313b53e2e147861d13653e1e39481bf04ba089c3a68f6b029201340718d7901e204cc03f8dc10296100c0c1811f1d5212fc7524f8586920cf2148c09505221c027c1cf9100f53dee1fa807a9cb70f841fa83eb1cba396c25585b11ee30dac1d74f6f837a00f41724f6d808606f479ec0951dff3eac11347298e52349c11e80d7027232a401c8e47026a05040a68da51ade39740c180f302de025441087010e2e3dac08684eb023d3bb616082d91eb636921b8c37106de1a1a509c05704ae10ec0514843830e1f9a41fc0731e9a3d6a394c0e3016604e46548729042a383472383510282053472e8d6f00ae095c051843b0c46187472b84b31f5e127450947298e52391a41ec663088e11c2394c1391952036c39b8fd71c1a015c07181351b4a1ca40b68257013d1dee35487518ace1b42394c03b01e2060c39480728e6f036c12e803d047206f4172c2270e9a0a467c880728273052472340b3816604e417282911bde398c6988e85037e0d2c6ba826705fa0b04115874d1f2607e439ac13f028240aa1a5c16f05d50a4609c82910696084c397ce67029232ca1a5c1390522379c1728d2d1cd61ce4659834b1ccd1c8e79e877886971c8c1a5803901ae097c122883c8e4705bc198c1411ae10a4609c825f05ca02cc16081bf06620a4468f823d044e1d347c981f90426155e6fa814919210a460df825f0e461d343a78f930ef607e4109829102663352148c213037e0cac14582910266315c815873502822cb2198c139037e097c17280b3058208a41988df91a3e363411e872f044e32443a682131f263dca198c1bf04be1c8c3a6874f1efe3dac7c98f5d0ef607e410983310e623352198c213010a097c03282fd030a0cac19882910d863ee421f814919023e0c07981250a52155c81947238456089c17e823d1a710b9609c80b305ca0b047428def1d0204d473182fd04ce06fc115874d1ed63d6c6dd42e585ca04e405987231bce32cc06d821304be1d4439b474b860a042a39bce6b030a0b047a78dae8e4704e417280b3037e097c160872319aa084c7b987371e8a3dfc37c8227046e3cec3bc8d7a8e470b04391874b026a40aa3a5c1bf04be3dcc39b8f451efe1be4115822705fa08dc6488f3b0ef23592391c1bf04be1c8c1098c9119020bf4115874d1ed63d6a391c1bf04be3dcc39b8f451efe08ac17e8c911b1a036c0c48f6e85d703c439642e581660524099822985ca19fc17541399bbe39447198e3d05fa099c0c281390452118e0a08e46827339447198e3d01660b0409c8ca91bbe1c8c3a58da48273394471e813908c51c2e036870a865f114c197474984ba1d2239ac2670e6920f60408f6c907702047bd41ef80ca07ba419c06f1dfd20ae06f90128db7019c36d44dd89ba137a396c2670e5920a606e8ffc904f021c7ef482580ce3e52410c0811f6d207e0758eec902f01a47ee481588863faa409c0811fe1202e1328f7080ef018403b407380c201ca03cc06100f101d6030807480f7018403d415d810605720fcc06503f1026604080988137020404d4227810a089a0afc08302bd05860418160878f019c1e340958102025220ac08708290f1603383c48797019c1e543c980ce0f220ffc06503fd07ee03281fa83fb01940fe412580c6049208fc063023d048603181208247018c091411d80c60472209c0870825105e0438416812f020404b422b810a08aa20cc08708311fe641987f88f8b20cc3e2477190661dc23a1c8330e851fb641987ec8eaf20fc3ab46df90561b7a38bc82b0e2d1f9e41d8fd88db320ec36c479d9076202a3c1c83b0f391e063c187808ed71e0c3b5475b8f061d6a3a3c7830e8d1f963f387e48faf1f9c3eb47c78fce1f1a3dfc7e70f7d1eae3f387aa8f371f9c3cd4369903e0da2402c81f10091fee40f87fa8f53207c3d447ef903e1fba372c8430dc9))) (q (q (ReplayFast.packedGroup 6 0x1f9c36c811f1efa10fc1ac84b5077e16cc81b8eb29cbb0d2472e8dc51f7e0d548134e639f4e345a72ec2651e9e0b1c1aa8e9a9c1b08dc1288f6f1c51118e09c801b08c6155c0758e0c9cb70d3c19e4e0d8e3a1cb63968c8105b2332a398cf7f088e3ee216cc19d04ea0d3c16c833c8e3b04cc38e46f584ca06fc04280651eee3e4c37a471d8e3a1cb60c9835304ea09940df833d05823d6c38f82a11efe08dc1134463803603ac2ab813908c606fc728872d19aa0d2c7e48e0c8e5b1cb43984e5784ee407a396c1bf06963f243964e51812209940df816f19de335459682fd04561d347b58553025a3202677c73104ca06fc17e822b0e9a3dac2a9872d826604fc6aa446388c604e40df8cef19aa1cb47e480f11c1b32040968c6c99df118c09c81bf19de34e43968fc901e2345c0978d0899df118c09c814919de05f462bce9b037e1cb40788d7888c7118c0b6813904ca06fc042806519de335462b82fd030a0224115874d1efe3dac7dc8553087e3204693c06b203933be09c8265037e33bc69c82fd04561d347b585530266345a677c265037e3de411b82270e9a3dac09981491d36154c6e04ca9830a060c6e2446382da04e413281bf00ca006c13b80851952349c66a846319dd349e12a8f789953021469c8d4308c70bf40c284471f3104e600d81391cba349c7068ddf1952118c06a819306a603ac13a8039054208dc04a87011ed60cf47768e469c6709a47bb4e0d827232a472e8d2701aa00e47198ddf1ca2099c7f08e631ffa383437e86f1012a025c03a8237204235bc02d83f11cb6395a810cffd0e2603c41a5810d03720e140f2805f1cad3f866ef8e5d1a4e118e0b784631add3976810801b01ca38cc6ef8e5d02fa35bc7f08e5104ea0d4c12a82a09fc303c47f0872ca04305b472ec1391952006c7238e3301ca377c1aa80dd1cba394413a8ee70c4a0a8272ecfa71c1a06f413382fd04561d347c88fa71c1a00f403a83f51cb9404e0cf833ca00b3ff43788073000a001c3964ffd85fa099c8118f971fea00541154ffb86a609d47d44fe1837206f47f08e0c9feb0bf40c2815c9cbb053472e4e93833e3a4a7b6c505090e1dca39ac35b0789006e00d87351d013bee07b812a9def16cc1ec473580361cd473340b388be02ca1b4c3690e653a4e1418ef69c7b1c5c380473580361cd46fa4d3188b60f5a059c6cf1df5006e00d80b31a6238f2747d02302bd398e11f8f6c9a63398c6f78d31029232fc74781411ae93a3e13281bf01e200e406a808300ca04d40a68dbb1d26060c1fa8e8e9e7b00e406a8f3c9f5705bc078803901aa06fc1328fab00e53fc633085f09fbf10c404b472982623422059c0b304be006c3948de71a3e06fc11e80d7044e1d347c881491922084c01c80728e5302cc00d87351a5a0524659821301ae1ca47d7c1351b5d1ca601c80730de63d2437f80f306621c8e0b7810b06220252059cddf0e5238ca00dc0b30292006c71e8723197d3a5e01981ea9d1f01d43788f630fce1b6408f843f0886111c1ac84b51d1e3a5c2e290369f4b0f841f883eb07ea3a2c7478e930b621afc2f98f8b0b92129c0e481ea8e4737bc0418e63026a05046dd8d75030600ec3914e95823e3d440ff4e79823e1b8678086e08e470d44071819304ca019404480dd0e46084470d8e7900ea1bc43f38e95088601bc7474e7981c60fc45098e8a8e470374132806500e61bc46a087e7018e3a5200dc1490166006c7198cb30662036c6f3808304be019404480e31cf204d46d781830e4539e673c844300de39ca00dc0e300353d5e01983ac8e6f1f9c38886f10f323f7a00dcf570292006c10987351921006e7ab81bf04ba052400d8c910e6e050409a814d1baa35946c68faf00ae00ec3bc80ef046e1bc4379809f1f2e3d240b68fa49fdf06fc12e87790de23e5c7f5c23b044d3f7e03b800907893d5e3948dde9d2b11147ab819f1d293f7626281249eaf10fc22380d105063a5a73cc4451cf2067c73b4e79887e111c06882831cf13bee141865c9d4712740864ced8fbe19023a4c7490679276e08687198e321b823afc6cf067d1cd639480b300361d7c10981bf0e6a276a64ec36b206d276e12e89db1a6e35e411e80d702de010479e49db84ba32741138fc50e06037c0a489da993b08f40a48c568ebf1d7c071820f037e019412e808520563894026813f026601fc77d8d791b82100c75180f103063a9406f80491ead1d7e06f81410426052409a814d18da320467580f10306083c1098c9d00ae0d44071819300ca0974042875f19de0a0c7ee82c11eb63c041a1870d0d9e11146764fdd85063f661a88fd783260cf23afc1bf00ca097404284470cc61c3c3af8fc50856089c11b80a29fa701cc01c8d369a8306fc7ac86f583f20b0419e401b8dea006c06d8729037e09746a081411a6e0b9611e803905c9350637a801b0e523f4c06d81bf00ca09740428135029a3ebc11e8d091a2e3504078803b0ef2060c37887e71ec63d6436c843f023e3df41ac84b5097e16cc81b8d3c9f5f06fc12e82270e9a3e447d74fd3837e097469b8d79047a1de47f682269f9b189c0f34fc1896a16cc81b46f580361ca437a80b29f6707240f64ea99f2201da6b5c36b07b11bd606d81bf04ba35ac37a8f3b028608dc113874d1f2201ec1fa8ea88deb35ac37a805701c6) (ReplayFast.packedGroup 6 0x1fa1dbc03101f603f481b837f8b9e174c34342eb8d8616020aac5670b1504e61bb83750d0d006e0aa801b0272037465942d99e9607ea09cc7390037055406e801a81570dc41d5401b8aae055409c801b01560b64069872c85b3034c38e40ab8272055405582d9020e33bc1db8cca85b304e40aa80ab05b2315c09c81bf02aa02ac16c814919aa0bac63642d982da39441db82d90266332a16cc1bf05b20dfa1dbc13502920dfe0df8cd519020bf42a98fa304550b6669b8f79046e089c3a68e9b0e4237020aac139003605541db837f05b2399a1ddc64b0da10cc613a80eb0e050b6619883bb05b236ba1ddc3bb042238541a782751f5234b46f3816f01e211847ad82c104ea3f5a1ddc3311bce03c401d80730de61bfc7a483bb0e4634b21ddc03b00e61bcc7a48de701e20d3c13a8fa91c2a0eec231c2bd02150eee0728089007601cc3788f6301e20d3c13a816d026a36bc0c1883f023e064c16081b7068a053473a84bb097e39dc739856b00de03421bfc1551cce05547358139076e006c1dd8211028238541bf8d2d1bce35c4078816f08c2154c7d7446180721c7c78086ff1e921bdc04a8097021a01d411b838503ce16c4737437f81ca0dfa1ddce6b0776379a1efc1bb1faa3d2c0fc43bb84d606147fb8fae876f055439742ff8622042a129c0410dfe3d2404a81dd0215055609c801b037e0994231815504ea094c17f8d1f077608446ea8df5069e347c01c80eb054208dc1db82271fda01d21ddc03900e61bc46fa81bf04ca3e5c113823704ea0d3c7a98d4085ff094c13a82ff042237546fa834f1f510bfe1298df504ea09941a78fa91baa3f5417f86f10302350217fc27504ca02140328fd50de21f9c6a08445033e3812129c27507be084417f8e2501d60d4c12982a085ff0d3c17f818307be0844230827501d60a8411b8135037e099468b83bb1e7a05bc6aa446188c21cc2241c45b206d0f7e394848305fe060413a826506a60f7a394c48305fe1ca4398cffb1c491ca60c0827504ca3f5437883531a81120e17f8183030209d4132834f1a821bc47ea8073007200ec23087291a2d11861a782751f5204d46cd42ff84ca06fc03282ff08c203ac241470d888e110c7558ea50b8a1c261fd83d8890709d404284830e1e3f1411382370e070d4c150448384ea0d4c1538669088e3aaa230c0eb069e09d404282a1054e08dc113874d1efe3f147c88fb90e06120c01c881308c201d2241c669088e350a1efcd410de23f4a192c06b033a034217fc27504ca0d4c0c983250de2350410882fe864b0d4c13a8fd505ff039413281bf010a01947d482a1054e08dc33482270e6238ba0aac1551bf20bfc0c48d8d026a37d217fc46302aa006c09c82ff06490ede1f083f507e2380c6fe86bf0b6219ac2fb43259bf237d468f803904ca06fc042806501d60d540a0832500ea1bc47cb87e7044e08dc1548669088e381a192cdf51a3e00e46b283df07c209940df808500ca0b1c077811d0e3e1c9478086dd1e8a1c341ac83b703fe10fc77b8e0085ff37e40728483064a08446ea82ff1be90c9619286f11faa01cc6ea803b1f4e05f46b2432584ca06fc7ac8f971ee60c9411544839bea0394241821105fe3752241cdf904ca3fdc1efc1351b190f0635485670da9055600d80eb02a90efe01c83f108620ee603a834b9f6a025a0aac155030a397c65441598df61ed423a415588c604e40aa821104ca06fc032801b02b20d2c74d8d3906aa1c2401c808501e205bc79e823705520a843308669019e3aec223870f1eee1f7c7c886df0c7e01d41ac83b90b660f841ec8eb2869704e413281bf05fa08ac3a68f6b0aa6006c2318155042205641a5812d077705046e0434b869604d46bc8d368697345c1a58d5482b30564714837f84a2015c7e680a285ff015c12880a306aa188c154415984ca06fc042806505fa08ac3a6874f1efe3dac7ae8fb90aa60564035843f01120644068827705fe05b47fa80f102fa111c6c042ff9f4e04d4712415985fa366c7a18fa682ab118c09c8265037e0214032801b077e04641dd818505fe34e401c80730de21bcc7cb86ff1e9208ac113815502b208fc09680970db238a46bd842b06b2043424b837f1d5e017c2d883b085ff061413281bf010a01947068f3b1af603c401d80730de21bcc7ac8f970db23d247b98f7d0456164c34d82ff02aa043423e86790dda0b3a1ddc01b0272118c1df8265037e021403283c1077608ac17e82ff1a7200e403986f10de63d643f386ff1e923dcc7be869b07be04b46bd43dfa046120a1ddc265010a01943a68f7f1f223e4c7dc807300f63df421f803f00720f841dd85b31a7635ac69e43c1803604e423183bf1b8a0994706808900d609940df808500ca064479d8d7b01e200ec03986f11eb21f9c36c8f7d087e0d641e080d11d6609dc1ef8ebb09ae114c75c4dc584ca06fc042806505fa4014115816d0e9a3dfc7d38f911f263ee47ea807300f63df421f803f07c20eec2d98e2b1ad638b2241c0f102de1b640af8097021a164c1e0848306fe0da26bcc34b1af10efe13281bf077e371417e9005045605b43a68f911faa01cc6cd80391cc50efe1328ca91e9e0b1c74d80f3077e38a472e8eed1a723eac3844eed84a2015c154862301450efe1328f4f058e06fc0428065007a3f543788f631eb2)) (q (ReplayFast.packedGroup 6 0xb3a1afc71502190b3e09a867f0d0a0534270806f0326137c22d874f04ea09fc6ce814918f20d446fc8593007609ec6d5825b05560c5c1af82cf036e03c40bc8d888b2719fc34282111b2a072402b825703c90d7e33f819305820d443a842cf810a06fc03280730de23d6436c8f7d06b2164c2d9869b07b20b3c3b783fb10460d7c6db45b58326353c67a82750e9d0d9e160819306a21a140a6867f026a137c6fc84e1028205247ec825b04fe09ec1b38d4b19ea353462e821301b616d433cc751036d16d6160819306a23e1c6ad845b05560c5c0bc8d470b6a03d603980f50de516d601e803f1a92284c6a840f5810a06fc03280730de23d647be85b30d3616d4167876f104603d436e835906be0f641fd8d5086cf0b0409a8685029a19fc26f8df91fb209ec13f825b03260d447c38149062e0cfc3a886c30ade06dc78e8367020605aa1b3c16d0cfe1a1427082ab06ce037c33c4367989a344c1b38d108cf305b433f868509c219e46d88c771b0e00ec40680f10de63d24086849d1b5a368e1b580590876028c3bbc629076119e633f868509c20aac3bb803b06ce36146d48da701e2203437986790bf217fc7838da4901b00ec70046799efe3d2448f810d1b2612745098da286cf00ec03082130ef206fc37886f31f2e3d647a48f7d0d360b3c3768feb010a17e42c88f07101a17fc6c8867901e20d9c36c480d9b1a372c33c80f1093204323bbc67f0d0a13846428c75037e198c22387770bf217fc7838c808eef19fc3428641101a3dfc113891f046e31cc0e480570eee028a700c77900ea0fd46d34dfb8dba1bca6fcc35103260b0405d833c9b8333f46878cf7010a09740c180f31ab3111c6a94d1f8bf217fc7838d1e9aa7018c7b44d3d81de05bc4a6c18302ba3f1c08f49438cc620f414b842b085e08f42bd8de69283017c2d881ea924b017c01a4751867a0cfc14187508cb702f405d86cf0cb5247e12e81bd0472089a3f2c6630535065e0cb80ff02551eee26687b788b60f722c3c4551a79128e6ab8d59099a354a154c19904f60cf212ac25501ca028a151c2a901760a8a14ec29d06120c142518587036a1a860d389348b0f0c1418483031c0a24a2251c69f0d4a128c14e8303060a0c1c351867d0b0e2794312862b14ae11a4523458786060c2418286a1034e24c4492854d064e3e8442587e51bf2161c49784e7095d1a8652d81a712810a7634f87b70f760c4c350829d034e257a3ddc69f0f6e06d4521829d146d1a863db8313034e06d44a9429d8f6e1eec1898311053a069c48f429d8f760c4c3db82f30d42370435286a30d3e069c4a7854d053a0d5c18b8fa11bf2212c4a687e50a3a161c2778e2912910a764a1829f053a256c48c820b0c6a07cc7258e4d08be3b926e2c6350cc91eee3db8e0d13c60c540d389268f6f1edc186830b13c638543db830b061e06a449347b794561eec3db8b068f770c444fb86250c562c3c2348afe8f6f38b451544a38d461a7c34481071b8a1eec7008e251c56128c189830b128e2c0c58781130c6a2c043db8e2f160d1ede6fd854d0f6e3b643634e2f8f763804251830b1c5b0c4c0d48946894738ac34f87bb1c0238946e281070d4a1a8c3448a33143e28fc515831f0c6a0c3418786c913c6249c42281130f7228c423c84a30c5618a4517838b147138ae3dd8e011c5628ac186862513c538ae3dd8e0106220c2c31289f69c4b2c4c1858a429c03069c3dd81070d461a7c71283130622253c4af891f036a254c700894d0a3a38a44a4846b0c4a256a714c67d0ee617b44a5846912b538963dd8927062a278c3dd81b51c2b28dc706c6250c5628fc2348a2e8f77371435286a30d3e0c2418283071c1a1eec089851d123a25044988925064e06d449a8fa1108a1fac33e84ad0c3e18a41be893b126e16442d147bb9c1a0c1418481070d4a1a8c34f8e15128224c4492892f064e1eec0da89349c2b069c706c30506120c0c08386a50d461a7c510892914b6292c193811314921eec702c1a9149d3806274854d1e4137f62c685a49bf711e427484a09bab1fd43f447bb88f21eea6e2c6a11baa37126fcc4e91beb15347d085870fca212a6eac30506120c0c52981a712711eee2748fa109421eec4234dc58d42370651d83130616255c0d38b0a9b37123c2a04d8f81f2058a6c5c489095934f61b983d8876734f421943a98752008c1d94d8180b210dc1b683aa9af7152c2c34d79891212ba6b8c7b90fd6168c339849e9ad7151c3634d43890e12ba6a0c6310c0d106e20d853e9a7b1ffc3d34d3b8a9614ca41bc8370d7134e613d83429a6f20bc35c48c9891214fa454c8a9060a2322696c1c50465345e043808519a933be3e988310d7133562c78608995311ec29a4c5784f63e7a41fc087089a1f9a3a7c0891fc91ce61b583f907ad1cc680385bc8e5f0164050472d8e5e060c396472f8e5e362c0c58dfa8e5f06240c2818d1b1d1cb60c381851b911ca637f87908e070f1c8058076835b116c0c784d30e0614ec0d685788e473d8c37e43e7807e0f9c1e3900b00e91c8602680a08e3b065c07f81628e0714ec76b464b80a63ba22e9c3f11f4a017c74542e581b6084c13281bf05c9173e2d883ad07621014257456b891e158c29f455781f2063c0bb81628aa703640228431013111860b18167020a14fa204c0510812) (ReplayFast.packedGroup 6 0x3cc6a946799b3610a2225c08708961f9a2b0c5850ac119c60cc81628bfb1a4c36445d381d616d60c980d08b2703ac251c19501a1103e22e83dc877339c41388e8c86ef07141184369832609d4172c35306790b4e76e86b6859f124426a83770d0d0b2e217842d1a090b2630b861d0841094e3e686fa84471174368415d859619c4169411b807203d6217809681271dfc3a9401b830603cc0ae400d8cfe1a141a88193058205240a68141026a137c270845b00de37e47c385b50e2a046c04882cf0ef203d40068c9118be322c64a804104d217fc21782c904fe09d46448c8d037e035c11e8eff013100360a4814d028204d4342867f09be13846fc82c103260d447c385b502360244167845b00de1c543bc80f5001a12d40c180f3023e1c7c3958c4d003601041298c6c8037060c079811f0e3e1bfc048819308b601bc38a82c106a23e1c04982e518da32cc5968d3d0136088c19e827f00350b960c180f3023e1c7c7a482c104a634f40b7874a84a7060c079808118c631bc134844d1aa6035c2c98c648127064c22d806f0e2a024c2178c6c812703cc0c1808102de0cf412d827f04ea024c6568cb301ae103c6a94093823e1c7c37f8f7f0102024c04a8d53047a103c65f40938126035c65f8ca1082206fc113400d8326116c0378715190231746428c7718e201040b7844d0bfe09a406c842f012e1bf47cb8783082a105c0068019107e056c11540f58cfe1a140a6813509c20b040c9835109be3e1c22d806f1bf21c540a085b5023602441678779076a151c01c80d504a60b9407a8369094610bc22083b900ea0fd46ab8dcd1b7a05bc13485ff04ea0a9c04b83450cc21bf4361879d0c81128e01c8dbb1aaa372c13a816f07ea17f21dcc6fb0f6a1bcc37f80d50072025c0b6816f036e128c6ad858307ea111c237436981aa00e46d88d4d1b5e0fd40b7842f077103d606a80390cfe1a1427082c109be3e1c3bc80f51b6236cc6d783f5088e198c21780751fb611c207ac2c10d0a19fc26f8f8709c2116c155831701ea09fc19e40f5847a097406a803906d2356c6a5821301e90da606a803902de0da470042e58cfe1a140a6813509c2064c1a884df1f0e116c0378715028216d404882cf0ef236346c88d870bfe0cf413f82751b0a0b946c442538236035401c8091032619fc342814d026a138426f8df905820d442da814104a6174c21782c904fe09d43a886f30dfe19e404b475180e601d41fa8df104263782164c35102821a140a6867f026a137c0c985b5068a159c16445d384a6035401c819306a23e1c22d806f0e2a16d404882cf0ef2381c70183f500ea1be437d87630f6a174c19e45fd854208dc41045d39bce09a406a827f04ea377c6f7821312850da67da8094859f064c1b442538326116c037871506a23e1c33f84b5030603cc08f871f0e5631342948779059e00e406a80f30306047c78086f700e601d438f86ff01020fd42fe816f04a6025c19e842f04ea174c70d42cf81aa00e40798183023e3c0437b807501020fd416785fd9afe35cc6c18269189d0b3e01c80d501e6060c08f8f010dee01cc109871f0dfe05bc04a833d047a09fc71a411b832619fc342814d026a138426f845b00de37e438a82c106a216d40a08149096a0b3c08d8083030603cc2fe874f04b6276c3a88c4f81ba11046a9475193b619fc342814d026a1384160819306a2137c22d806f1bf21c5408d82cf030603cc25a811f0e3e1cac62685290ef205040a485b50bfa12bc3a7827504fe3c0437b8f490ea206dc0b6894d1b463edc6ba8d7d1ade036c01f900893b70b040c983510d0a053433f813509be138422d806f1bf21c5408d82cf030603cc25a811f0e3e1cac62685290ef205040a485b50bfa12bc7a48f7f1ed6276c6368ceb032619fc3a881b702da368c4068cdc989b064c0af867982da19e24edc06f0326116c3a7827504fe096c0c1808300c61c5416083511f0e05244ed8ca1195a330c0df85ff044e0c1c11549db80de064c22d874f04b6110406f8f76901b01247514715811a09ec06845fd896a03cc0c1808303263e1c19e825b04fe09d42fe87148ef33c1c30e857a8e2b315469a80dd1ab117f608f8f010dee17f462d80df1ab117f606e8dc100761de403a83f51a51046e16783510d0a053433f813509be37e427081410292046a1b4c563059305fc0db411b80c60b040c985b51f0e0ed433f82ab067a0cfc3a8825b04fe09d413d856f036e05b478e87151b460b242fe811b1bc6375c6b08df11bda37bc04281bf01de00ec1b445fd80c6317c6488c8b1926322464780ef010e06fc0248369893a0d744ed42c9887215ea08dc0db00c60b246b18d671ad2357c6b28d5d007e0fcc1ae8085037e01d4378883f02361b62164c0db01de00ec1b487790de63d241648de5021a12746f442c981b603bc1b487790de200ec0318085037e3fbc16486d91c0e0d746ff4369807637846ed835f87e612741af80748593021401d80ef00c617f42ff8ddf1c061de416481bf0de21bcc36c8f49021a127424c83688e2b346c68e8cf7189e348468c8d1f1fdd16d6081816b0ade0cfa1b3c0ef01e633da167c2c103260d44342814d0cfe04d426f84e100de116c0a083670b6a0b3c68a859384ea0cf2167c67f0d0a053409a84e100de137c22d814903261d3c13a8c7901ba)))) (q (q (ReplayFast.packedGroup 6 0x122429a88a28c1f181c40187ed060222cc30788790c5218ac453889d0b1e168c339c3870bca226a307c301116621a40408085048e077c6f246078602379c459430190d2020c04380850c1e37a4303862d0ce6222c34886b7105e1d5c3ba8755115a18c43178609116e22a433a86a70da60c5c18088908eab02040428df08c0f021c04080851bc619943038879103222b43ab861b1bdd19ce6f48083010e02040428ded0d5622dc6a088ad0c3e186c30e8879114e22740ef82470eb21d5441887ed0f9e1ad445c85a509ce0df41c586730a6a227c6c588a29be3187c30d88791bdf229c0ef82469bdb1a2434588b706661b4a6f4c803106237a435b86911115183e04180871132183c4568ded1006201c40088310fae206435b83410cca19bc344868f116e18b445086d10ade151c29b88a29bdb345c4538629061a21e26f4c803100220c440c83410cca22dc31686ab86661aaa6f3c08710be345c4548de58bba229a307c869010e021430c861f0c360a8c43c88a703ce077c708860f1c35378e31486250c3e229c45788ad1a2e200440c86649bc3143c2714ddf83be37f26eec2730415043e24e810e9bb7070c1044dd781b61b6a381c68505d11b6e38186da9917117c0cf86cf0af92ee60df8c8a899313b423c84c8976f2edc5dc862f17792ede31a8631176d26de1c58389136d0a4601c82909b9b224c332453b820a14ea6e5cf5102451c8607087209b8309242d88dbd838a07a26ddc4890a81363e0cd8d8e9b6f0364223883a8b3b1a1c1b8859d00691bbe34586ee9b130d7421684129a9f1714688429181aa0a4232bcd4f042636221a2c4570a7a15f20cec19d0689195632a80cf0cad36ce31a86c9108e1dc43fc82cd0cea16f26d8c67b0d0221046d7c273040d1da63b486b69a3716e468d4dad82f20282377c6ef0d8d36ae04b816d0ce136a629485789b4f14f40b24da5844a3f144ed4da185820aa26c9c18b098a047a6c8cd79075536360c5811c906f131c3e388369b13084470c4d878c56027a272c6ad09c93616121809898df157c3f0872698c331842dc8c6e9b0718d42dd46b98d1e1ae26bfc0db0426097c3f38d530de200140394d7d8de201ca6bac1bf03dd35ce1328f7c87bf08441ef4d6f9f2607ea6b4c0c7016e0a9a663c3e3198d339e67383f11d81359e35a87698dca20b23a2c7950f263c047bb800f023d08663b4874504313596340867b09c1358e1358ff69ac31a2c3634d5f86c2104a3a5c1830e95357671e810c9ab7355c66447038032001c3814d598b1a168a6abc3eb07e23a82394c729012d07de7ea86f103ee1f9a6aac66b054d35261568d489aa312fc6c943e786b60f9a6a7ce0b042a38ea6a6c20f042233026a5cfd1052d35262c68dfd0d363d1a6a3c789072134f612482a091830c144604d358426084470b49df8dee1e541f589de9a573d3409146db8db607ea690c6810d0a075268fc35b07ca0f1268ec1bb1a3709b40fd4d1988de345675487b09a271e2c3d04d1188ba0f62661c59b0c2d32fe2e6894299670db42104cad81e205bc0af46ab8d561b4a29dc53b02d5328629581609927060c07981249923018c0c5870e991f14f42bd4c8b84ca07fa640c0e100fd18461858a3e86f71164308837b0845137e2818915025a137a638c06d040e00ac06846498c9231b635386d09207121c358868691fb19d415f48bf8b1e168a458c6ab06661b52455c3870b4522360c9871490d71ac426d485f8c5e164430143a1872e0e8401a42f985f221ac42f42f985f2223442f42f990be0be418288aa85f321ec31481f303ae21ec636861f18e221ec31280c3018219640eb885f18da22c4015820505f202fc016808d0d461a7c81b83470d7a23f445f89030c5e38da47ecda11caa393c729862f097e23f2481c08b064e0bf472489031b0a12fc6ee4c718c4a1b0429285f098db21ec31286290bdd31767188e470bfe3932449c7ed103521ae182886a90bf224c18981a710bd21fe28e86c085b30b6403b487b90f631c443f48c3848634aa45cc1df0b5121ee183887a89bf121c2b386a909bd1e163c2849f8f7e127a45ac4111d9d075e64081d7116a21ee182887a916b0d5441c48b18c4a0c1445848398112023412c862910b1075e17988b51172320443f81d718ba217a0ebc8c303ae322c0838893055a0afc3b5883918d9322e044808b02fd32061838c7098ef0224045811302fd31c6188889298db1a4435b4c658d5a406248ac5031a85238e22688df8c861f7c38748d78b1e1692297c4110a5d2346047808b11ad22d645a88d091af12242a248c3811202341aa8258917f22fc1938914917b030405a82a690b3007401581ea85f30be44618309060a216245dc03900ea3ed440942f9918600a405f812b026e04d447182f9017e03040d3833c911b0c1444642f9834e319478e808d011606a445d8e6505f237ca45dc8bd09ee235c18c88ba917b237c18c88bc98cb02340458df71cd20bf474e48e3805202fc09b812b1186069c09a8c630606238a45ac3051169230e62e885f034e230c185889298c71a8c3604c5f8d4614443604c5d8626224a626c2790396081a596cf4d0239272e13989429383016405149b9939627041c389b883a707440e9868693b7021412e870e9287070c103483f8b1215fa384c36b0e111d462dc83c88e97) (q (ReplayFast.packedGroup 6 0x24461888920921b2474186892892130c3c484490b86160c445004909862a2792483c5e907552416185893491ff0c4c52748f1861625aa477c92d061e291a475c1e1123523a61c58f0891cf0dcc22a842291cb1aa434348e18d5a1762409c81306263ef229acf150a692086410830b060a2bf246ec305161d236e1818a3a91b328dc46ac303149d234e18588cf860a2c1a465c3051621231e1828b12918b0c1458248b7855a0afa459c1291bc122be34b831f0d9122b60d080d091530c2449947698b221a343b448a78f7e1fc2452c939061e294a451c82f0d6d1b1e34986350d8d19966fe8665041e16f2450c4f109f62e2a1ddc69f0775227e1898968913b037c383489b804607aa448c89111330c141858b00912328c4445c303149121861818a428ddf18c4377482790c2209a444c58f1045221e49e830f14ad201640288490d9117f631a85fc910b063c068488384e20a9a428c85b10a12206184892890ff294443ec30f126d21e643c83130616259243cc92f061e2922439c1cb04f208d2438ca3f061224f2437c69f0da921a607c811690cf13d427b84e9173d218e431886586260c144a94863946e0c2449a48618626256242dc30b06260c144a3485794720c2449b48519062209241fc4f709d22a42418c30f0606249a415c4f509ee29aa413ca3d061224ea412c929061228aa410ca45060628b2409c92b061228b2404c0dd1a31173e02f85ce821f012408748078d26360a401c0dd13bd1f9606f87e48ac311142b043b788ba0eda3f6c44710551ba606e86e889931a3c2644043808636123ebc18719411d4622887508fab03647ef45d384ea174a3d5c195107d1ea6079894c877f03641df47758892209a3b9c26910491d6e01c88208eb3017c6e04757888236221a2c19b06891d560cd8da68ce70bcc43f460f81aa204a29dc19b0a75181e2e18db08a670134640451f85e6317a180c2791dc5091e2dc86da8483090412383010c4a0c14467451388be09f4068450b88b6133439c43b3822612c2123c241048e0c14180861f11950c06182831110f9091e1808083010e020418883130616142c30386290eaa200c40388310f561f5c234843306fa091c23386730716144c1d9891111ea147c2568477091214d4482451f89ce147c793890c8767183c2c581af09ce0ecc79388628a27237446988d50a26162a123c3010a160c44189830b0c0e18a43aa880708d2201442487d70106021c2a3824711ca14cc31886c711ba236c34a856311b11d5604380851a2e350448942478a8e0c0418883130616142c30386290106021c0408803100e20143f687ab0fae212423484330a66119c12386310c1e2442123c7551216163c12388728eab151c30786c71ac21a5c34a87550a3e3ca40d7885a8eab23fc2b189088c1f06bc432460790a2220423481af1109142e18283110a1618a443e450b860a0c2c1898301010e020404286070c12200c40388310fda1eac3eb84690866119c285860f0ce7218447081af1215183e462838b0b16139c1d9860f11a6144c46a460f835e1aec431450b8106021c2a385330a16091c439856510e1181e2c788c68a17142c48545378386081228fc3b3121623a41c5851911e90ece28f851511d60e2c4734301860218a431383b286030c04477862b0622221a285c565120d0ece188888286030c44180861f0c5623c468b858f10061fb4123886e8603220c30e88891a2e163c40187ed10ce091e0f085a4848319cc45782470c0e090444d8087010218a430f862b114e22b444e83870766345a120c60f114e14dc33988af010e0204120889d08d2229428587a908660df41c58301113d0906123862b0c3a21e44568d170b1e200c12087ed0b49142e4248835048e19cc45786630a1614da307c673115e091c314860790f20a34434450b8c0e162c273851f0a16183a303c5470aca158c45b88a10d2a1b1a29bc673115e091c04288a30a6e22743ab87d50cc6181c40287588c0f1d5445282470ce622bc30388071a2e22b430f8879051e22640d7831510ad1d5e4518755114a1d5c44f85130106021c29985470b15181e29b889d0eaa229404380810f561f5c30384328a6f1d5445288a30eae227c2898083010e189c30e8773114e22b423b858b1a2e151c40387d70a6d1d5e041808719521f5440287570106021c65487d5100a1ea433988af048e020404284330716198c3acc8a71dc2186c45647559146020c04387590faa1d54654889e8eab228c04180870eb21f5469d88b71d9e228435485330a8e14d423b8755095a0fec26d47598ce622bc40284690eaf2274313861d114e345c4564755810e139c28c8505116622843478cef1d9d19ce0418087010218643118621115a22744538d17100e1eac3eb843306fa0e1c1c5889b113e181c4528673114614d4767847711421ae628284ac8ce718644568621114e345c40387ab010e0204311889d08660e1c44d838b113e0df44018831091212b427385190a0a183e45986b911410c062898d8a848f02040428301115e189430c862110f222b44538d1710121d6c12381df10d1181e041808706fa0e2c44f85130eae12b2180c869060222cc30388ad0c3e186c30e875510f2229c44e875903be1fb46fe85a90ce622a2303c60710121d6c3ba860f11511dd63038801103218bc332475788ee) (ReplayFast.packedGroup 6 0x6247034e5381ba38ea024c0491ca51f9606f87e491c323841e885f699df1a6c6774f3f899a1cf2119c1d3046535c66b88d369e7b00847ab4f3b8c9a1aaa714c45f1c511676599859c9c0307cc7004ee39dae08547714f29890e3c4e358812909c1344e1ae84151a260e4a5f1c04d17c52df678484791e2514be240852e8d73121c35c4acb96fa2c2c1938aca848f11441234f2181aa01da78ac6550cb2117c36a4f0d84fa08d2476c5ff11d93b5e01e8ed69e1700f403a402d805a0eb277fc03901293bde079811e9ddb074c1184ee988ae32ca772c1cb201d059629481649dc73f4414a4ee18d6617da76ec5c30d0d3b5e10a80729d8312fc27e4ebb86c211241e34eb3807201d2757c10102553aae4f789fd860a27f23f2c2631e7e1f926d8c447048636c2754c08504ba08e47a04ea5837607ea3c6c78d0e093a8e0e5827904093a8622a8373206d207631a85fd0526207274ec36d17c93a6e22986448dc30b4473a80630dc130de2b2854097df2fbc28b8c369d170a041054d4b81b6352c03b41ed80be406c0f64e77888211c273ac2cd05a2062408f4e7388ae1082424c7fb109139c624984e09cdf017c7054dd784be375a735c0df20211e8e7e287a29cd3064c7aa417b82f60592733c0611fc539962e687089cc7062c25d8e069a3f113c68f4e5f888612fc68f4e5d88920d841e2435f80760d7a72ac18b1fb9394e1ad83e5093a0e42728c0db00ed230637b8074912f394446088969ca30c2c181888e9c9f184c211485d860a0c4c42e497b822625ea700c2b105991bae4578e011e1919962c68845108e21243f587f90dd6199271ec5d51afd200e22188028fcb098c3f24831861620c2021c0d7008538be35282f11c5d07de03281f6865f09bc19748e3810e238a371c0630dc51c36220870c8e8b018c3a24e3b87e200fc03a473b8e761bdc039800703f51d2e041874a9c6f1a7c368828310dd38d635386530da538be29186c09c5b01741d54e2b866e1b4c36a83571c5309dc2c94337866e0cd40684e258a963c7a5f1c0e1014528b65168be31841386e181831f143d384e18189e2918739844618e129c17023c7054e15863e0c744f84e11860a2c0a706c0cf017a0a823eac0450fa9382e1b6803493f70c444fd4a9995320c1459c4e0781de047a702c27b0469380e2ff822686f30de421048c7918e0c2c4304df784fe081a433c8670a89197e141865e9a6b116c1ec4a6f898a1d2a4d3ca6f08ca2982357c6af16661a1a4cfc03b00e9266e4cf89a7063226d24cccdf71332266a52cca59192e34d47044b8d94920c145804b33856e2cca4fdc30513f529665c68a5896670ae401a4a95952a0c145994df7863e0c9c4d04d7f8502081a5fac0651afd233e4678a4e97c715345ff4acd959a18ec5654aa5967a0c145524b8d842a083c6514b7588ca2f325b2c46517c506860d083030616260a0d0cdf7130905fe0bf81a102d52d3e5fa8e0317192ade094822891430c7418f8ab689f313e45a78b6509ea2dd227cc8a109f213dc5a44bf5977e2fd427a8c449c0713e427b8bb494b338e469a8cb69197232c18583031481232e4658a58918f231c52d4e018ee2211a6ffc0fb01fa1a1a572c68b15c937be0ca857e915b06944564aa19bde3284550434383260d0a6fec0eb054d37e62328bd2963b0c1458e4aa19be22a826fbc305134137ce5108327145537c653b846514d137be5328a7108ce2a825c2c46b160a2e126f6c271054937a65228de78b1e22aa148c243052137961b583da9bc7163c3014de18d220b4a6e6c5670c912b9634a869715c937062828d429b670df457e4da584ba36926d8c0df0cc6098c7c449598d2225626d3c1df1b131ad476e88d697130e2c1c48b889b0b0a4c6e688d69487290c527494d94862532013c08f004d0ad624282b51045360e27488e89acf152c2a68bfc9a830c2c5554d3b822614742574805900a18162c786049a33164434d862f19df07cc2de4ca99e2e117c43749ed87362bf2490c9ed124229424f6c30d13d9229e45385a897d7117c2bc4be99e921e425a6c46908ca2d325f3c9e900b205fa4bfc631115d0a3e1478a03052625fa147c28f051a26ba5f2c45708452e4e1c28f0a8e3304fc20542b3856a0acc38c810a972306f436f874d044927a60bf80e30145242e48589e8971b2fac27d8b9294d71a5c6d948a191422d7a4f4c9e9061a2922415c82b14d62a8c27a8a8490572e3441584fb14bd2e3653284f914f9228627d8b4490cf115c2bf44ef971a219c45084ee971b2e345f38b90971b2f945f484f317192f9e27684f9172d2e465d984eb181113be5f384ef17213286234846b14b9320613880e50549313e0438c4e98bf033c05e82a4971709c41194b138d1e1a445714b1188be1b4a582c46908ca2ea257ec1130a3612ca54fc45d07ad290e188830b14051f4e26387c50fa5027e02a809e947b078c0f0897e945b15542a58c0893bf3b7435a49cf83ba273a4bdc51b095d1676357859c92cb163c7f389ac92230df4169c2d3117d127e24f87f092132444484490d83c607844bd490992122432488c30b062624424a6c94d149d25661568d6692a70e2c6b8494d861a27aa4a3c30b16e924f62c6868d1dbd24ee156869b0dc924e627b8a9e926b13e427b8970925f0c2c49b492186222812489c69f0da1))) (q (q (ReplayFast.packedGroup 6 0x33d2038c5c71a1e1734683845118960bd4038901f832a343217acc4b0172032c10281c319f2085467f8d01203e0a9c2f082f4a03f312c680821506aa33fa038cd07098a343c2d981810582048c3938799203e0f2c0388013002e1b8c13782691fa6340a810c0cb201d395e67c82151cae33fa197c32f19fd407e26283c89caf033405c80cb0cd2171c72b861f0cb1407604186e2a037004c67e83cb0b66313280ccea3010a33f2385c249054903ce07980830302032c3854d7d858208120f7c1ef0fce001c6be500b88ba40da804c0eb19fd3f4e7e98cfc9fbf12fc7d9c14d1a153a960758d269d2b11041ae8414913b04e41ec45818b6609e467e808504e633fc1408d0f00c6096c06780cb01be111c33187111f721dfc395863f0c8617fc36186c51a1234342c085290a7a33dc1b382fd02c10f566878663088e037c2d9825b019e12d41e883d519ea018c0c48dcb19f609e467e89db0fbe18fc32185ff0d8a3424686889d0ef1372e0c48063058e324c7bb8f8f1f2600540ff4c93801e004474a4b4184fe1f767838cfa87ab0f543ee489d9fbe12d426b8cf50b6614f467b889d19fe096c5a0489d84b609cc13a8cfb1a0606fc163889c9683037c3a5489d83fe3d44649480b8cc62272063ccf5031634340c18cf70b6612d40df8dcb1a0609d467f82831a1e1ab406780c7018213841ea8ea5168234242ff880b19f2072401a81031065372e12d81891b953a962d985f90c3e202c30d8fb319f125f62d98d0b04b6014c02f8c4b19f203741fa8f0b0de23d644be8cfd04f233ec1088ea492fb33e42d9821f201233ec1398cff04b208e410a897c85c30b846815009837a099410881fa9f0b110422184451a12341c6868fc71d411d7e1a7875e9dc7097411c8f851dc5401e25a84c51fc140160c58cf502663f967f28c4a9ffb135c6864ffb9cb634027fbcd011ebe33e26e5c2c71b9607fa7f6c4b91fd9099e04282671eed3fbe1088d0105b633ea492c37112493b960c48d0105b633d25b0c25b04ba097c1318cfd19f63b94687414f84be037c22f84591a1a3424043844300ce3f5c0a787931eee062c5b04fe59fae019c67f80df042a00f403b86f10f1e3d647f28cfb04be06ec6a781f91a1e0b0422f84591a1a34242258e5d0316061c25a8cf5032e33da7f2cfd719fe037c10a803d00ee1bec3da86f90ec61bc43c78fe50b663fac687845f08b234346848e5d098a12e467a8fed826e342a7f5ccff042a037c1318663189a0a5c11c8cfc9fcb10fc06f8fe91a1211646878663047708ec23a4fe381ce312c7eb8215007a01e27f0c12b19e93f7e2238d0e9fbb0d546804fd98d8a15820a7ce5d16c212fc0a74fd787d60fa40a78c4a9fab08e41078296901f3c1c67d81c301be1e743d6880f0f261f7c228806707d611d411d85b3189a250c67e827f13b6340c0c48cf504120b6c680423b87d6114440a8fe9079208ec684854f033a3432049c269044e024c31f4fd39d463f4616b8d009f9b0ff447b4d75810a35d27e4c2a919ed3c1e6a78e6b989638560a48d00829f342c0a78d009a9f037c136821316f70fac123480b841e08e44054b61826633d25a0c53d1e0d2bd612f806503de3e240dc81bf046e3c4467e42d98006004416c47a79fee33d21a2c1950a7a05aa0cec443033a203c3ce87930f5a0f1c735835b08561e9c682419d88ae023c036818104c6198c06f84430c7e190c2fc86c315ea0f1c3c987b108ea160c1a28cf7030a060c6818cf504fe0b8406881b103392bd61ac835b17ca10d468248118d8615fa3d3cee90a7a33dc0c1870799ea10ce09a8d0084770d84684835b1a0a0024009835904c6198c06f844300ce1c4438787070f6a1dfc7e2842b047618fc32085b30b7233ec2198d0d1dd214e42e78cf9123e18266268cfc8867037c331847504c616143628d0b1a06052c13f8c4b1286399c14cc21519f108ee1b0835b06ca006400980df0886019c21987a70ffe182411d8299060636923eec26f088e0f5c1ec84b509ae13442d98d0d1a161b140c686430ac21f744084af387f6353a565c3e307d6337a564cb6f09ee2d82186cfbf060e0c345154abf95962d0418c8af4957b2bcc5bd8319167d282e5058ac9064e2c22505c31f063a2af24fbcacb063e0c7455f49f5899e132c34349f393ea27cc4fb8327141527d670a89f5063227fa7e3c4d309aa2102563cac7064e2c1a504c58d0b7d28065008a0309ee28227dfc30b06220c144fb4fbd886210b46844d1581ba345473b4fb788ba38f42ea8033206d3ed60be8fae9177035445d4faf80aa045a7d5c42d1cee17fc7d4c7af0f3e10527d2c05d022d39de2168e769f47037403a4f9f81ba0fd423a8fdb00e93e667d684709f0f354c3a28b6b802e0f1255dc31d063e2aea0b1c10302c52cc65988ae706322daa4d8c985121a26c247dc2f1045123de029807e91e723cc27684f711f523ce47984f111ed128623c84ed0941330e1ce86b88af3023c0468cc2857f030c05f88d10a2a141c2bc421984320afa7bec03300620aea7b7c68f13bf277c45f4f69871622fa7aec0ef0316047a7abc53d1de53d561a8875e9d2f03bc0904a3d931e2a740ef89ea942b017c74b83ae939f28f44e78a149ea7402c72e4f479e8e168a3c3c78f0f0d3d2e2c6893a8e53036472e842f0e513d0e22183c49e83) (ReplayFast.packedGroup 6 0x343c175c45102c310cc67a8083030603b407986e2824302b46838d0f08a210cc67a81830106018c07980ed006200bc03882c1176e33fc0d182051d463ee43878711019e33f439587df0f320bf40b08529059210a468483610bfe1f5c1e586451a1a12d417540ad9c2a312c09085b3015a0b042198cf501e600c40128029080233ec1638d031a020dfc054818b0306343467b845b06a2040c08282a90ba633f467f81bf042607ec7ac86f11f5201ea1bfc43319ea02b42008cfb1a020b1c6818e1518960dfc09085b3058203cc03888110e76396c67f473b886633d470a8c4b06fe04842d980f301da00c40d182130ec2117439d8f01023e12d41eb83e105b240023b0c0f303460dfc09085b31c2a312c1098d7519fa10cc67a80ad058e340c16088c115ea1d8404183491f9123063318d0e8ec3068c57a829b002235bc3b0481184ea09ec67f8cfd0346084c6ba44018b9a04821bfc121088e04962e28d0e824300c409083d907c210cc67a8025005226841bf8d0d0802312c09280b10312060c6818cf70ba633fc1fd8d051c761bec3da86e708e210ac6478fbc8dcf198433180b31a1d124e01f89a11a2a11c4684842b191d04960188121206e10cc2008c4b134212d467a80ed023e049478084470dee3e14687440180620484373437f934200c409083d9086633d40c58445024a100c6254125806204841ec83e1206e12d42198cf501e603b408f8d531e02000c4604121886633d407980ed087e116c22a8d0d1a12062c04389a11aa626842198cf500c610fc22d8d0d031603cc22a8d09010e1f9c3788031096a12ec1ed8d0b07f210046828e3b189502b6056845b1a1a10cc67a843f0316268407680f308aa342404386e2815b00c405683d90b660f5c07989a106fe34342668d0b1c2a312c249812107ea33fc3928f01024a3d1437b8cfb00ea001c0ff4493806202b41eb837f1a1a133468580f302421c947808f4507ea1bdc5de881119f50dfe4d08031015a0f642d983d7092612d42198cf501e603b40c584451f1e020c6498cf719f6040c2e840ad86fe3c0437b8e15189602b467d812519fe2ef60d18e3b1cca3412092c02f024a09cc5de40ad9c2a312c1bf8f010dee1c947a283e101e620447288cff015a0492728c3fb1cd51cfe39f80769023084c728873f800e07e21bfc3e1086633d47db8d031f8202a4058818b030604946868cf719fe38540818105189639a467d821306fe04862198cf501da12d4090437f824a33fc079803100e240dc2d9837f03fa343c39f86630f6a1dfc23a86430b062042734c27f1cd13f062198cf501da04727dbc43319ea03b40c4811c824b10cc67a806301e603b40188fb704e609d41388cfb1a0633f40c48085024a26847bb4f519ea22ee27dbc025005201c47fc4fa987c220ca734c029004a01c4068843319ea00bc0c581831a1a33dc0d681030ba2081a5dec4471a1e17541034bb784e600bc6be41259ed63e4c0928fc1177122b67c7877985820822373c40307b1091e70a8fd7048e312a327c4431a0d175e30982348ba317442eb868681e7193c12d802f040a193c3738d0f04de03ca373c64f04b600bc807464f99f6097c67f80290c9e09ac68180250ba5193e67d825f19fe09ac681825b1cd209b4687826519fa096c017864f046915661f08585088a26843da87e108de10ac2bd8529079a157a26cc5871896161422289a107f6341471d83cd0de21bec3ec87b50abe20a4294842b0af50f360c58706839f018422289a1115900867db8fc71a1a07340e789f51a16161468781cb19fa09a40428447134200cc01083cd07b239941f084031a0a312c03085590ef2123c42084d919ea062c4564559888e34247de8fef0bfe0d747d443cd9a1e33f41348085134202f422a83cd1a12185c2ff855900fe312a2acc585088e01841fa8bb10ef615ac5db8bbd174e11d42ac86e69f6f00cc81b8ea120160f6c21f845b1a12343c6868fb719f6072c67e85ff07fe100c1fd8d0b18963414165858506ba3ea44144fb788b6343421f83e107fe100c1fd8d0b18963414165858506ba00fc41488090f5e08443cf8cf9082a07144e5c5ff19f918260c480631342272c1b886f11f221e3c7b18123023a12d400780172042343c7db8d070886205413385b30c110dc64d08e3b1a0a0dc403a83e107d60fd46838d0b0c0e17344fa83da9397062403189a100060024002803d023a33e43938f6b13961e642d988151a0e17546879021888e09bc7bb501f80ca33f404286f10fce340480ecd03031204d467a4e51842639427f7c9a11a123ef4220846e9eeb0f8c7ba4e0384d2380a3a2c74507893e165798e6b9c763412038c071088a407a72bc7b508dd22b67bb81819f2238ea038c9a100e233ec0c08191031e064c4568cf493430374735473587c61cd2456cd0319ee0d9c13582c720390cbe0e982348347036c73540718322385403840f39fa2340a062c5cd040d01c667a8c4b0326340c0ca8d0d031e33dc0658071040e081481085b30582343c7ad845304de1c94079877d0fbe036c19740718326340c0c78cf700e2033406580c5017e072c67e82fd115a068c48c830f134101c670a807085eb114468740718302032c62580711286081c626820b19f2395c67e82c11fde343c042826919ea3e1406e818f06ce1b8a038c0710322)) (q (ReplayFast.packedGroup 6 0x94038808f1ffe33ec3358fdd09ca33f41538fc31a0209d46878d03203a099c3c98f9307921dcc25a82c1058e3f82272c0711ad2400a261c4431c2a312c4d080611a020d3c681901d058e099c7c98bb8898309c4385442984e234f2200ce15189626845bd43c7819e19ac7738d0085f70fac03c424987e23ef468a835d00f218bc3788783082906061a98d0282b33f747e18d0f05f633ec2dc8d070b6606042c38d09089a021c037826d1c2a312c030807113420f1c138900305420a9c22d82490cc2343467c8211007a05646858f61031604dc67a415987ea16140ac8078878f26847ee8fc31a1e0bec67d85b91a0e16cc0c085871a1238546258cfd06b2341438480cf1aa90d662ff844d007e0fc47de835d1a263eac2d08ff083030f8417d8cfb1fba3f0c687826d07f634141ac807100de400c67e8e15189600fc4d082fb19f6111c0c0808f01a209d480f80748303111c4d08e15189634247de835d0bfe10540c087a086b3116c22a8d0d1a12021c0e7c3fb1a0a385462583cd039d0bee2d98e1506fe312a170c841040d07c67fe8cf4829f08e414b410588860f8c31b402f9a0e33ec0178cf9029e0412017c25f00ce268421f80bd004a01c47838d0f08b2117c6848d0d010e0d847eb802f0e1e1f9c7bb8f450de21e4c1e2900709720b04685873f0812312a017c18b19ea38547f68c4b005e39720a7c285029e3f92062c2851a1e1164684845f1a1a3f5c1b080870372019c4d0843f004a01c40f881c3039633e467e825d047240143878f771b4a3f143c9891f078a0f1c300900709861304262873119ea0bec170402180420312091c37f08b633fc1ac9037096a135c7e38cf5177a1bc47b181228413268413f82790502340c67e8d0f0312021481041238412081c160827f0246062468143598802342c1fa89a100660d641b583731a0a34242208c4d1afe33f468786631f5510061ff87ba86ff377416bcd0105820b6c16b82dd05aa33d43048d0286cf085480443458426068c7c142fd86d6068c23a866315e6343a123cd05007e0fd410986e71a2a342437d87b50de23d8c1fa821304be068c01284550b0e3a8438484b51a0a156468684d719ea083468186e7048e047c1a28366848f02c40c1849319ed083667a81890f4d048668583ed1ebe376c68182db19ea12fc0c48f8681e70a042e38c70815b0dac57940a78c560a92012c0ad1a0e110c012402f8f321bec03d4025815a341c0178cfb1fae00a401282471a1e029c6868e2919fe0dfc70a8c4b1bae16cc2198cf501e6018c090820d13420bf439b81891a0602ce33380b286ff091c687802f19f6029c6868025005238547148c4b042633fa123c247041a029c686802506fe33fc090843319ea00bc67d89a101e602b468385b91b96340c0148e150b260d4c0758fd71896115c70682a70ea2084468486610f2e33e43ef8249139618fa123c0ad1a0e00bc67d89a101e6091a1bfc0ad1a0e00bc3ee420d824200bc67d80ad1a0e10cc67a80f31342083468785b91b96340c13a8b4119fd0836090802f19f610cc67a80f301da0a0c13e8d0319fa0624163900c824302b4683843319ea3f7c68041059e0e343a017c02f086633d4106827f1a0606240908cf7020a040c2c086ad1db900be106827919fa0214079827319fe068c2198cf500c609fc68181890e221e941408d0f019e029c686812119ee02b4683802f096a12fc685858902c23bcc68485290ee900be106827319fe068c2198cf504fe340c0c4827919fa021407980ed005e22b2106c12119ee0414018801f004a00a40178205040e170c357416188ae3d5a053c02f014e33ec0b0827f1afa029c67d816104fe10cc67a818b015a341c262812119ee041408180f301da00bc72a87270f3226847c78085010e004c67e8d09079616cc439820d0c2a0b8c34342eb8b66081a0b0cd03015a341c076843319ea058472a87270f323dac0538cfb0316131403180f313423e3c133901a82c3029c67d82c1086633d40c580ad0a8e048467b8105005e082410284e50b01029e1758cff015a341c1bf8d0f0b7210042198cf503161314079807102c2029c6498dcb058210a2200c0ad1a0e10cc67a80ed04e209d467e8d03058e3d4472a4161934205821bfc2eb19fe10cc67a818b015a341c26280f301da09dc4d08d5305fb00bc042808719fa175c68442eb886633d40c580ad1a0e131407980ed03460bf46878d53005e0baa17ec0ad1e0e341a175c085010e33f4684827d0bad05862198cf501e6062c0568d07098a03b46a9412182c20bac687812119f610cc67a8183010602b468380f301da26842218d0114de1b8c68682c1058e1d7c681416199fe10cc67a812119f6058468082c71a060b041bf807106a20cf20b0ccff03460bf40b0437f83460bac687812119f610cc67a80ad1a0e0a0c68182c708860582175c12119f602b4683840106fe048467d843319ea09d468182c713420baa1bfc9a106fd10a67fd8d0286ff02b4683812119f60dfc200cf0719fd0dfe2198cf5024233ec1758d01058e340c1bf80711cb50bae05682eb1a0d0dfe0568d0708a210cc67a8183010603cc07682c113421b8a090c02f02420dfc0d18daf19fd0dfe09082fd005e1de40b042fd815a193a090c02f024209fc7e88204824326842d98d030b86171c09080ad1a0e) (ReplayFast.packedGroup 6 0xf6c2d9803680f3385462580610126068c0108cfb04be009c68384551a12084c22d8d0d08961d7422e8d0f0cc60a6c1a4807719fa01c425a80791a0602cc3618d38816712d4049802119f6097c0d18e151896018401780271a0e115468480870e221dfc3f0821308ba343c3318f89046e116c68680cf00ee33f42b086411a1617e426584cf046501e6049802119f6097c0d18e151896018401780271a0e115468480870e221f8422d8d0d08ba343c36285611f66340203bc02f004e341c049802119f6097c70a8c4b0426068c0308071010a06fc6ba89db1eee16cc7e287df1f2201ac682836b00da161c68883d91a12343c06785ff0cc61f94115864106920c7437a8d0280db38546258093004233ec1f0834480d700fc1f88078806f00bc049802119f6097c70a8c4b0426068c03081ee805f11146868093004233ec12f81a31c2a312c1098433041a340c0138d0700de111c2208d0f1a12023c7494027876a024c0108cfb04be38546258213034601c46a7802f07d6110c68786db0b66009c67e808d04fa03440358cf500da213c01b406d831201dc6814027804233ec70a8c4b0126084c12f844303460fac36d85b31a9e343c1da802f037e009c681828300da01dc67a83250116023c67b8d09030e0d8468686cf0cbe0d142fc874d0f4208ac0ad841880ef062c0598d0c80db008467d80850886385462583eb0126097c10981a3006f01847e74027804233ec04284431c2a312c1f5809304be084c0d180611f9e062438340218126068c70a8c4b00c2008412d828104f209fc6878cfd1a0602142238663006e341c1f5807719f2070c40780270b66190c31f86c50bfe34346848941033a3dd468240279c2a312c04981a30042096c1408d0f04f233f413f8d03006e341c1f5807719f2009c22380851a02048435f85f30c4217d201bc027004209e467e82811a1e033c04981a31c2a312c73285cd1a0a161c1ac8d08804f00841408d0f012609e467e808504fe340c12d80c10346385462583e100ee33e406280270302341a013c3e1088e068c70a8c4b027a16cc6ed8027038601b470a8c4b004a00dc01f80351a0a0e5c0f5413d8cc6053c0ac40c58126008412d827919fa02140c08d07018a04f20c0ce15189617340e781231a1904f66828e151896024c68081a30042096c1408d0f04f233f413f8d0307c201dc67c8447019e01841da835b081604f46ed82db05ba33d41048793078a12d42628d0d0da61eaa09ece15189601842d98815027a1e4c1048cf480ef0214030803d042a08e40de80770de21be47cb8763123e08940798295063618cc3f340c59c2a312c10a8cf903862502013cee51ccd00860498e15189601c40108d07088603142d985c70b96170c68782630cc6053c0ac821519f234044078f5f0a6e0b6c321863f1a060b5467a85f90d8a1a1c0c48d0d0dd2342422b8539004d05660d18e1518960bec01b8009007e00f440a8d0519f21e5c2d881c30ec607a411b8296829f198c2218e1518960fac0d186f10df61e3c3da823a818b00846838093050a38546258071128633e401e821505f61be43b18feb040e031463840f384ba053a010c5cd00421734038845d18e1024e70a8c4b19fe03cc0498cfb0b9a0dfa049ccff01e601bc03882730126111c2208d0f1a1209dc04780d08127024c139818119fa09940428e15189634044d08cff01e601bc0ac806100e23ddc7c98bb9058209ac68782771f86075c068426b99fe05640c08cfd04ca268470a8c4b00c2024c0428f771f262ee416087110fc209cc68080f300de0094038826b1a12023c06882751a060b1c67a812b027a12d426b8d0b1fb23432135ccff02b2060467e8265134238546258061012602147bb8f9317721c3c7e287110efe06fc13585ff04ea191411583271a05024e139818119fa06fc6808cff01e601bc0ac80710162407413a834f01a23f0c15382a1011e343c33082371a1217fc0494273830233f40df82651c2a312c68089a119fe03cc0ac8061019e10fc22d845508ba34346848d0f04d604d40c58cf484d717fc04287110e1e1dfc7e2863f1c06198411b82a48303385462581811a02084467c8cff06aa10a20c0c9a119fe03cc037815900e234041359003030210fc22d845508ba33e46868d091a1e021c68e826d1e8a0f1a135cd01134233fc079806f02b201c467e808504ca35cc7c98f4504e609ac068843f08b634341e3c135192233d2135ccfd011e21d41358d0884e733f404289a11c2a312c030827704ea343c681901d204109ae2e085c50c2e343c2ff8876830333fc079806f1c2a312c038900309821d6422a86611a0a342401f83f11a2903ce1e38d0702b23854625807113420fac22185591a123fa43c987b101e633f404690031ffe33ec0c084e50cc219a42388d0f059609b42008759042233e20c0c06b19ea385462582730dd209ac0c0427383120602079cd0702b209cc0798cfb09861c1a079c21f1a0e056470a8c4b0ab234247f487910f3e0f1c038860701e63ffc30b8d0f011609a42ff877519ee1ba40ad88cc84e7087c2ac8d091a0e385462583eb078e01c42c08cfb0c0e09cc63880f31ffe185c15385e311da343a2c0c1591c2a312c7f487911efe06fc13286e91f863404687901d1c0609d47e545599a0e110c70a8c4b07d626841e3815900c2))))) (q (q (q (ReplayFast.packedGroup 6 0x5627688e880230c1c51b400f888a06343f34007850616d2002c0f902f5000e001802101d62d8467f4003886600840698e151896000c0078005088a111c0038d0d1a1e33ec1068d011eaa340a002c02719fe3854625821319f6009c67f80031c2a312c0028298801f000c2218d07016210cc67a802101a602f470a8c4b0582111c2208d0f1a120dcc2e28af3206e341425a8d2b1c75001e2218d071c2a312c22284471a1a343c2ea8122800b070c01080bb040e32fc2e382f51a0d000e007800319f600147e880211c2a312c79b836719f1001600280790df21d8c378878f1f2e10cc67a818b1a1a003c0018cfb004e33fc00382df05c60044683801519f23f4c01080d3123e03cc2fc86610cc6196c6874015804202ec05b80b5004a070c03b8d0505d60412008c021086633d40c58d0d030633dc70a8c4b024606b42e84007804200142198cf5030633dc007800319f6009c67f80d301763854625802500e2001c67e8ee31fed001e33881ab05510016007800319f6001c2198cf50042034c70a8c4b00c23d84002803d0dc633e41608036800f02147e94003801e34041a88e15189601c40038cf90376008406980bb001e004400186f11eb207e4160802719fe3b8c67e81fb086633d400a82a903ee060c67b4007801e024c0364003802200840698e15189601cc03c8003000d024e1a88d0080db009c67f8011001e10cc67a8021017638546258071002a001c0c58d0d00f21bc437d8f590f6a01b46838d4f1f2a343a036c021086633d40c58d0d030633dc008800f017a02dc05a8e15189600940d6806d012634142498663024a1b9a049c05f06d600d40dc81c903f613542d98c9c80db10cc67a818b1a1a385462583f107ea01b46824079804210cc67a818b1a1a034c70a8c4b1c7601ec6828fd707ea341c036c50b1a15001e0138cff002210cc67a802101a602f470a8c4b00c21f9c7bb8f6117ea1bc47c98007096a01ec0fd83e1077a16cc1ee8d06802b10cc67a802101a638546258085010602bc67e8cf71b423d3a008c0211c2a312c1099008801f10cc67a802101a602f470a8c4b00c2340c0c4801119fe003c67d82c707be005467c400f802233fc0078d031c2a312c79a8cf9007a00841bf843319ea062406980611eca3a8c0e68cfd0b96099c7c883708023003c70a8c4b00220854109807919f2070c67d40118042034c70a8c4b086633d468181890022358c67d4011801e38546258011007a33e401bc1c3004202ec1024011886633d468181891c2a312c030802101a63d840078d03086633d401080bb010a000c0088cfd006e33e40e2807900da1bc47ac80930a6e33ea049c2c703f101e601080bb1c2a312c109820519f501b601080d31c2a01cc6254037801e10cc67a8d031c2a312c10a803719f60b1c4364037a032003e681803719f601e40498d05004a021467e81cb010e342401080b71cde33e400782c1086633d40c480d31c2a312c03680b319fd03162c48160816704747a68ed6812701e40078003058210cc67a81890042034c70a8c4b07e22cb403a4079886633d40c4802101a602ec70a8c4b00c21f9c7bb86f10f2601b403c8cff1a0a01ac10a8cf9197e250c68385b3020901e62198cf50312385462580610042034c3f386f1017a02dc05a802500da33fc68082d505ba01dc67c8fe31cca341a03bc1c3124901b670a82d7189500de160843319ea340c0c4802101a602f470a8c4b00c2358c1ef821319f233fc00ac0370fce3ddc37186f11f26001400a8e3b00ea07fc68283eb0b661c246834037804210cc67a80d31c2a312c042800f19fa04743ac8f011a0a1bdc71d402f89e213dc5ae402781d600860138d07006e008422d83cd1a1900860138d071c2a312c049802119f6084c01b802f19ea06246818071030633dc045806f031634347498d0f0cc61c5467e806d04be068c03b86f10df23d643b18d73052e3f542d9823719f23cc481b402f80da00bc0138d0700de024c0108cfb04be38546258213004a01c409582c100ee1bc47ac8f7303f207f467e80070b6602347508c9d01a23424682827d0492343a03bc06d004e341c70a8c4b0126008467d8213034601ac03d8d0507c20dac1eb406d804e341c0378e151896024c0108cfb0426068c038806d1a061c5467e80770b6635cc7ac86f100f213447bd8d0a80f338546258093004233ec1098071004e341c037806d1a061c5467e80770b6635cc7ac86f100d634141e8803719ea060c0c58cf71a1a022c26984cd01a225f4063407780da340c01b80271a0e38546258093004233ec10981a300ee33d40c58d0d099a342c1fa807b0e12091a03bc4b5005e009c683802119f6024c0d18e151896134426b8d0b1a1a0fd42c284d9068a34243d8846f05fa0b2a036c037004e341c0c4818d03e100de01780271a0e01bc049802119f6097c70a8c4b0426068c038807719fa00dc682803f07e201ac73386f1010e00447ac8d0903f2115438a8d03058e1c1a01bc07719fa023401780271a0e01bc049802119f6097c70a8c4b0426068c030807106d600dc7bb80871a12115438a80d11a0609f403685b307aa0b641f0873c80db009c68380871a121154384403780ee33f404680271a0e01bc049807100da00dc1ec871501a20f5c681827d07a900de03680271a0e1154684808700f2) (q (ReplayFast.packedGroup 6 0x145c6108c3d18122ecc57784810d3a02cc61a86270bb63b2c62040b38a2e146c28e8bb305561a142c787330fde168c455837d17b20f34258406d8a12146c39e83d7019e2a7c341867f0d0a10cc036406f8d221a2c573406d822a0d5403785090a360f5c061811108b6033c54f851d0a2e139c15583b501e60484036868f090202cc2518bb507be155431384c7175e22243e140b386aa145c28d85090a3a01bc1eb80c302220454079806d0d1e139c090845b019e2a7c15583b509260d5428b851b0a12147403783d70186044408a80f300da120434784e702420f6c1558685092e0ed405984b106fa07dc5f7858f1e8d07de31385db17b6119c62140b389021a3c2aa84c70f861f1c3e88823109635842fd8ecc80db139c09083db0d0a01b46058b970d1602cc60186270bb62f142338c06816710044ef406d87ae030c342806f00da1a443458ae717422ccc0598b7480db0f6c273868500da152c5d084b106fa11ac60c85db13be3042036c06d174211ac2328c190c462f32036c06d03ee1bbc5ce41f78bb618945cc8a0d1b4e26ea036c68508d6119403685db0c4a188c5e38a111b4e270a036cbc90c4e12c40368c0e824304846028b9b182e152c14f4121876a1a3c240841b083230fa079c4e7092e0ed407981f7187a312424085490d2a131c3e287e31af503ce39e83d708b6232427382ab076a118424084c101e6048434a83a7098e2f643e18627111230d2260c06f07ae030c22d8461019e2a7c27384a30d0a1a542258bbf166602cc5b244a385560ed4249c2350851118659783051521112e572869d15f510a62408549098e1f0c3e888231d9e17ec3008e7a88371a3c2408549106d10662aa8836874f12041d343df97662e5c5da8bb1170e1a2c2408555074f1f4c2974355822a0d54284851b07ae1cf422d88c9019e0f6c54f851d09ce0e9c5d68b9517561a3c1ef8619174e176c5d28d89137a078453143df9192112c5d486ef174d0e9e1aa806f0a12146c1eb80c302221cf422d88c907b6147428b84e7074e0f7c5fb8c210832186430e8429183d10664648685183a10642ed86ef183d106660d8f6f08030df425843df8a12146c39e83d708b6232403784e70a2e147454f80c302220d541ed83a707be18642008509119211842738f04880323243428401083202cc6fc44199856033c0618b33083608d459c8aeb064e3ae42ff8e6c8803030c342846517a602cc599841b16722bac1938ebe87bf1cf41eb845b1192033c54f844b07be11ac61743df8e7a0f5c22d88c90d0a0f7c31384b106fa11ac6148bfd1ede30921efc8c902090e9e6008c3318460e9c2358c30874f139c3428619185a12c41be8f6f0bb6309a1aac06f0a12146c1eb80c30e7a116c46480bd019e0f6c54f851d0a2e19fc20c83a70dae112c1aa84e70852024c1ef8bd508ca308a1efc355092610042ed83de8803176c20044938a9a11945e144618d1e1a2c600444b8d0619fc34284338c3e3bb430b442988d6119c5e743a780de142428d83d70186044454f873d0d060e9c30f8f110c2d0e9e03785090a361cf41eb845b1192147428b84e70d0a045420d83a70961100660d8387179d0e9e1be83a70801106e06680cf01862ccc1a3440197f60f7c2008c0117fe2fe434589de822b142428d83d708b60f6c54f8c6c8223044408a80348833232428e85090a2e139c33f86850c4e18741e684b101660df459986d117f60f7c2008c0115c22ffc5fc869713bd10062a68c271ede30ca1efcc1b01e62fdc7b78c1c87ab049c2ce43cd895604540898d87087909262cd824884e71a4c13943c78892357a1e0c42d1d290e962218734872f092c640430d846e0c321bfc0d51d650dc601c8f2086cf142479443598972347a092c17d024904f60bb813c86af10fc3864355972a2eb42a68ba2869f31bc703434581c61cba192c0e31b59016e02d8f228637060c77b4301847a3bfa17ec05906da10dc1d642f58a7a3be213ec27d0c2634b2175c67d0e050b8e0c686c511bd0b7616e83e915950b7667383ef07ea336a16dc27f04150b661c584f71ae10b2e1658a548263141c0988f2a85af1dc416642d58d363802165c1a7104d0a96244897a853f13ec7878f2685371a4c31a86650d8d0a667578efb095d0a5e1ca84ac852b163467742798a1a138a139c5910c7616f2135c0d10ae611842a1426783ba077c55442498c9a185c123c61f060108ee0428f9a84673df409c422b8c6a17f442485bc841b16b42f842098b1a02da103c69f0ce504c62438d43095a01741d6836b026213820ffc48f083507f63fc8cee83f70ed427041f9808a0e443c6809683ef30542848bf283e32e245c78387178107be18289a4835b2c641828a688347068c0d689c683d3024411e88c2839f04e41eb41cd94ce06ee52e838b14bd06b64dc81a3070a26fa0d1c9b71371067631886048303017c7dd417b8c8e1aaa0adc7490da90566078835e829f02d405f81b6827b03e40b4412581c6048e02a80a082431474622411d91422b12082cb85160a2f42079ca2d1889031e3f5876711fa169205bc38b0b4502ce1d284b081630ccc1e040af811e115c2514093983e359c61840798cfa1a141734077853e0d5a038c08104ba08f47c4406d86fa277a01bc5091a8500860108b26804f1c5c086402589ce3c6a010c305150d) (ReplayFast.packedGroup 6 0x98c24941e9850a07a2200c67d08011c1e74686631d891c0e544830b16d11be64f682a514e622d454b46118c22237452b46118606184237acb6f06162a72377c65316120c1452846838d06247418389268dd313dc2768a868dcf229418988f08c6f18dc4978968852f146c257851b052e044236dc8db14a51b5e182830b16151b464fb8abe8d972fc427b8c3a8d8f24e45404315862a27fa362c6c5060e0c144f046c593e20c4450f46af96b60c6459046ad9f7e0c3470989e485c7114c1714683862a0c244f146738ce61a0a345ca27060a2b02341c9ef060e28fa01bc111006d199633289708cf7402c24186d084f304a413c4673862227f20f7c1ef132919c60cf857c8cdf0e7457e466d935e0c2c4c7466b94960c0c5194669964613c459245999c22292a017c02f16ce13b45af426b8b3209aa332c31314c9196e05e80cd036d194e181830b14710b8603c82e08c9f193c182831112f1193e4c1830712ed192658682ca8c8f265c18589b48c870c1459f46418ca619440684637861e0c4c528463387a20d9a30bc38b05a5140e28182aa827304e441945fd8bfa204a30acf150da518163f487ff0c0912062408f4a8c1b170c257460981763baa303cd79095e12340bf443386a610ca300cdb51b2e085463d433790f60cda2fec1a71041167e2cf89a288031a0434284008ae725bc1898a5e879b15cc1e644dd8ae613722fdc5731c550f7e2b983de80b715cc02d44338ae610ca088c57302210f562b983d4815f15cc05745f58ae639ba003c573000d0cde2b983368be715cc71445d78ae6382a1d0c573074117562b9888c8b2715cc2c945d38ae6174a2e8c5730e9d172e2b98e9281a315cc06840358ae600d22e1c5731da116f640087f68b6b168c4b083131489168e185830f1255127e1c582d90cda19bc24f85a28b4f254c69b45a583c2352211ac2351e1a09ec369459f860a261a2cec1b91bf5161e3268c6c873315cc0448faf006a3b441cc84ac8b0303ac441457586b60e422b9c5810ae615d22c0c1a7112d15fe0f98a6a8aeb217442a457386120c4c4474565842236720f5c1eb1b91158605480748ab30854655454383d6371a059c27b016514fe29f8b1508d22c6229fc46508d62c7a29cce170d7e3872297c42f0c1d013e027807e8a27273c51e44e58bfe3a0226ec08b110907360e68a7f070a29ca11cc2391a451306260847280273e1c009874486f314e422b837889b311441e444c78bfe0f02261c441085e11bc260cfad013112c61938b0e894712fc25d8e9083d707ac26284bb1d6907ae75b84bf1d79079631789dc80a3070c02881e50c5207aa230c443088e110476340f5808205bc07a444b888e198c23a412191de0c2c090441f86120c1449f4265837e0994113441d88b2393a1e6c08d0a250ec60418842874f12ec18d43478b1a07842d3426b879a3bd2123c31306223e720a9c053076101a60a9844b029204cc123827f04d606d403486810d0619ec61b82e9067d01a60a9844b048e09ec141834704d606d430d814b0266052430c841d0bde01a419f856518d901a60608069074e1abc03e85f6883b3bbc717833e868f167c20f861684d7054c225824701ce064c0db833504f60a0c30d827f019e052c0a486190946185c135857f18c623842f7426b8a82366c33e86c10bde1764201873c848f04cc0a480e7032601a412380d10c3e21ea123c0690186107413583470a8a01a4175824708c1128e340860d0a89124e223880a8897054c2254461818610742a185451d261a0430b444b8c3a187c7b3813f13d110ce3698e290da910a6781831a8837021412e8f76883312e425d8dc28803073c2ec419b8336059a1efc487006e14241b3811106d612b2016c01d0059045e0188023022d0f3669a8d64874f01e413f82ea86ab017c2d88f8a8557121c256429f8b821c22111c2a704b107de73e86631d3d0456247811482430c4c4b141158a7e123c6cd871d09b904165058abc816719fc342832e812721c4182831312b501be2ba822280db145c284851b0e7a0f5c22d806d056e1a0c54f81d10c2e02cc090806f154a139c28b85090a361cf41eb845b119201b415b8683153e074430b80b3024201bc0108b13076a3c9c41687c1152a12042aa84c680df0f6c39e83d708b6232427383b5022a189c2ed810500de1ad44168ed901262b442328ad4812723245498093064e2c5c2328b1a81271b2c71286c9012618c45fd41058836041208ac73d07ae116c46483b5022a1a3c20d86b5105a3b640fb829f15720c14511429f853e2cec51a854d06221bbc4fc8625166d0a7e76c8a9b064e3e820fbcbfb185a2ba459a83271e3d045603781151519048633f86d0822b1a1408a8a89060a2ca208ac9df06fa0ecc079c0f314660c2449840f386260c144a740b38a12146c39e83d708b623243418a9f00da074430b83db056e02f428e84e705560ed405980f3022a2eec5cf81f715a50456284851b0e7a2a7c1ed83d7017a116c03681d1056e1a0c464861701660ed4273851d01e60aac08a812108ca2f2c56d81f78d3a10a2090c46517c10456284851b0e7a2a7c1ed83d7017a116c03681d1056e1a0c46486170166139c28e80f308d604543118c46822b2a7c1eb845b07b60aac1da846108521a74225864915f103ce28e88c9153102ce28e85090a36))) (q (q (ReplayFast.packedGroup 6 0x3e0413244118cae329c1078cbc846b181446b41d383a608d219ac3351c6905fe208885f0b7a34620b5c17f02d62f9a2cbc48f11c9156671b86588a1f1a543498c0c8a1b35146998c591a7e353c69442fb807a0bea281c66909da13dc593416b80b205aa18cc31915762b1a14cc191053113962728327063e2bfa272cab5063a2b0a0b5c17f014602e40b54319967a2ddc18c8af0899302ec05e865c823b047459842d78d2e1b2416b8846823b047419388a1160504562b18114894323cc47c890f09d22402242c8670a810cbe12c861f065d0a961528c5c875f17044fa403180620eba1d6c3ad08ca11ac4e443ad93a2119c4e242d985b2328a1c6c1570bf90e0602f83ac85b30fac72242d385a6353464f82131c390b4e71f85591c1d0b161d48156856b3824692823f1c610a9615a821305490ad673084e51d05073e2e481ce800700ec01c8002856732d467985ff19d50ac66588ce30bfe33720abc1571ab50aae3db840f1225055e6ab8cc682ab033c7c64121842a1c2a00ac015024228841828ab282430c2c025c303143d005632480150d5900be28482aa802b18ac00a82b1121100563148015009600bc34886b7105e055c312850d02aa128418586910d6e20b476c812114f225fc53b41218d221adc4168ed9105e1fac7b4812112fe2aa20abc7eb1e3a1cfa090c6910d6e20bc3f58f691a8100be158815702420acc264802f0b6a18842338ed2805f177c2f486910d6e20d43fd802e856721e43488616856306a4025415780960054281837d1e3a37840ab404b8096242402582b1002a3c7448584f71299012e162823705620054348812100960c3c18583030e761adc27d84f7106a168c43c87fb056624dc2ef86e70bd2245c68c888685671a4435b882f10021fac42985a10b1e0b4c46b82d9071a0e0415a404b858a012c0abc6290991012e16282b10e6e13dc43c84e70d221adc417815705a60df46c5804a82af0c14440404b82420e043f588d7009608dc38788010fa224a444a8a4d08220acc24281571db50b1615880151e3a0b1418585970c52143a2cbca6d09ee29c2287c6910d6e20bc3f584a109ee3da437a44a186060c2c51842c58562005478e86290d222b2435b858f105e1fac16284f7016e2d4a162c96514910ac635684a1058a0ac4185873b024211a444385e908ca16d2158c4a1046e0b14158801485b314243488d8b06fa0c2c169887e85633b5441788010fd61a44187830b0606048431b82b110a6163c16c89df1b12143c1be804b0702362c15ac93308220ad415944a18c520b1400a859706060c2c2508a2e8b2f0c0c1858f1d1461128634885a70ca50b16356862905890e8e4628a4c858b0b1400a42d990f2169c09042c58dde1a4435a882f0fd60b62159cd171bc633541348b90854b332c66785ff195d00563568629002a0a94162830b05662a242768a7e85671a442c78edf05a6012c35b882f1002345c15981a907071ba453d84f114f90ace34886b7105e1ee4416830f10f2214c1598930858b0b1437742b388f20e0c25082b30dc90b161528691002a0c2c18186ad0c561c52152c0150b2e0e8c15284e70d221adc41787d1022612cc1be82d3058a0c2c38186f90de9165e2ed8597002a06a438e45db8b2e145c348801513be0df425981131061165e1d980150b2e176c54e8a8910fa1a4435b882f0fa21be477045db861600522cbc8310d22277c1be8afd1dc10ece31286ac874706a441842c5858a300c27d8b98858b13cc2fe42a586160c3c39d84f1126100be1528313005e295a00ac0150e690ac62da85970c6d0a9648d896d1a3225aa017c9851a32294a00ac1a9054a00bc34886b5105e1ee4158801516be2d9c5a48b9316a618ac5214015802a189c152802f056200541d185990d221ad441687c1106a1fec41787b908f20ecc5c982c516ae176c3a743b38e9229142ed82ad0ed22d2a1d1cb450c4211ac5b142b1802a0a945c6859908f2177c1d1847914a60ac43b443a38bbe0ab41828769161500563ac82a5005e1bbc34886b5105e1ee43f588d7002a0af41828b010d6a20bc3dc85a709422d42152c69107462d1c4518afd06fa0a943f587d1117e19ba1d1c1130d221ad441787d1076635e4259837d13be19bc3a2862107461d4446747458d221ad441787d102260ecc6bc84b306fa277c337874516dd19be4f6866f16aa2dbc5b488b516d90ece28d874516920ecc3af86210eb91d7e315894c8ebb2dcc2338b5287672d241d98b6e8e8b1d1431087510eb318ac35647518e9211943a7c46b16b11d265a68b428e8b17f41d989210c4a11ac5bc43b38d221ad441787eb0b1e0b4c6f3837d076611dc35689590c56291a39fc50306fa22fc38e473b861e241239bc8ff12cd0ac615682b08e6b216c412473383e6294a38ec30b10fd1c5651885a7145d1c3e18988ea85b322fc1be858f0d221c3c35c87151fce293c52382d914911c564d685a713551c3e2c7870f1fce37a4523470f9356379c4d4470d921a26c40ef89e4802b292c523801514911aa636b8a5285630ac451545979bce0482264c89f14a10b1623c86910b221da41de85bf058a13221bac3db06ea12b2135c59704d5127e27b849e81eb036407a444b81be112a180c0d5060106660cc816680df1aa4037470b80c23d82098c6a3026101c606b80708927) (ReplayFast.packedGroup 6 0x2040738ca300c203ac71c844500e2027411b8243047a3824718827d1a5a39342fc82630cc6124c3f6855119da1eca04ec0b9017602f42e88d2501ce328c01c806101d638e42c28e49088a01c4069860f0e021c143c98f910f6a0dc403184710cc20a2441d854f074a0f2472185b30b6210142f8406b81d638e405c80bb017a174469280e7194611140388361085e01ac29787010dfa1e4c3c18e5d0a92104a035c42f00e2034c05d8237048608f47048e311a5a17e420a87a10f063e443d68371051a11c2007ce4b001e39140718d2501ce03ac035829f1c8d01ae0738ca3007203ac71c806b088a01c4069801908de20243d78a590dfe183c11b823d0eb100660758e3901ce328c2228071017a10ac21880e51c8638c41b68cb3084617e400c809d0e99006611e825d06da019c113891f0372006470485f5092a040c20d81870316376407f8d9e82071e4c1e284c50b9e03a60968d9e81cb10ac218841d06da390a035ce4d00d6040a070c071013b3e441bf406b80e2112c3d88f9101ce1d42031cca314b20bec704400f9c96111400781991c8e0dcc0748d2501c203946518e3904c609740318e4d1c621ec420e8f91013a10dc13e8e4314b201aa074ce4b001e0664723844500e208d438087051f221ed40318e3901d21d4211ace4b001e1da40cc8e47088a040c1b9807104c609740318e4d1c621ec420e8f9108560dc4143860e83331114038837b0f621ebc7c8878b0f3e1bfc0cc8e3901ca03a43a88d2483330984131825d1c82393411a8d2506ee1d5c3ea85290a5605b40cc8dd8846b03846518e4d00e202b4721803f085a01ac1ae83c10726085411a437b80e2034c237842f085a349472180e51c72098c33c400f801e02ca031c07101a611bc215857b00e2034c23a844b0cc239342e2837b1d42165c264400f9c96111403880d3017a02040078d9f00c6062c3f387110f5a1f84237842b086210bc7218e470af614a42af84b509761ce4724400f8102392c22280d3017a02ec05a80e71d4a328c71c806109860ec40078dd9075e390233cc0ad1c990ebe07f8ca3007238e403880d306fe1bcc37d86ff0f6a0ebc6d544c380e2034c3d6846f075f112c2188e4d06ef02b4721429f994600e471c844500e202ec21784c3101208dc11e837714b101c60388e4907ea1da2038c761017a01c42e280e70e9d01c63b080bd0ece1dc4721870906d61ce414f85b3075e172426884cb1b3e039c038810381d638e2038c0710167038c69240719c9a198c13182851c96062c031844701a602f40408c9105c61f7c720863f0bf202cc7188c5d00e219e40818a588ee30fc43b4c0e719451d9e3b0850b1c860fc43b1c14b19451d8607382d88ebf04ec6cf475d9b7a38c21bbc3771c611d563aa8dd8808722ec0218237047a38243acc27d1c611d461bf8ca28e9f328c16c83f10e12390a3a4c69f1226404c369454388220b4a0f5c1eb0a851d1629e8e72810b0214719473f8a5215da39dc61b05950b5619382d48e6f29841828b168bb309fc2ec46078a3a181c428473587d607220a7cc77029d1c766288c55041e314a386c5170b15195e0778d8c8393000c03a41038d0e072408185f48acb019c04384491eed077634b89b114a20774502416b9af212bc259848d02d5005631b801489a7134c41944d589aa134c0e4440f8b8a103a20dc0d70835128e220842d1051113e7b1878f098a113c5b58d9288333a642518dbf097236e2208c4190aca195c1078411097e31d232bcc9b097e31ca2b2c657042a084c6a841938326065443744198e1a12fc6ca856518f107ae20c81ea8e2b26644cd470f819e3fca018cea31bba096200fc01f00611c362088e188e170b6c7458f1688a7114c2288ea68df3117c80a45598ab2244a2f4cdf71afe3c5a299c533087908ae349822a83c70a4c14589ee83bf077c2f4898083bf077c0f1899485c31a9417082288dd30e24536441f883e2904189895c8dcf11e434c87848db7251c55146d7954620fc54246c99a4212b235ac1290d560ccc7968ab700f238f478946978b421c3234ac7870ae91766067828307ae1762348c51b0226181a341c6d70db5194e315866e89ef1a0c27b88d311aa194a341c8991116194a337c6370d590f3e2fb85ef079e102a334c65d00b5140e28183828cbb00cc44d4637834e18da329ca3709ee28c2324c62b048d18de123862b073116f631281e689df0e7c259446583e62a9a1ccc46510a100464fd8010804b0094277405580aa0e62171c26f05c5169e31b88568b47168c260c313098111960d385bd036a169c0da85bd0c920c4c18288631232252c23281e1129224f42f189568c9316f41a78637860a0c4c4aa45bd8b7a069c0da86250c6e024c23488628c6f24b41848a2e8c430c4418289fe8c2f29d41c58a808c0b11942fe45e983c227ba0a2c1450965176e0d482468b7b069c12345679e3a242213cc5670ef6171413c434f8c520d3a261c0d909850d3e1a786ac8b6b033c79744f389e613c427d8ba089e713cc5da434f834e0d3a279c4f31815140e1828502802300444f545a781260c4c182886308d2252a2d1c9170612260a260c30512310d3e3148247848e1a0a18ac0d909810c1e183831512bd0c1e18383091245088e0c5834e83ab0754343408d811a022405a80c1044507560ea85c284cb)) (q (ReplayFast.packedGroup 6 0x110c05c4037808a390c0a18e49007e00dc25f80b8806f0114721805d006e040c72280e1030637640bb88688207011472183fb007d03860a18e49007e0f8400080e10de204fc7d18ca281c31e3c7b183c5002e047a05cc3fb1c8901160228e4b088a050c7248585025a367c25d80b90316376409e85290abe04fc3ed8ca3017b3e4472940b9808a392c0a18e49025a367c1d38f010dee394c0c04045827e011204ec723063501160078037007e050c1be812d1b3e3924651840b008a394c22d86f11ec61e0c04e8dd9063612d405c8eef0942045c0708482817710a41d2404f801e10ac21881231a4901160b6817d008900fe0a1803e808b0efc692403f807e390c724817319460fcc01b804510560c2c18984f9034e15cc49a8972808b00fc721800f1dde0114631804f017315dc2948ca31ca61bc43c187571c8e115c6f740459c96318c022406b809e328a022ce49007e390c09f812d1946367c1f984bb0e6d00fe0a180451c9200fc72283e900d501160a184b5008a00fc72280371c9202ec65183ed017202f43cc86fb01f70dfc7da8d24817b00fc7228e5d086a391a05cc03f1c8a00dc716836d1c8e02e405e40bb80ba003c03f4045807e391407b80f91b3e376402284b506363c044018180808b00dc00f80f71b3e00fc722805d008a392429386bd0b5637fa022c00f097e1cdc1f680ba807f00dc02e8f7106d6189c1d54037807e39240228139006e044c332403781f63914092836b0332328c06e803f1c9201140968d9f02721614725845b07ae12d40818dd906363c0437b837f1e163494704808909aa00da092c199194600fc724804501f639140968d9f0272125c7218d8b1ca61bc47b180e5024a12d40b140e59ca61bec3da86f70f9613f425184b501c906660228173801e013a09cc00f07de0fd47218ca300ba01fa07dc12d027203ec25a8d9f02e6060609f8ca282e7200c7808163863604f46ec413981f612d401f8443076a003c468812d1b3e138c2b8856d01a2096c09f8ca301ba1d2c6ec810382ee363a07dc03f1c920fa4022806b81d61cda022c03f1c92011407d8e431b1604e4722840b00d6040a09cc4031946394c37d87b5024a128c7238ea10af617142158e4d088e20a2081c03f01f6362c721804507c2392424b81031c8a100c6518e530dee1f2c27e81258b0a392c22d8ef2820703ec01f83b50e3103ee1f0803f1c92125c007839b09520e5420383fb1946391407d8d2512f6048a07dc0fb01d712fc0744045890e25ec01f80eb1c8a3db425a83e11c92125c00781231a4a01147218395080e328c07dc80301723c043e58e4709fa161472587451bb204b418d8d9e808b0e9402284310d2903ae1fd86b881cf10f4071c62b1ef103860ca8def01a20cd40db403f8a3600fc215850901c100fe2558e4301c6125c2848147194600fc72986f30f1215d41c88e4506ba039639e8e4681c70fc40a38ca281c312ac721849701c239140a3873d1946391c1f8803f01a7394c216835d01a503862558e43092e003c1f1835b0226051c0918ca31a4a00fc729843101a7351c37940bd824a349205dc07f194502e61f68f5306fd02d61a48ca301ba01640078a13087638244e08255049e38e452c8ea91c6102ce13b84591a4d026642c866880e3328c0308e39010202b41aa8e4d1c1229646d8406381b23e6404b405b826e367a01cc447088a39342f98e4a803310c40fc400f801e02f405c80bb0ba203ac6928e390166016c38080b9017602f42e88d2501ce328c01c801901a6154c29780991c86391c2158cb280b702e405d80bd0ba2349407380e11945006602d800f0d0a150400c816d001e02e40b1401981c634940758e3901ce328c03880190eb5016e0318e43016a02f405d85931c7202e42e88d2501ce328c007867f0d0a01c41bf86f11f2e0394215842f1c8e0db43a28be51bb217e400c875b02de35b407d805d006a016c0e88e09123e38c2059c237048608f47048e31038e08c2031c0b9017602f42e88d25086202d42c98e3901ce018c6514019801e19fc34280bb046e08f400c409d827a14a429e87571c8d00667768e30801f02cc0818e43013a02d405e800f0176164c71c80e719460064724807106fe22ec37886fb046e090c11e87830f6a3824718883d1a5a39342fc86130782391a081c09d016a02f400780bb0b2638e40738ca301cb01c407288ba81ff1104723409d816a02f400780bb0b2638e40738ca300e210ac21784311c8e390c1b687451bb209140b9875a80d712fc0978d9e8033039c0718d25001e328c00c80b5017a02ec2c98e3900c701c41bf86f30dfe09143074019816a02f400780bb0032391407185931a4a10ac21784311c8e390c1b6806b1f22040c031406b8856003c0718d25085e391c2188e431d3a02d405e80bb0b2638e403887b100d611a430c8405035901ae21580e31a4a10c4721800f085e391c74e80710896182c7264019801e02f426683ff039e1eda007c0bd1c96003c2c28e49003239141ff806b081e0f742008efc80d70ffc26784cb0271006605c80bb017a392c2e88d2501ce328c01c80eb1c721614724807100d6391c04e842b08d210c400c8e431c9a0db413180ff1a962964081c5b1080a0e0207fc4311c8638e4072c237048608f470481811c6102760358e47017202ec05e85d11a4a) (ReplayFast.packedGroup 6 0x18e0728e490cc203640028d6d0082003c03f836b01d6391c2178441012e018c38283e107ea1ed4651847300a6205c2c28d351c9503ae03f836b01ca392433080051ada010404080eb1c96161422280631f3e10ac651857b00a60ff46c840eb80fe02041b5800f023e023c0028d6d00820dfc070842b0af61d14075407f81ca392433080d9000a35b402080911c8a0fa42218063085610bc723808f06da03dc3a283791dd23764257852901f2328c03f873481f30db4029890702a503de72284431c920fa43308e4b0b0a3e7c23a8ca30f5a113c074c1331b3d03960a5866101b200146b6804119460efc72180e506fe038437886fb085610bc3da8e47011e004c0738e45088611d42c180e91c96058477480eb9bb214a403f40e9889e016a073c3f90e79039665183bf1c86198406c83e105b202041b5850b1c8e0d5c725811b085e1c043828f6b0f6a11cc2c180d51bca17242e085e100db0dac29384a700da1a1a06ac0051ada12d42688f5d1b3d02ee6518e091c72296414840a7814e00146a1800f086e270402c836d0eed029e20285091b01004e20284b5000a35b400980811e7e13447258d9f0316381c78086f706fe1d8a009c013194614240034013896a0db4722809f01b200146b6804100ea1bec3da84430de21e3c1e2801700b6200c7808443011e00146b6800f06363d046c98dd91c82392c05787450b9609d42158e4d202238e2003cd811a4a036404f836d1c8a110c0a58133096a3914047800f1b3e138c6b28457015e096c009874b03123764720853d05ea175400382c8813f39141f482d9013b052c724408187c2003c040809f027902061f0800f1c96020447b809c81030f841b684550e7a029c2bd8529096a00146b6800f088a02ec6cf822308da020469281790e5d02ee1f0800509a2040c6a180530755029e1f0873d096a115400784371a4a036422280811b3e23dc0814081810200146b6800f01de062c6a9825b09b90276651809f07c21cf425a80051ada00ec6ec80a7085610dc0818d2501b2367c0b7809d012d029e2bd8dbb00a9027e1f08f3f07ea392203fc0051ada05bc07886f10de6408c37f815f000a35b40b7800f030e06147258e4108ae17542e9811680f71bcc7a482fe80d70d645f4880c8013003c0048fcd00120dac1fd873d1c8e013c1eb845b1c96021c54f8e4d087e37942d98ca301ba00146b6803b00c2160c007835500d60b8c7788e410f623e440398a5900f6368c692407b862a08dc198406b80120dac1fd8a9f1c9a0f5c067800f0cc2198c71c80a700ab0d3c1d4404f885610bc1d580591a4901161b583fb07ae10fc39e8e47194603740028d6d0076160c0078e4907ea01d437d87b508de10ac21781a90e5e3492004c0091c86160c3b180371c8e00e61ff873c806f394c7ed84a2801300146b680091b3e03bc7218e49006e328c72980dd0de60d7c7a48313021d00de0d484031c8639241f780051ada127439e8e47085a039c5c140098266390c72483ef000a35b424e85831946394c07286fb0f6a128c723837308aa3a842e285e31c9a111c22581b5105238e421582a30c3e108a002c0e9027e328c01b80f91bb2001472280091c86049472984470de239347b183b7096a0c6a01bc0091c8604e4724800f006e0f841f9806a806f0024721813901ee003c01b8e4b032a013c09f8ca3007204946928447013e048c7268257079a3ed43648054806f155c6ec81391c9200dc2c184bb074e1c9c78087cd0dee13f424b80fb030100160048e430272392407b80370b060f940028497095a03f40968d9f097e3b043e4878f1ec6113c72e831b1c961d54723400581ee01ec6928005008a367a002c1391c92002472183e5076a12fc00287190e6d001609c8e49097e046403d8d25076a0024721803709c6158c2b480050176376203dc1391c92002472183e501ee00dc2c18443009e0364092846f19461ec409787931cbe367a02ec3e91c9100260048e450272392407b800f07d201ec3d88f9100ba391c03f8d2506fe060203fc437024501ee0048e45027239241f4844301ee00dc2c1813f1946037407f846f1a4a10ac1bf86f70f960e64075850080bb04e472483e90f2603ac72e4043880e1cda004c181001234941b5813901ee00dc01c842b085e391c22a857b07f604541eb4039827239241fa837f0df61ed437986ff01aa00dc2c1846f088e11047268e47011e010c01c8e38801304e472480f7001e027c09184370856391c220805d194603741fa80ff0f621ebc7c8879f1e1601d403d8e0900123e9c1268415015a0a9202ec05d001e0ff403f413d91ee328a07fc0f7001e048c09c8e49006e160c06e83f501fd04e609e8139028e390c02e84ab06d63dc43138e2c828f04e409e81471946049422284411c963cfc723413d806e051c65185831c8a04e416c844301ba049472184ab027a10ac23787b11f220dfc21d8d24827b049472180dd01ee00dc2c1800f0e5e38b4692836d06fe391c37d842f1cad04e62908036824b03dc01b8583009e394c7ed8828823f3f3465140ff885610dc07f846e822f38c41808e388207328c1fa82d909a2392200dc1831ec6408c3f38f5b0036096c19182c1067a390207bc1a9006d03861bf80d5069502e61c186d6808b03dc7d7403f87f6390a01bc0451c8600fc0968d9f006e)))) (q (q (q (ReplayFast.packedGroup 6 0x35b4077800b1c8e0d84224800f0f221e543cf8f01082a3a5c6c9831b1e8217e41608e4b1bb2390404585cb0033317429d8c570d9a074a009cd9f1c8a002c72380051ada328c01d801905b2004c72e4019994600046cf8e45096a131425f8e4b1c920b642c48195000a35b401d800b1c8e39141b0844901ba01d437886fb0f1e1e0c3da8ebb078e105400c8470803706540058e470892394c06e86f10df60f9c3c187b507821d5c73b80198c5e14a45f58e4c800300046cf40138f2a1e6478086fb0ac2381a000c42b000a35b4077800b1c8e39141b08067010e003c217842d1a4a390c02c834513820c940b68dd90306004c06e80df194638e40a5824b04a239247188e09097e00040de8e788027060c0028d6d01de39140058e4700261c7c7b5872b0aca057c12d852b1c9606542e8845f1c9a098c1348e39049638c2009c183000a35b4077800b1c8e39142248067010e381c6c984bf1c9639240ca814b19460b6401d8075016a006c378400b8016008c00c800b00b6110c00580230086004c72180391946394c3788f631f220374030800f1b26392c2c48161015e376412d808303063dda021c0051ada03bc02d40398296002a011c0131c86002c01186f11ca61d8a011c4b50026390c005878f1ec60e9472284cd01aa392a00cc0391c89004e00580051ada0064692801301ce391400380d902de37640a58ca305b2072437881371b3e113c0628e4a8033002c202800f086e270431482fc8017001400c8d250016013402180231c8610dc1fe80528047015c0b6800b00be37640118e4b000a35b40788e49101a0124389405780323494005804d0046392c72480051ada003c05084371c860fbc2c2849d00ae13f425d80e880af00146b687c900933d8c73180e880870064692800b009a008c7258e49000a35b40078e450972010c050842b086e390c1d287870091010e0118e4b1c92391425c800b000a35b402f8dd901e20064692816d00d6390c053807f0085002e0118e4b081a002a011c023003210e4692402388ae00146b6805f1bb203c400c8d251c92003c0318e4300ae02940518be302da008c651880d02b2108438980a90a523a3a02bc0631c860064692800f046e01ec011804d00ae2f946518e090bf202bc12d822f1c6206f411380bd0e9901ee0318e4308ae00146b6805f1bb203c400c8d251c92003c050816d101a1c4c811861f084a14a40af80a903060d7c6cf80698266328a031c0191a4a003c4e0861f1d39017e00c8d2500be392c29e81790335017e00c8d2502f2017c00c8d25081a002c72485850a8e00146b68721086e390c259849d0b1625d202fc0191a4a05b4206800b01c61c82005cca301ba002a013c00f1f9900660028d6d02ea001a005ce491c8e023c0028d6d194600ec030800f07ea161422280751f3e1bc437b86fb0f1e3d8c3ce87cb0f6a398c2378d9f085600640058e43093a0d6427e8e45096a239c2bd8ea10bf235e42d985c503223934068825b1d36156c00488f50fcd00663ec878f088a1614723845508b2391472684b909b216dc31a8f430a0218e435b855d06c60ec429a400b9c92161465183f5088a00146b6803b00ea1bec3da846f085632cc2948d7900aa328c72483f5000a35b401d80750de21f643c78585088a3e7c1fd8e4509723d0c1e4855f0aba0d940c6822a800f002c71c807b19460064034805f000a35b400380f11bb203bc6cf85b1004e1d6c11b823d0eb9009e651805f01160f8416c83f502060dac1aa8e4907b6065c25383d4801701ec0028d6d000e03bc6cf8019004e018c11b800b07c20b64081836b18be0f5a005c07b00c608dc651801900d2017c0028d6d000e03c46ec808b01de367c00580ed004e0364020800f01c20dfc215842f1f22391c1b685d70e8a07147258e31088a02cc7998e4d1c820634042406980d201ee00c800f0c9501a6013806900c7328c0028d6d000e03bc6cf875b07ea04dc72440078032009c0028d6d0082018c724807b00fe001c65180e106fe1d6c21586f3046e3d24086849700d216c40f64069846e024400780bb1bda0ad2003c019001e3f34003405386da36442bd40078032018c724807b00fe00146b680411c8a001c2158053021a1c4c38d90230f9a01a472584b90b0a13f2034c36d000a35b43a28ee917ca37642948cad030a01a47204053800e10ac00c805300f60db424b84070755001e72284430032018c724807b00fe03640028d6d0082025c38087050e2e1ed4086846f092e13a420380070e6d01fe1f480811c8901ee0318e49003203640028d6d0082003c723842f012e1c0438b810d00f6328c03f83e111ed01fe00c80051ada01047248e47085e01ec65180d9012e1c143da8441001e11bc27487291f9a391203dc3f501c1018e00c802701b200146b680410296328c0318e47085e046c070870107c20b6438b8f6b06d6142c0868e4b092e0354004835507b60f5c29380bb0bba317c31583a880c7052c651801901b200146b680410122004c0738e4505b21cd403d875a803300146b68041001e390c1df87d519461c0438b801907de3924031840902160af470440199c860efc65180051ada006404e4063800a35b4077875e80331f54380871701b2127440680170031009e06c80051ada01040728e4900c6390c1f7849d0faa00643808017004d) (ReplayFast.packedGroup 6 0x7cc4ca400f850208a2002c00513ad002e0d88640800f321c6e782131ba1001631a863113a900060038001007e003c724800707c200146b68013194600ec0058e47093a034a007c00707fe0002003c0071c86004c651800987e217f2003c0051ada004c651803b00020dac00384b507ae2a7c067843f08b6393472580091c920fd42c280231f3e198433181a71bfa38e2004c00106d6001c25a83d7153e379402181370002116c725801319460374726843f0b6601840058e47010e367c0c5800f001238e4331826305c6238c3718e410d860b040aa400f8316004c65180dd1c9a01840058e47010e00146b68e3118ba02141348f9119223ee44cf87df0f3e3a6c31f855508ce105a004c00108b6392c6cf818b0026328c06e8e4d019a033c030800b1c8e021c0028d6d00121bc47c88f632042195c72082c105c90026000845b1c96367c0c58013194603742d980051ada00ec030800b1c8e021c007899f0012390413782e30cc2119c62f8397046e36dc6924009819e0d4c6aa4007800a35b40098ca300c200040058e47010e003c0568e4d089a037400480070a1613447258d9f01aa03bc0c5871f1ed6313c81080850dfe096c1318e411c6238e41a982a1046e092c2978d24800f006400480070016391c00080ad1c9a11341b58013194639241fa801b1c9616145c380231e3a013a00dc01300120004002801a803300240098ca301ba002c7238001015a393422680051ada00ec21580191c920fd403a86fb0f6a11bc2c28e4b0037135c0a840198026328c06e800b1c8e00146b680610002021c007850b09a2392c6cf80d501de062c7b58c4f2042096c1318e411c720d4c31582a08013001c00080ad1c9a0dac0098ca30016391c6f283d70e6e17242e0845b07ea392c724806d008617842ee851d1ee204dc02c8d9f1a4a062c627807104de1c3c1a98e40800f00040098009001600146b6856b122a006469280070b5a05b40b7801f02d2376200cc43b000a006400980010013002428b80448033245402a40138002009c0008403000a35b4721800b1c8e10b40a58e49093a0fbc00985331705004e0a580050965000604f80010026037403440138016391c0098e451cba1e6437d8001000a35b44cf80688027391400c8e490002004c0998ca307da00146b6803b032212d40058e4708920374011807509d21bcc7a4801b0256065c0768dd902e2043200dce45003239240008013004a04cc65183ed000a35b401d80dd00ea1bc437986ff0f0612e472584b50036390c09380371a4a10ec1a2403780020644722800b1c8e00146b680f5085e37640b283c6804b391400c8e49002600040058e470892160c1f480690047002c72380051ada00ec06e803700ea390c37d87b508de10ac21783451a49006609b80008027000409b8013194605b425a8e451c920fb425c8e4b003206a472280071a4a016400d8e428033391472484b91c96004c65184b5003206a47228e4907da00040c88023000204040028d6d007605b40058e471c8a0d840338087000e349404481791bb203c406e801b00ea390c378836f0db206e401a40239c9205b40128eef0aee001c24281791a4900660d384b5002639140d4816d0002064400580191d5e04ac0cb80ed0a8a392425c8e4b19460fb40028d6d007612d42bb8eef01ba01d43798f49021a13a427686da803300040098e451c9206a465183ed000a35b401d816d0016391c1b08067010e049c00c80071a4a02240bc8dd901e2102c06e836f00ea167401a401982da00640038d24803300142578001024e391472484b91c9612dc25e801319460fb46b6803b02da12d40058e4706c211240338087011205e46ec854501e215dc777840b0172037403a86f10de61bec3c786d91e921ed475d81b90b2a0abc08683a10dca13a427687e908de02dc61a4013826600067228d9f0026000425f809c800300040028d6d1b3e03bc0058e471c8a0d842248067010e006438f879f0dfe0f1c20a85290bf2008c725852b1bb200e40b681791a4a010404b80d701361b7471c8237037208845c58e308073063c0b340239c8a002c72383610892367c00080230796006438f879f082a16442fc83c70a521c943be86ff0e5616cc72e800f032a00e41e68e31008e01240268e4100a6066c6ec4053869218b40058e470a5a0cac34d82c30e61013622f86cf0cbd011e0ca800f079a38c40028d6d01de05b40268dd91fea011c72081af191501360b680051ada022c0bc85f31a4a38e402080d7012d011e0ca800f079a38c40028d6d01de3fd472082831f2900e6722800b1c8e0d842248d9f0002008c1e580190e3e1e7c20a85f90e4a1df47a48e5d07c2004c0028d6d01de019c043800f1c9a317431e863b202e382402386dd037200e46ec8183009a01240b68462809b38141a48e4105ee0cb2024c195001e013201cc0670016391c04380051ada03bc1b080470dba06543cf83c70a52003c01c8049009b06dc2c4805c809300146b680471e921bfc0b68179021634940ed809a8073069c0b340198016391c7228d9f0002008c72e83e106c2112400980051ada03bc0338087001e3a5c6c9831b1e820b047258dd91c82405c7048047003210543d086df037206f4718853b055209ec62b8f1106a61b34127832e8033003c04585cb001617e400c4023800a)) (q (ReplayFast.packedGroup 6 0x3ce1f485fc81e30fd42fe40ed877a17f2075c4f50bf903a6294842681cf14a40b4402b8ac600aa072c2cf09a5016e2f2805a81c7002c30a40e18d363c6206cc00b0ab1008e2d98022800b1b0c002403d81b600f206bc33f01ae0c6408e85490831035e7428deb0a563a1a06acb0b04122bfa069c44308823392005c3b30c46002c00740d18a3a003a064c193001d03162f6800e818315bc015400f8182003a061c0c30bc20302061c5e1001d03060d380be801f003c46540bf801e107a05ec00f09fd02ee244802a812f05340484063836a018a007c34f0c6e003c377402f811602e200ac1ff0055003e32983990c6e003c337861f059619bc30f8b0c801f0054017882f0fd6025c0078de7117e36cc2fe400f8ca60e640d486530c6e1684007408d90b2023205cc46b0bf902ce16084e50d5d02c61c285fc815713ac2fe40a19a76242204dcc6118d5024616e840b0bf9020e29181a90105022e1cd8afd0c9102260d3809280eb041c45b40558112218a015c05500560e8a02ac303061628d2015c1a70055014e23385fc80930e242fe402b80560c14454402b92a20c4c51a402987de17f2013c3e100e900961f585fc803f007c1828aa0801f01143778891093e024404d400b804e17ac037814b001601bc1798137004a0ccc355800f05c10096005806f004a0bcc3dd80270bce16bc10680530d3e1c2c17c843314b1009e04f85fd004a01bc00587bb05e60282012c00b004e009404f886f06a201bc0a585f10bfa0eec0ab804905550096489800b004a179c2ac845d10de0d442f5802700de052c71b88b104160da42d78054804f01bc00589130b5a101433385f0803b0eb42cf400b83260cd40058913116221bc32883690362022a005c3350d3e01bc005801d040a009c36985dd06a217942e6814b0bfa3cf40ab4027866a002c00e820500561a7c2198537004a21cc0c98651004e174412c8246803b171c355400b80de002c1778333026e08a2005c19301623c5c005869f00de00ac00e8029057e075c15d85e5015617140a5838c81630cd40c9869f06d20d440d8808b0df217042ee85e50bfa01bc050c14b040e0b12045c0d110720cda012c08b03621a9c32686d306a215e42c3859b066a00942fd404980de012426683d911623df2047c8c3014208e4697408b8c361864054408988d6204a03ecb110da901ee0d385a680d7062c0594069807e2612033c2651771017e03d8a8a807f1ccc510402f80be1adc347802f0d7601ac01f868d15163cec335405f807e1aec017806b0d6e1a3c02f8f3b00cd017e01786b70d1a1a3c03d403f8d6e0d043478a93005f00fc02f84df005e0d0478e830680bf00fc017801100d2017c01f802f0d760d0427d8633017901a602f803f005e1adc3468341011d017e02f86bb09ce022202fc03f005e159a01fc6bb00be00fc27b405f80d209e402f4069807e1adc346868280bf01a401fc12905da06d401f86bb09ce1adc346868906821acc0448b4f0d960f4463285df116639c4247849100f20bac3388201019201f40d381511f4a0f3a01fc05f036a00fa02fc05f00d30d04463405f807e1aec35b868d00be01a46e6868280bf05ec058806a807f1aec01f808b017200fc35b868d0d1e1aec1a0805f02f602ea01fc6bb007e01a205dc4f30bc6304a05cc0b9005e1aec35b868d068202ec27d80bd0bc6023e0478a1c817b023c50740bb811e286205cc6bb0d6e1a341a086b3169e178c365403f817202ec01f86bb0d6e1a3427d85fd0bc60c2c36340bb8d7602ec01f80b98d7602e40178a43017713ec2fe8f6d1e3a0e6205cc6bb0d66023c3128a0080d31864034403d848200f205bc2410dc102d612086e2816709046a940af84821b7200fc53f003d02b66508df0815317bc04f85f0814f12c45c040a583760e1c37440a38a3a01ba024c69f00920aaa050c8c303d208fc70b409f8a4a01ba04ec52300dd025e31b8653012e026e5238099860628ba04bc6370ca60246182830b15fd005631b80150c3e1ab2047c6370619022e0bd84e700be022617686b4808f18ac02386290261021e61c81f315d9011e78e85051eda0e64023806f083d011e78e8850805f0d9c01783fb0c56011c79e802d07bd011e0238903198604a4284826a808f0adc1ef8629010e053c31280470c3e17dc28288d10186030405f84871b821ae404483fb10d5022628284870afa1aac32c812d18c9021e48a86290c4a06d415c86b1090e0264046408380de2142040c1df143501fe34c869d133901be179806e8027004c556407b860a2caa038c2ad0d361db43fa893b05a216fc23b811903f501be14e86c080db0c74560406b80be06d4034c05f00c706a4428405f8a06017c0d3886309e203ca02fc05f0226214202fc063069e017a031c0630cd6019e182830b1605018e27384f10d1e00e41858b71122212ca02fc6f509e21c0a02ec007191a083c644405b8b8a34c44894057842a388a02aca5900a7055c2cf404f83e62b5a026c2930516285a024c06f113900c66ed8030807b00f4090404785de3caa022c039060a007a021c5b30be100e601c88d8807f0c0c00f4039803e0c243504037834e218a013c1ab032a1902012c0af04921be2011c9d7000a079200fca37003e069c432401f86162c1a00dc2951baa356200cce831c4e08546674013944e) (ReplayFast.packedGroup 6 0x40b9817b081e00741c6813b030601e442081b6803b04bc049801902f6103c00085c7045204ec1c64019825e05dc00e85a300a604bc07181070126034400e80c3026e050c0cc819502f21eac02685c70b9a014408680190c0203bc2298025196e333466480df04c60272012c02500ad00760298001025e038c083810301a2030c0b98137034a00740c180790b9a080c0aa838d07522854315843b008a3bb404780b91d550076029812f01c6040c068804f07520072027c12f026e014c00080e3020e040c061862b03ce04cc022804f05be296408d401d80a6000409780e3020e040c04980c302e60e3400e85cd0b82013413a85d90cba2962029c12f012604bc09b812f01c6041c029808107ba0e3409780e301a20ea40eb801e8103000406781d30369014e09780e303bd013e000817305d20b9c13f8192809b0004097813701e9000600080fd009e000406181e9032e040c01c804d0c5607940298b1c809b04cc0f385130102385c0268124810304cc0f385130196385a027c0a90112013c00081e9018602e407f8103016618ac09980811c2e0c2c0f140ff81860c2c55040b38c56079a044c0fd0001013e097804f01a20152027c001009e02a407e812f0126059406184e7020602e40ab804903c20222043c62b0335013e00080c302a204bc07180b8800304bc07181e9020e077c00081d7025e013c06883a8809f041c0978175071a08cc04983da8003013c00081bb05b637747458ddb010e07bc07f80b3035d041e0a5812e810f02e40d781f6809f021c0fc81070172013c5eb41f983de2f7c0f98ad8810f1814029808703dd07b6068812e83d305dc097408184ce020205fc0f311ee02fa097c17d025d0796185812480af015c73f41ad822606620adc047053103d60c9822881b303cc0f481e5023902ce30280b2819b056c06680d881e703d407880f319a503d666b80251d6902d60c480ef058e02d205fc0bf1d6a03d475840bf805203cc75640b3816606b456e40a18596028405f41e983d233a40798cf083d303c40128ec883cb15242aa8aa4820305640d781eb0201077e31186270be1057e02a80490162057a0eec45b0243011c81b8c9d091612b2036c305024100de01b806c819700dc147407d806e01f2007c0cb001d035e01b80d683b700dc35440d5806e0352046c037011902ce01b80b2807f00dc01f4069806e01a20ebc5e7001d029e01b80a683a700dc2da41d1806e22f202dc05b001d073e01b8682839b003c01b8606839300dc3a4800e838f00dc38741bd806e1c5206cc0d9001d06ee385800e836f17a400741b585c2003a0d8c0370d2d06be01b8318823b00dc08e41ad806e13920d5c2ab001d069e01b86ee834300dc308419b806e1ab20ccc0370cb5065e01b866c832b00dc3044193806e0d0a0c8c0370b01063e29c800e82b700dc0ad4105806e04120c6c0370da1062e01b89f2830f00dc4634185806e07720c1c8fb001d060601b8acc82ff244c007417d853a003a0bdcf17001d05e601b881e82ef148c00741758d7a003a0b9c6a5001d05c6351800e82d31a7c00741678a32003a0b2c0370b31058e01b8a4682c300dc5ac415f806e2d520acc037067d055e01b8b7882ab00dc1534153806e294a0a8c03714ad053e01b8984829b00dc5284147806e296a09fc03716fd04f601b89b2827300dc5104133806e0a8a098c6bf001d04be360800e825b00dc4f2412b806e2812094c0371405049e01b8a06824b00dc5b941238a2a003a090c0371565047e01b8a2a822f00dc5844115806e2c3a087c037161503b62328a2481c7149400740bd8bd6003a056c2f1001d02a601b81a08147018c01c40a1806e386c6f9409f804e094c05e4051801e01442ee85cd142a0e3204ec4c500d5024e288800e810700dc323407b808e37941ba407781420a5a037c03710a101564488037801e0bcc0d380770982003c02a85e7006d015603d8055015216f4007807703c2027c04180550a3e01bc7108de51c4600940a58c968107003c04f806f0106052c0048c96810701542de80a880ab020c00780e30bca069c02a4089914e3c22041c00f0bc2022201bc1a70126003c04f80b9001e020c01b4077801e027c007809d0072045403b85e7015901de007809d0072045408f80ad001e028c08a809d007201dc3028a6c80ef003c2f0800b022e027401c810f00de139c076800f013a00e408a810f134e003c005809d00720bcc08a806f09ce3c243de87ef1172181453c807713cd047e007811701460454087806f09ce26244c6898b13223c243de87ef023e17841048992823f003c04e8039023702e40f74117822a028c05281cc822b069c3244111801e020c05c803881db2a245538aab0a1e03b203bc00f00de139c03b83171be903b62a680ec821f147c007410d98ce00946bb40a38146003a085c00b0be1041e05c80531389040e2ee800e8203017c5718c07181615fc4e6406d853601b45674023800a008c4ec40ff998a387c10a8e7c81fb1794007407d82b601f41e18da8817f28a45578997156205fc53c40a18a36122c2e1811109dd00562a3854b002901f66d4807d0e7d011e78e80bf008e141c0378487014103b60768b7c81c706bc04e80be819721bc65480e3019636a207dc0bb095d02f61f080bc81f30f841e240f787ee17f207ac3e30bf9))) (q (q (ReplayFast.packedGroup 6 0x8400c821a80430044096800f029a075c0a8814f0206054c14681471b8a206c3a180210ff20844139873a80430044096814f001e05340eb8151051a040c00fc217003300bc01f400f8002003c0a780550092004409681b10b521fcc3a385a103ce030c0a88133051a063c078821c801f16840a9800f0216051a007c0010b1a053c02a8049002206c42d487e90fea001400740118022018c01c800b0c560062004c0090be1003e677800e8023051c008801f0012054a00fc14d029e00140178139052a1ff437682d5023d00460eb8151017a0442007c02f02710006029800f001a040c07d861b0001003e0048010800300040b4802f019a018c023807d033e003a008c001021600040058169008e03f40b3801f0022023403b80330cf600a2000c02f001200842c18159008e034400e805301f612cc39f800100f60362010c02100c606ba010c159005600840048123004d00860238025004100ae0b3800100a612ca012c15900120094091858b03ba06cc00e80bf00530004048402582b20344004815b004a0004013c07b003a03ca012c009008e12b425980bb035a1cfc09081ea802f030c00281ce802b012c09c4007861601b2002c02f000a18d400a85b30c6a18ec002802f000e010c30c8fb10301001e0eb8006802b031434540078c362bda002c0050c760b2c30f819a800b0c2c00280070b4a02a2003c00d000a168431a8477002a01540238165095a0df46ac8007034218940c2401588ee05f400680050b1a0ab431d86350d261b0c23c847b02ca005c1da85b909b61384038802b02321fa416886ed109a356401280a70029005e23c816502fa00342c682ad0d261b0c01380710b7e1fa43fe86ed059a0c9c0538017004a0d1c30e813c804f11f423f85a100ca07cc0fa8027009235643f887f30f361efc3b5802901ee129406e803b00e602bc3794029893222dc0c2861f0279009e06281ee802b011c02a838b004a058409f8125002a3c7a012c047018a012402a40238092163405586e6802f16cc06a40078fd21fcc240876b00ea03ea002c6350616069c0eb8003860a0452000c009092e011c1ce8395073e014c257848d018a00bc00e80010022023401a80290c3e009410f81c5045a072c0c881c91e72001c1278003000a0b4c1fd8543023a00b2002c083037a0014744400780be06340038083000a274c4ea807f1009001e1fd8542800703140088025049e014c25780c500220e7c2468395073a023401a8025045a00bc01481c90322072c0e2808b01f6187c07481b9046e000400e849700120fec06f80070006009c37986ff002e143404f85430151005e06f809502da01ba003c0df01a6026c018801702da05bc0738c95000e008a00bc041012a00dc380801701de1e4c7c98c8318ea321463f80f90822346a018cc5b0e3a008a012c05301f612bc33e802f008e009401840378082357404a4031872a022c02980fb095e0314008839f091a0e7404680350052187c074804707f600c4031873e805b00b465c4031805e056425780c50022187c000801d08ee03ec045804700121c342308101008a070c1058ddd0062096c19280d7007a0634082811d037a02842d28549006e061a01ec72d03d6013c01e80db1ba61d2c6cc4045895e19f40628011011a1a1434081d504ae1a44037402d81ba000c04f4029818a004400480290c3e1952014c02f008e014c07d84af0cfa009603180c900f9000609a8000803b0524000400d82620002004c0010282000407e8103010e003479e802d02620024026860c801b00040988009028212ca004c001010e03f40a48103018604c42d983a9003a02442e6800900520094006804502663b9c0e881c70ba609c411b861f11ce03c46688cb10562019c163813518f901160788cba804b03c4652400d8002002409880fd0292040c04383a90122030c00e825f008a338c06f866303de083c64c805318d20144668800d004a074a028c00101fa052408180870752002400e8ce3088e04d405a8c7c801b000407e8103010e0ea40a4800900a631a4061800d00a1014e0a0800080a300040568ad9144e2b7c302810915da06a44a2400d800203f40a48103010e0ea4004801d19c6111c09880910cba04d41eb814118fa12d40068c6901de01ac0728ce0808b00a407e80f080530004004813101fa05240818087075202442e680c3003a337c72c8029008a084c74640298002030c07e8149010e040c1d4801d001204c476280910b9a39641368cdf01ba018422385b3050a04cc77381d1038e174c1dc82370c3e3ac40df88e71d86380c2ff875300ce08ec3bf83290c890026000813101fa05240818087075202442e680c3003a01440148009198232ac67981331dce09c411b861f196a239c0df8ceb098e1e8c701402981fa00a2028c1a302be0a4c0f88bdd01622fb2003c007042a0172027ccd70b0a3362026c059039901161d481ef03461c1a00ec5c5003900be0568000803300640b140258ca2116c0bf40118bb6004200fc00101a2101c0a240118022091c339802f022603440b5401d812e000609780e30001006623481508003006403180010016007a000c627000207b404383a88003000400c801d06760ce40978093004a06ac02d83d30ba200640978093004a1cf4031800b087a007a012c1070719007609780930032) (ReplayFast.packedGroup 4 0x5c05c400f802e003c2d980110be2002c5558005005e2894076831f0029005e05e8012802b22bc16b88470cea07f2009c1a70023066c00a81a10c56000400b8013002218c42c7800f1e4a20644008603081a067410f801510361fe46c281d90bf20c0c3618237001a029407e86550032207414d880704e60c8410882251f8a1e5c1ac801d056500660008616802f004c00780110c6222fc4498f248027003c00b80fd060628ec00780130526007c00c8d590fe61fac3c088191e4a18b40bd83170699004e000800f061e0c0c00b8015003e018c01c802f003203f45418013144e2ab434d801b0c5635643168a770fd21fc40bd817f0f9e1db43df83170a8e360c0ae82cd151e1ea433b85310181007e00c8015002e03f40078ab1155e35643f588191e4a18bc0084019801e18ac00c838b013100660008054802f0054031862b15410056005801510c2003a00ac02f0002066c00b800f018a030c00a88af108a211c3f587f9052a2a0402488bf0023187c165400f801e03f40078011018a0542008c14f02a60044096800f017a05346ef87f30e8e0614146801e801f00040a78011025a0154007814d03ae040c0a88133001a0a3400c8063005e06ec01c806901d638fa00cc011025a003c0a681d702a2053c146810302a6051c6e2881b0e86)) (q (ReplayFast.packedGroup 3 0x193c002802f0d8900160078311001e000400282c10d86062a002c005055a07cc375857f062204ac0eb81268003000402a800f001a00bc003400d801e003407180a90b1a16940f9847900220d1c3f4830b02ca05c403840118b4a11e423e847f03e6078434d82ad0b1a0e3c24d88b70432031c3b280610e821dbc3fb821701c239d416880b7052a282406d8f6b031207042288084801b003c00980490b6616842f880150022001434d82ad0b1a1fdc42285bb115e0ed40b28f4702fa003423b8d6b09b5005600586250c41004e00782ad0045003e00780a880231fac6ac400f801e004c08181ce801f028c00781d70342) (ReplayFast.packedGroup 2 0x69e003c185800f000a00040618002800300040ed4005801e0004182800501fa043a002c6610011000600380050002003c1828116800b18a400240078616003a002c0050622003a002c0050ce6018c000800f061604a405c80bd025500160028001001e075c0058642800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27361 : (runProg 6 (evenMask 217) (s27361,get4 s27361 0) p27361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h80 h84 h90 h93 h104 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have good : Claims4 f s27361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3803,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z958,Z5237,Z958,Z958⟩,⟨Z1853,Z5795,Z1853,Z1853⟩,⟨Z2738,Z7377,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4203,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5377 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6758,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),(R Z7691 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4616,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1473 u61 61),(R Z5511 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2267 u12 12),(R Z6891 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3375⟩,⟨⟨Z705,(R Z5070 u84 84),Z705,Z705⟩,⟨Z1718,Z5651,Z1718,Z1718⟩,⟨Z2453,Z7162,Z2453,Z2453⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1030,(R Z5314 u90 90),Z1030,Z1030⟩,⟨Z1919,Z5821,Z1919,Z1919⟩,⟨(R u126 (R u118 Z2809 118) 126),(R Z7523 u28 28),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨Z295,(R Z4279 u90 90),Z295,Z295⟩,⟨(R Z1229 u84 84),(R Z5400 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6807,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7741 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4924,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1562,(R Z5541 u93 93),Z1562,Z1562⟩,⟨(R u76 Z2286 76),Z6931,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3425⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5102 u84 84) u93 93),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1754,Z5679,Z1754,Z1754⟩,⟨Z2560,Z7218,Z2560,Z2560⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1087 30),(R (R Z5338 u90 90) u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5850,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2849,(R Z7588 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z325 71),(R Z4370 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5428 u93 93),Z1341,Z1341⟩,⟨Z2200,Z6835,Z2200,Z2200⟩,⟨(R (R Z3120 u122 122) u128 128),Z7799,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4951 u90 90),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1602 u93 93),(R Z5580 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7023,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3509⟩,⟨⟨Z833,(R Z5138 u84 84),Z833,Z833⟩,⟨Z1777,Z5714,Z1777,Z1777⟩,⟨(R u116 Z2642 116),(R Z7251 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5354 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2031 40),Z6735,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2878,(R Z7633 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),Z4447,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,Z5473,Z1384,Z1384⟩,⟨Z2239,Z6860,Z2239,Z2239⟩,Z3323⟩,⟨⟨Z625,Z4979,Z625,Z625⟩,⟨(R u1 Z1672 1),Z5611,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2426,Z7057,Z2426,Z2426⟩,Z3547⟩,⟨⟨Z879,(R Z5193 u90 90),Z879,Z879⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨(R u116 Z2697 116),Z7328,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),Z5245,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1864 116),Z5800,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7491 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4239,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1189,(R Z5384 u90 90),Z1189,Z1189⟩,⟨(R u121 Z2115 121),Z6766,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z7704,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4643,Z459,Z459⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5515 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u76 Z2272 76),Z6895,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3384⟩,⟨⟨(R u7 Z722 7),(R (R Z5077 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z5660,Z1726,Z1726⟩,⟨(R u80 Z2487 80),Z7177,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,(R Z5326 u90 90),Z1047,Z1047⟩,⟨Z1923,Z5832,Z1923,Z1923⟩,⟨(R u126 (R u118 Z2816 118) 126),Z7533,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4295 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1234 u84 84),(R Z5405 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2171,Z6812,Z2171,Z2171⟩,⟨(R u121 Z3056 121),(R Z7755 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4939 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1572,(R Z5553 u93 93),Z1572,Z1572⟩,⟨Z2295,Z6967,Z2295,Z2295⟩,Z3441⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5115 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1759,Z5684,Z1759,Z1759⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7226,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5342 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5871,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2856,(R Z7593 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z329 71),(R Z4403 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1361,Z5437,Z1361,Z1361⟩,⟨Z2213,(R Z6841 u28 28),Z2213,Z2213⟩,⟨(R (R Z3233 u61 61) u64 64),Z7827,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4967 u93 93),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1606,Z5591,Z1606,Z1606⟩,⟨Z2402,Z7039,Z2402,Z2402⟩,Z3517⟩,⟨⟨(R u65 Z847 65),(R Z5145 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,Z5722,Z1790,Z1790⟩,⟨(R u116 Z2647 116),Z7262,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4127 u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5360 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2044 40),Z6740,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u116 Z2911 116),(R Z7648 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4487,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,Z5484,Z1391,Z1391⟩,⟨Z2243,Z6866,Z2243,Z2243⟩,Z3328⟩,⟨⟨(R Z650 u93 93),Z4985,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1680,Z5619,Z1680,Z1680⟩,⟨Z2434,Z7067,Z2434,Z2434⟩,Z3568⟩,⟨⟨(R Z913 u84 84),(R Z5198 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1823 40),Z5772,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u116 Z2704 116),Z7339,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3822,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,Z5259,Z973,Z973⟩,⟨Z1879,Z5806,Z1879,Z1879⟩,⟨Z2757,Z7501,Z2757,Z2757⟩⟩,⟨⟨Z247,(R (R Z4259 u90 90) u93 93),Z247,Z247⟩,⟨Z1199,(R Z5388 u90 90),Z1199,Z1199⟩,⟨(R u121 Z2123 121),Z6773,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),Z7715,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4671,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5519 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u76 Z2278 76),Z6904,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3390⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5082 u84 84) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1734,Z5670,Z1734,Z1734⟩,⟨(R u57 Z2518 57),Z7187,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u93 93),(R (R Z5330 u90 90) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 Z1937 40),Z5836,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2827,(R Z7568 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z315 7),(R Z4304 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5416 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6821,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3060 121),Z7772,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4943 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1579,(R Z5558 u93 93),Z1579,Z1579⟩,⟨(R (R Z2318 u46 46) u61 61),Z6986,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3447⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5121 u84 84),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1763,Z5689,Z1763,Z1763⟩,⟨(R u116 Z2602 116),Z7234,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R Z5346 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6717,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2868,Z7599,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z333 71),(R Z4416 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z5445,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2224,Z6848,Z2224,Z2224⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u76 Z596 76),(R Z4971 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u80 Z1638 80),Z5599,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2411,Z7045,Z2411,Z2411⟩,Z3524⟩,⟨⟨(R u65 Z854 65),(R Z5175 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,Z5729,Z1799,Z1799⟩,⟨Z2655,Z7309,Z2655,Z2655⟩,Z3735⟩⟩,⟨⟨⟨Z160,(R Z4159 u84 84),Z160,Z160⟩,⟨(R u71 Z1158 71),(R Z5366 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2053 40),Z6748,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2941 57),Z7663,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4539,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),Z5493,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2248,Z6878,Z2248,Z2248⟩,Z3351⟩,⟨⟨(R u30 Z658 30),Z4995,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1695 65),Z5634,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2440,Z7112,Z2440,Z2440⟩,Z3575⟩,⟨⟨Z917,(R Z5208 u93 93),Z917,Z917⟩,⟨(R u40 Z1831 40),Z5782,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z7349,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5297,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1897,Z5815,Z1897,Z1897⟩,⟨(R u126 (R u118 Z2800 118) 126),Z7515,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨Z270,(R Z4263 u90 90),Z270,Z270⟩,⟨Z1206,(R Z5395 u90 90),Z1206,Z1206⟩,⟨Z2140,Z6798,Z2140,Z2140⟩,⟨(R u57 Z3032 57),Z7727,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R (R Z4907 u84 84) u93 93),Z493,Z493⟩,⟨Z1554,(R Z5529 u93 93),Z1554,Z1554⟩,⟨Z2282,Z6919,Z2282,Z2282⟩,Z3417⟩,⟨⟨(R u71 Z745 71),(R (R Z5088 u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z5674,Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z7206,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R (R Z5334 u90 90) u93 93),Z1077,Z1077⟩,⟨(R u118 Z1960 118),Z5844,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2832,(R Z7578 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z320 71),(R Z4316 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5423 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6830,Z2194,Z2194⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7784,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4947 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1597,(R Z5564 u93 93),Z1597,Z1597⟩,⟨Z2332,Z7003,Z2332,Z2332⟩,Z3501⟩,⟨⟨Z811,(R Z5128 u84 84),Z811,Z811⟩,⟨Z1768,Z5701,Z1768,Z1768⟩,⟨Z2632,Z7241,Z2632,Z2632⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4060 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),(R Z5350 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z6727,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,Z7608,Z2874,Z2874⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4435,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1373,Z5461,Z1373,Z1373⟩,⟨Z2235,Z6853,Z2235,Z2235⟩,Z3317⟩,⟨⟨Z611,(R Z4975 u93 93),Z611,Z611⟩,⟨Z1659,Z5605,Z1659,Z1659⟩,⟨Z2417,Z7050,Z2417,Z2417⟩,Z3530⟩,⟨⟨Z868,(R Z5186 u84 84),Z868,Z868⟩,⟨Z1814,Z5736,Z1814,Z1814⟩,⟨Z2665,(R Z7322 u28 28),Z2665,Z2665⟩,Z3750⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4191 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1167 71),(R Z5372 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z6753,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7677,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4584,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1455 30),Z5506,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2256,Z6887,Z2256,Z2256⟩,Z3357⟩,⟨⟨(R u80 Z680 80),(R (R Z5059 u84 84) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1703 65),Z5640,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,(R Z7131 u28 28),Z2449,Z2449⟩,Z3609⟩,⟨⟨Z938,(R Z5227 u93 93),Z938,Z938⟩,⟨Z1846,Z5790,Z1846,Z1846⟩,⟨Z2719,Z7364,Z2719,Z2719⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,Z5240,Z961,Z961⟩,⟨(R u116 Z1854 116),Z5796,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7384,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4211,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5379 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),Z6760,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),(R Z7696 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4620,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5512 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2269,Z6892,Z2269,Z2269⟩,Z3378⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,Z5653,Z1720,Z1720⟩,⟨Z2454,Z7169,Z2454,Z2454⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R Z5319 u90 90),Z1032,Z1032⟩,⟨Z1920,Z5822,Z1920,Z1920⟩,⟨(R u126 (R u118 Z2812 118) 126),(R Z7524 u28 28),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨Z296,(R Z4283 u90 90),Z296,Z296⟩,⟨(R Z1230 u84 84),(R Z5401 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6808 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z7742 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4936,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1564,(R Z5542 u93 93),Z1564,Z1564⟩,⟨(R u76 Z2287 76),(R Z6949 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5103 u84 84) u93 93),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1755,Z5680,Z1755,Z1755⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7219,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5339 u90 90) u93 93),Z1088,Z1088⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5851,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2850,(R Z7589 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z326 71),(R Z4372 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1353,Z5432,Z1353,Z1353⟩,⟨Z2206,Z6838,Z2206,Z2206⟩,⟨Z3211,Z7804,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4952 u93 93),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1603 u93 93),Z5587,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7026,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3510⟩,⟨⟨(R u65 Z840 65),(R Z5139 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5717,Z1782,Z1782⟩,⟨(R u116 Z2643 116),Z7258,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5355 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2036 40),Z6736,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u40 Z2888 40),Z7637,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4464,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1385,Z5474,Z1385,Z1385⟩,⟨Z2240,Z6862,Z2240,Z2240⟩,Z3324⟩,⟨⟨(R Z646 u93 93),Z4980,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1674 1),Z5614,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2428,Z7060,Z2428,Z2428⟩,Z3550⟩,⟨⟨Z882,(R (R Z5194 u90 90) u93 93),Z882,Z882⟩,⟨(R u40 Z1819 40),Z5752,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 Z2698 116),Z7332,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3818,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z968 u84 84),Z5246,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1866 u104 104),Z5801,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u118 Z2748 118),Z7494,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,(R Z5385 u90 90),Z1193,Z1193⟩,⟨(R u121 Z2117 121),Z6767,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z7706,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4651,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5516 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2273,Z6897,Z2273,Z2273⟩,Z3385⟩,⟨⟨(R u7 Z723 7),(R (R Z5078 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5663,Z1729,Z1729⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7179,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R (R Z5327 u90 90) u93 93),Z1049,Z1049⟩,⟨Z1924,Z5833,Z1924,Z1924⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7540,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4296 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R Z5407 u90 90),Z1235,Z1235⟩,⟨Z2177,Z6814,Z2177,Z2177⟩,⟨(R u121 Z3057 121),(R Z7758 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z545,(R Z4940 u90 90),Z545,Z545⟩,⟨Z1574,(R Z5554 u93 93),Z1574,Z1574⟩,⟨Z2310,(R Z6972 u28 28),Z2310,Z2310⟩,Z3443⟩,⟨⟨(R u80 Z798 80),(R Z5116 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1760,Z5685,Z1760,Z1760⟩,⟨(R u116 Z2589 116),Z7227,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R Z5343 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z6713,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2859,(R Z7594 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z330 71),(R Z4407 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1362 u28 28),Z5438,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2217,(R Z6842 u28 28),Z2217,Z2217⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4968 u93 93),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u30 Z1608 30),Z5593,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2404,Z7040,Z2404,Z2404⟩,Z3519⟩,⟨⟨(R u65 Z849 65),(R Z5151 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z5723,Z1791,Z1791⟩,⟨(R u116 Z2648 116),Z7279,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5361 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2047 40),Z6741,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u118 (R u116 Z2917 116) 118),Z7654,(R u118 (R u116 Z2917 116) 118),(R u118 (R u116 Z2917 116) 118)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4491,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1392,Z5486,Z1392,Z1392⟩,⟨Z2244,Z6870,Z2244,Z2244⟩,Z3335⟩,⟨⟨(R Z651 u93 93),Z4986,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1689 65),Z5624,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2435,Z7089,Z2435,Z2435⟩,Z3570⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5201 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1825 40),Z5773,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 Z2706 116),Z7344,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,Z5273,Z976,Z976⟩,⟨Z1893,Z5810,Z1893,Z1893⟩,⟨Z2761,(R Z7502 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z263,(R (R Z4260 u90 90) u93 93),Z263,Z263⟩,⟨Z1200,(R Z5389 u90 90),Z1200,Z1200⟩,⟨(R u121 Z2125 121),Z6775,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),Z7719,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4691,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5520 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2279,Z6905,Z2279,Z2279⟩,Z3412⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5083 u84 84) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1735,Z5671,Z1735,Z1735⟩,⟨(R u57 Z2521 57),Z7202,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,(R (R Z5331 u90 90) u93 93),Z1072,Z1072⟩,⟨(R (R Z1949 u46 46) u54 54),Z5837,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2828,Z7572,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z317 7),(R Z4307 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1250 57),(R Z5418 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6823,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3071,Z7776,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4944 u90 90),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1586,(R Z5559 u93 93),Z1586,Z1586⟩,⟨(R (R Z2319 u46 46) u61 61),Z6988,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3477⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5123 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1764,Z5691,Z1764,Z1764⟩,⟨Z2613,Z7237,Z2613,Z2613⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4057 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u118 Z1115 118),(R Z5347 u90 90),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R u7 Z1997 7),Z6718,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,Z7601,Z2869,Z2869⟩⟩,⟨⟨Z334,Z4423,Z334,Z334⟩,⟨(R Z1366 u28 28),Z5452,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2226,Z6849,Z2226,Z2226⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z599,(R Z4972 u93 93),Z599,Z599⟩,⟨(R u80 Z1640 80),Z5601,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2412,Z7046,Z2412,Z2412⟩,Z3525⟩,⟨⟨(R u65 Z856 65),(R Z5178 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1803,Z5730,Z1803,Z1803⟩,⟨Z2656,Z7311,Z2656,Z2656⟩,Z3737⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4163 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1161 71),(R Z5367 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2054 40),Z6750,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u57 Z2945 57),Z7667,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4556,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1439 76),Z5498,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2250,Z6880,Z2250,Z2250⟩,Z3352⟩,⟨⟨(R u30 Z660 30),Z5000,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1698 65),Z5635,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,Z7114,Z2441,Z2441⟩,Z3579⟩,⟨⟨Z926,Z5209,Z926,Z926⟩,⟨Z1833,Z5784,Z1833,Z1833⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7353 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z5300,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1905,Z5817,Z1905,Z1905⟩,⟨(R u126 (R u118 Z2803 118) 126),Z7516,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨Z272,(R Z4267 u90 90),Z272,Z272⟩,⟨Z1207,(R Z5396 u90 90),Z1207,Z1207⟩,⟨Z2145,Z6799,Z2145,Z2145⟩,⟨(R u57 Z3033 57),(R Z7735 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z505,(R Z4908 u84 84),Z505,Z505⟩,⟨Z1556,(R Z5533 u93 93),Z1556,Z1556⟩,⟨(R u76 Z2283 76),Z6920,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3420⟩,⟨⟨(R u71 Z746 71),(R Z5089 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,Z5676,Z1749,Z1749⟩,⟨(R u121 Z2544 121),Z7209,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1078 30),(R (R Z5335 u90 90) u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u118 Z1969 118),Z5846,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2836,Z7581,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),Z4332,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5424 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2196,Z6831,Z2196,Z2196⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7786,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4948 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1598,(R Z5565 u93 93),Z1598,Z1598⟩,⟨Z2334,Z7010,Z2334,Z2334⟩,Z3503⟩,⟨⟨(R u1 Z814 1),(R Z5129 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z5703,Z1771,Z1771⟩,⟨(R Z2634 u52 52),Z7242,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z5351 u90 90),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z6730,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2875,Z7612,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z340 7),Z4439,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z5462,Z1375,Z1375⟩,⟨Z2236,Z6856,Z2236,Z2236⟩,Z3318⟩,⟨⟨Z615,(R Z4976 u93 93),Z615,Z615⟩,⟨(R u1 Z1663 1),Z5607,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2420,Z7052,Z2420,Z2420⟩,Z3534⟩,⟨⟨Z869,(R Z5187 u84 84),Z869,Z869⟩,⟨Z1815,Z5737,Z1815,Z1815⟩,⟨(R u116 Z2693 116),Z7324,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3753⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4192 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5373 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R Z6754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z7686,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4596,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,Z5508,Z1458,Z1458⟩,⟨Z2259,Z6888,Z2259,Z2259⟩,Z3359⟩,⟨⟨Z683,(R Z5060 u84 84),Z683,Z683⟩,⟨(R u65 Z1704 65),Z5642,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2450,Z7139,Z2450,Z2450⟩,Z3610⟩,⟨⟨Z940,(R Z5228 u93 93),Z940,Z940⟩,⟨(R u116 Z1847 116),Z5792,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2731,Z7367,Z2731,Z2731⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z5241,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1858 116),Z5798,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7385,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4227,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5380 u90 90),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z6763,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),Z7699,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4623,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5513 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2270,Z6893,Z2270,Z2270⟩,Z3380⟩,⟨⟨(R u7 Z719 7),(R (R Z5075 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,Z5655,Z1723,Z1723⟩,⟨(R u40 Z2459 40),Z7175,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R Z5321 u90 90),Z1044,Z1044⟩,⟨Z1921,Z5825,Z1921,Z1921⟩,⟨(R u126 (R u118 Z2813 118) 126),(R Z7525 u28 28),(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨Z297,(R Z4287 u90 90),Z297,Z297⟩,⟨(R Z1231 u84 84),(R Z5402 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6810,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z7748 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,(R Z4937 u90 90),Z519,Z519⟩,⟨Z1565,(R Z5544 u93 93),Z1565,Z1565⟩,⟨(R u76 Z2288 76),(R Z6961 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3428⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5112 u84 84) u93 93),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1756,Z5681,Z1756,Z1756⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7221,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1090 30),(R Z5340 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5852,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2851,(R Z7590 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z327 71),(R Z4395 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,Z5434,Z1355,Z1355⟩,⟨Z2207,(R Z6839 u28 28),Z2207,Z2207⟩,⟨Z3231,Z7814,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z586 76),Z4963,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1604,Z5588,Z1604,Z1604⟩,⟨(R (R Z2346 u110 110) u125 125),Z7033,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3512⟩,⟨⟨(R u65 Z843 65),(R Z5141 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5718,Z1787,Z1787⟩,⟨(R u116 Z2645 116),Z7259,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4119,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5356 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2041 40),Z6737,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7643 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4467,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,Z5479,Z1388,Z1388⟩,⟨Z2241,Z6863,Z2241,Z2241⟩,Z3325⟩,⟨⟨Z647,Z4981,Z647,Z647⟩,⟨(R u1 Z1675 1),Z5615,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2430,Z7062,Z2430,Z2430⟩,Z3563⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5195 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1820,Z5754,Z1820,Z1820⟩,⟨(R u116 Z2700 116),Z7335,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3820,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,Z5249,Z969,Z969⟩,⟨Z1871,Z5802,Z1871,Z1871⟩,⟨(R u118 Z2751 118),Z7495,(R u118 Z2751 118),(R u118 Z2751 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4256 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1195,(R Z5386 u90 90),Z1195,Z1195⟩,⟨(R u121 Z2119 121),Z6768,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z7708,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4667,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5517 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u76 Z2275 76),Z6898,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3386⟩,⟨⟨(R u7 Z725 7),(R (R Z5079 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1731,Z5665,Z1731,Z1731⟩,⟨(R u57 Z2509 57),Z7182,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1050,(R (R Z5328 u90 90) u93 93),Z1050,Z1050⟩,⟨(R u40 Z1925 40),Z5834,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2825,Z7546,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R Z4299 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),(R Z5409 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6818,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3058 121),Z7769,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4941 u90 90),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1577,(R Z5555 u93 93),Z1577,Z1577⟩,⟨Z2313,Z6976,Z2313,Z2313⟩,Z3445⟩,⟨⟨(R u80 Z799 80),(R Z5117 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1761,Z5686,Z1761,Z1761⟩,⟨(R u118 (R u116 Z2598 116) 118),Z7230,(R u118 (R u116 Z2598 116) 118),(R u118 (R u116 Z2598 116) 118)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R Z5344 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6714,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2862,(R Z7596 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z331 71),(R Z4408 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z5439,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2220,(R Z6845 u28 28),Z2220,Z2220⟩,Z3256⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4969 u93 93),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5595,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2407,Z7041,Z2407,Z2407⟩,Z3521⟩,⟨⟨(R u65 Z851 65),(R Z5158 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1796,Z5724,Z1796,Z1796⟩,⟨(R u116 Z2649 116),Z7289,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5363 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2048 40),Z6742,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u57 Z2939 57),Z7657,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4500,Z387,Z387⟩,⟨(R u76 Z1426 76),Z5491,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2245,Z6871,Z2245,Z2245⟩,Z3339⟩,⟨⟨Z652,Z4988,Z652,Z652⟩,⟨(R u65 Z1692 65),Z5626,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,(R Z7097 u28 28),Z2438,Z2438⟩,Z3572⟩,⟨⟨(R Z915 u90 90),(R Z5202 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1827,Z5776,Z1827,Z1827⟩,⟨(R u116 Z2709 116),Z7345,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z5292,Z982,Z982⟩,⟨Z1894,Z5812,Z1894,Z1894⟩,⟨Z2764,Z7506,Z2764,Z2764⟩⟩,⟨⟨Z268,(R Z4261 u90 90),Z268,Z268⟩,⟨Z1203,(R Z5390 u90 90),Z1203,Z1203⟩,⟨(R u121 Z2128 121),Z6778,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),Z7720,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4720,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5521 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2280,Z6906,Z2280,Z2280⟩,Z3413⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5085 u84 84) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1740,Z5672,Z1740,Z1740⟩,⟨(R u57 Z2522 57),Z7204,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1075 u93 93),(R (R Z5332 u90 90) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u118 Z1956 118),Z5841,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2830,Z7574,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z318 71),(R Z4308 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1251 57),(R Z5420 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2189,Z6825,Z2189,Z2189⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7778,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4945 u90 90),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1588,(R Z5562 u93 93),Z1588,Z1588⟩,⟨(R (R Z2320 u46 46) u61 61),Z6991,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5126 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1765,Z5692,Z1765,Z1765⟩,⟨Z2626,(R Z7238 u28 28),Z2626,Z2626⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4058 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u118 Z1118 118),(R Z5348 u90 90),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u71 Z2016 71),Z6720,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2872,Z7604,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z335 7),Z4431,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,Z5455,Z1369,Z1369⟩,⟨Z2232,Z6850,Z2232,Z2232⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z602,(R Z4973 u93 93),Z602,Z602⟩,⟨(R u80 Z1649 80),Z5602,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2413,Z7047,Z2413,Z2413⟩,Z3527⟩,⟨⟨Z859,(R Z5183 u84 84),Z859,Z859⟩,⟨Z1805,Z5731,Z1805,Z1805⟩,⟨Z2658,Z7314,Z2658,Z2658⟩,Z3738⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4172 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1163 71),(R Z5368 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2055 40),Z6751,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u57 Z2946 57),Z7674,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4563,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5502,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2253,Z6884,Z2253,Z2253⟩,Z3353⟩,⟨⟨(R u30 Z669 30),Z5014,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1700 65),Z5636,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,Z7122,Z2444,Z2444⟩,Z3591⟩,⟨⟨Z932,Z5221,Z932,Z932⟩,⟨(R u40 Z1836 40),Z5788,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z7356 u28 28),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5306,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1911,Z5819,Z1911,Z1911⟩,⟨(R u126 (R u118 Z2806 118) 126),Z7518,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨Z289,(R Z4271 u90 90),Z289,Z289⟩,⟨Z1210,(R Z5397 u90 90),Z1210,Z1210⟩,⟨Z2151,Z6800,Z2151,Z2151⟩,⟨(R u57 Z3034 57),(R Z7737 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4921 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1557,(R Z5535 u93 93),Z1557,Z1557⟩,⟨(R u76 Z2284 76),Z6921,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3422⟩,⟨⟨(R u71 Z748 71),(R Z5097 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,Z5677,Z1752,Z1752⟩,⟨(R u121 Z2548 121),Z7216,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R (R Z5336 u90 90) u93 93),Z1079,Z1079⟩,⟨(R (R Z1972 u104 104) u110 110),Z5848,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2838,Z7582,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z322 71),Z4344,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1305 30),(R Z5425 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2197,Z6832,Z2197,Z2197⟩,⟨(R u116 Z3105 116),Z7791,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4949 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1600 u93 93),(R Z5571 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2336,Z7016,Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u1 Z817 1),(R Z5130 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z5704,Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z7244,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4066 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5352 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z6731,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2876,Z7619,Z2876,Z2876⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4443,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1376,Z5463,Z1376,Z1376⟩,⟨Z2237,Z6857,Z2237,Z2237⟩,Z3319⟩,⟨⟨Z620,(R Z4977 u93 93),Z620,Z620⟩,⟨(R u1 Z1666 1),Z5608,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2422,Z7055,Z2422,Z2422⟩,Z3545⟩,⟨⟨Z875,(R Z5189 u84 84),Z875,Z875⟩,⟨Z1816,Z5740,Z1816,Z1816⟩,⟨(R u116 Z2694 116),Z7325,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4199 u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1171 71),(R Z5375 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z6756,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),(R Z7688 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4608,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R Z5509 u93 93),Z1461,Z1461⟩,⟨(R Z2264 u12 12),Z6889,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3372⟩,⟨⟨(R u80 Z689 80),(R Z5061 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1712,Z5646,Z1712,Z1712⟩,⟨Z2451,Z7146,Z2451,Z2451⟩,Z3611⟩,⟨⟨Z942,(R Z5232 u93 93),Z942,Z942⟩,⟨Z1848,Z5793,Z1848,Z1848⟩,⟨Z2732,Z7371,Z2732,Z2732⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),Z5244,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1860 116),Z5799,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7387,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1183,(R Z5383 u90 90),Z1183,Z1183⟩,⟨(R u121 Z2112 121),Z6765,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7702,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z440,Z4627,Z440,Z440⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5514 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2271,Z6894,Z2271,Z2271⟩,Z3382⟩,⟨⟨(R u7 Z720 7),(R (R Z5076 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z5656,Z1724,Z1724⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7176,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R Z5324 u90 90),Z1046,Z1046⟩,⟨Z1922,Z5827,Z1922,Z1922⟩,⟨(R u126 (R u118 Z2815 118) 126),(R Z7530 u28 28),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4291 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1233 u84 84),(R Z5403 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2164,Z6811,Z2164,Z2164⟩,⟨(R u121 Z3055 121),(R Z7751 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4938 u90 90) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1566,(R Z5552 u93 93),Z1566,Z1566⟩,⟨Z2289,Z6965,Z2289,Z2289⟩,Z3430⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5114 u84 84) u93 93),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1758,Z5683,Z1758,Z1758⟩,⟨(R (R Z2584 u52 52) u58 58),Z7223,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1099 u54 54),(R Z5341 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5869,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2853,(R Z7591 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z328 71),(R Z4399 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,Z5436,Z1358,Z1358⟩,⟨Z2210,(R Z6840 u28 28),Z2210,Z2210⟩,⟨(R (R Z3232 u61 61) u64 64),Z7822,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4966 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1605 u93 93),Z5589,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2401,Z7037,Z2401,Z2401⟩,Z3515⟩,⟨⟨(R u65 Z845 65),(R Z5142 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5719,Z1788,Z1788⟩,⟨(R u116 Z2646 116),Z7261,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5357 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2042 40),(R Z6738 u28 28),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u118 (R u116 Z2905 116) 118),(R Z7646 u28 28),(R u118 (R u116 Z2905 116) 118),(R u118 (R u116 Z2905 116) 118)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4475,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1390,Z5480,Z1390,Z1390⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,Z3326⟩,⟨⟨(R Z649 u93 93),Z4984,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1677 1),Z5618,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2433,Z7064,Z2433,Z2433⟩,Z3564⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5197 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1822,Z5759,Z1822,Z1822⟩,⟨(R u116 Z2703 116),Z7337,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,Z5257,Z971,Z971⟩,⟨Z1873,Z5804,Z1873,Z1873⟩,⟨(R u118 Z2755 118),Z7497,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4258 u90 90) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,(R Z5387 u90 90),Z1197,Z1197⟩,⟨(R u121 Z2121 121),Z6771,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),Z7712,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z464 u12 12),Z4668,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5518 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u76 Z2277 76),Z6900,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3388⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5081 u84 84) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1732,Z5669,Z1732,Z1732⟩,⟨(R u57 Z2512 57),Z7185,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R (R Z5329 u90 90) u93 93),Z1053,Z1053⟩,⟨(R u40 Z1928 40),Z5835,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2826,Z7556,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z308 7),(R Z4303 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1244 57),(R Z5411 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6819 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z3059 121),Z7770,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4942 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1578,(R Z5557 u93 93),Z1578,Z1578⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6982 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3446⟩,⟨⟨(R u80 Z800 80),(R Z5120 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1762,Z5687,Z1762,Z1762⟩,⟨(R u118 (R u116 Z2599 116) 118),Z7232,(R u118 (R u116 Z2599 116) 118),(R u118 (R u116 Z2599 116) 118)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3903 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u118 Z1112 118),(R Z5345 u90 90),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u7 Z1995 7),Z6715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,Z7598,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z332 71),(R Z4411 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),Z5440,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2223,(R Z6847 u28 28),Z2223,Z2223⟩,Z3257⟩,⟨⟨(R u76 Z592 76),(R Z4970 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1637,Z5596,Z1637,Z1637⟩,⟨Z2408,Z7042,Z2408,Z2408⟩,Z3522⟩,⟨⟨(R u65 Z853 65),(R Z5172 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,Z5725,Z1797,Z1797⟩,⟨Z2651,Z7307,Z2651,Z2651⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4147 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5364 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2052 40),Z6747,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2940 57),Z7661,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4531,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,Z5492,Z1427,Z1427⟩,⟨Z2247,Z6873,Z2247,Z2247⟩,Z3341⟩,⟨⟨Z657,Z4992,Z657,Z657⟩,⟨(R u65 Z1694 65),Z5632,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2439,Z7101,Z2439,Z2439⟩,Z3574⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5205 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1829 40),Z5778,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7347,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5295,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1895,Z5813,Z1895,Z1895⟩,⟨(R Z2771 u125 125),(R Z7512 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z269,(R Z4262 u90 90),Z269,Z269⟩,⟨Z1205,(R Z5391 u90 90),Z1205,Z1205⟩,⟨Z2136,(R Z6796 u28 28),Z2136,Z2136⟩,⟨(R u57 Z3031 57),Z7722,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4905 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1553,(R Z5523 u93 93),Z1553,Z1553⟩,⟨(R u76 Z2281 76),Z6911,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3415⟩,⟨⟨(R u71 Z742 71),(R (R Z5087 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,Z5673,Z1741,Z1741⟩,⟨(R u121 Z2535 121),(R Z7205 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨Z1076,(R (R Z5333 u90 90) u93 93),Z1076,Z1076⟩,⟨Z1957,Z5842,Z1957,Z1957⟩,⟨Z2831,Z7577,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z319 71),(R Z4311 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5422 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2191,(R Z6829 u28 28),Z2191,Z2191⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7779,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4946 u90 90),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1589,(R Z5563 u93 93),Z1589,Z1589⟩,⟨(R Z2321 u61 61),(R Z6995 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3500⟩,⟨⟨(R u80 Z808 80),(R Z5127 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1766,Z5698,Z1766,Z1766⟩,⟨Z2630,Z7240,Z2630,Z2630⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4059 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u118 Z1121 118),(R Z5349 u90 90),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u71 Z2018 71),Z6725,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2873,Z7606,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z337 7),Z4432,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5457,Z1372,Z1372⟩,⟨Z2233,Z6852,Z2233,Z2233⟩,(R Z3263 u125 125)⟩,⟨⟨Z606,(R Z4974 u93 93),Z606,Z606⟩,⟨(R (R Z1654 u94 94) u128 128),Z5603,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2415,Z7049,Z2415,Z2415⟩,Z3528⟩,⟨⟨Z864,(R Z5184 u84 84),Z864,Z864⟩,⟨Z1813,Z5733,Z1813,Z1813⟩,⟨Z2659,Z7321,Z2659,Z2659⟩,Z3739⟩⟩,⟨⟨⟨Z164,(R Z4176 u84 84),Z164,Z164⟩,⟨(R u71 Z1165 71),(R Z5370 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6752,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z7675,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4564,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1450 30),Z5503,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2254,Z6885,Z2254,Z2254⟩,Z3355⟩,⟨⟨(R u80 Z679 80),(R (R Z5057 u84 84) u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1701 65),Z5637,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2448,(R Z7130 u28 28),Z2448,Z2448⟩,Z3608⟩,⟨⟨Z935,(R Z5222 u93 93),Z935,Z935⟩,⟨(R Z1842 u52 52),Z5789,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z7358 u28 28),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5313 u90 90) u93 93),Z1023,Z1023⟩,⟨Z1914,Z5820,Z1914,Z1914⟩,⟨(R u126 (R u118 Z2807 118) 126),(R Z7522 u28 28),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨Z294,(R Z4275 u90 90),Z294,Z294⟩,⟨Z1223,(R Z5398 u90 90),Z1223,Z1223⟩,⟨(R (R Z2157 u46 46) u58 58),Z6802,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),(R Z7740 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4923 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1560,(R Z5539 u93 93),Z1560,Z1560⟩,⟨Z2285,Z6926,Z2285,Z2285⟩,Z3424⟩,⟨⟨(R u71 Z751 71),(R Z5101 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,Z5678,Z1753,Z1753⟩,⟨(R u121 Z2550 121),(R Z7217 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5337 u90 90) u93 93),Z1082,Z1082⟩,⟨Z1977,Z5849,Z1977,Z1977⟩,⟨Z2848,Z7584,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z324 71),Z4356,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5426 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2198,Z6833,Z2198,Z2198⟩,⟨(R u116 Z3117 116),Z7795,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4950 u90 90),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1601 u93 93),(R Z5576 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7018,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3506⟩,⟨⟨(R u1 Z823 1),(R Z5132 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1776,Z5707,Z1776,Z1776⟩,⟨(R Z2637 u52 52),Z7245,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4068 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5353 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z6732,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2877,Z7620,Z2877,Z2877⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4444,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1378,Z5470,Z1378,Z1378⟩,⟨Z2238,Z6859,Z2238,Z2238⟩,Z3321⟩,⟨⟨Z621,(R Z4978 u93 93),Z621,Z621⟩,⟨(R u1 Z1668 1),Z5610,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2423,Z7056,Z2423,Z2423⟩,Z3546⟩,⟨⟨Z877,(R Z5191 u84 84),Z877,Z877⟩,⟨Z1817,Z5744,Z1817,Z1817⟩,⟨(R u116 Z2695 116),Z7326,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3756⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4200 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1172 71),(R Z5376 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),Z6757,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),(R Z7690 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4615,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,(R Z5510 u93 93),Z1464,Z1464⟩,⟨(R Z2266 u12 12),Z6890,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3373⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5066 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1717,Z5647,Z1717,Z1717⟩,⟨Z2452,Z7159,Z2452,Z2452⟩,Z3613⟩,⟨⟨Z943,(R Z5234 u93 93),Z943,Z943⟩,⟨(R u116 Z1852 116),Z5794,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2735,Z7376,Z2735,Z2735⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27361 ok27361)
