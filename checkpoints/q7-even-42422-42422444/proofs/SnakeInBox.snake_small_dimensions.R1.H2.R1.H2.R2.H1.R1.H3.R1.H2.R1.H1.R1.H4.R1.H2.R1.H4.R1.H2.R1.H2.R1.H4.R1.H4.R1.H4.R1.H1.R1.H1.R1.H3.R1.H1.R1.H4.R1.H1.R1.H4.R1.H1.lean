import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s28902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119856969080856) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 981890283426283564) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194036617376) (lf 114358336749576) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1035953273856082082) (lf 999887085186564128) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1155085) (lf 13690830859) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 1144040761269731380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 6272613635771236352008) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 114361558171728) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 837768496938385432) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 14631305280) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 6051207673089068548108) (lf 62127843434569) (lf 62127843434569)) (lf 3260687)) (node (node (lf 6789122479188201341064) (lf 8486276978811053899804) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 1080983771564343380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568218308758) (lf 8191075027137100775446) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3162443))) (node (node (node (lf 1335443) (lf 900814492534374444) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773776) (lf 123156845821996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 46734412128323) (lf 107762877497376) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 8781415882289246978086) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 1785991) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 6494001586253917896712) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 999907975907491910) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 8486367048604578218008) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833297) (lf 136352327729216) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353743) (lf 882806691430170636) (lf 132506252353743) (lf 132506252353743)) (lf 3473693)) (node (node (lf 1286173) (lf 12483526684) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 15034171488) (lf 16711622809) (lf 16711622809)) (node (lf 15101141145) (lf 1071957876451164182) (lf 15101141145) (lf 15101141145)) (lf 3277151))) (node (node (node (lf 10000375941) (lf 1008906381149601846) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 1080966177230815284) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 6124949611188743929864) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498697) (lf 8191291208715307974694) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 139653278367755) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458404) (lf 1026937275756085332) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027432139) (lf 7453277314084833198088) (lf 14027432139) (lf 14027432139)) (lf 25233924200)) (node (node (lf 10256632915856673923078) (lf 9150539907251877609496) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1482805) (lf 8855464086054305038408) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 828750302298767380) (lf 1745107) (lf 1745107)) (lf 3244331)) (node (node (lf 86321998758028) (lf 8486457122796149047324) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691405471) (lf 8855464099248444571744) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862875) (lf 101165405372442) (lf 140202833862875) (lf 140202833862875)) (lf 3285391))) (node (node (node (lf 1122313) (lf 12885426187) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 1144030865664933940) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007083520195) (lf 7453151213295266594824) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 882802290967740464) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 8486204919017992585240) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 1080990366889279590) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 7674728314962298044424) (lf 7449731147) (lf 7449731147)) (lf 3449251)) (node (node (lf 1261025489527685128) (lf 8855464059666025971736) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 170428463505430) (lf 123158993305676) (lf 170428463505430) (lf 170428463505430)) (node (lf 14295916693) (lf 7453367392674450538516) (lf 14295916693) (lf 14295916693)) (lf 3162431)) (node (node (lf 10671579287) (lf 125354795368476) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751548574) (lf 9150666049822886068324) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 53332689952801) (lf 7305676353091263610912) (lf 53332689952801) (lf 53332689952801)) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 10201653272) (lf 548875) (lf 548875)) (node (lf 106113677893785) (lf 1144024268058198060) (lf 106113677893785) (lf 106113677893785)) (node (lf 5033746499) (lf 90169349013516) (lf 5033746499) (lf 5033746499)) (node (lf 195720049893412) (lf 7305676355290286866468) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 81000834017446539126980612) (lf 1026937272333533268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 1144046258827952180) (lf 12416589991) (lf 12416589991)) (node (lf 13490512069) (lf 7231844327605877866504) (lf 13490512069) (lf 13490512069)) (node (lf 1657386792661942320) (lf 7674737351848366751806) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681342992) (lf 8486511185782886891584) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192781) (lf 675616916899020812) (lf 62128917192781) (lf 62128917192781)) (lf 3211543)) (node (node (lf 102815008792731) (lf 7527082315773431414812) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526455) (lf 125358553464916) (lf 12953526455) (lf 12953526455)) (node (lf 1745049) (lf 828752501456273430) (lf 1745049) (lf 1745049)) (lf 3457357))) (node (node (node (lf 872488965) (lf 954862086109429812) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 126455380754476) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 12349374500) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 882806693175001126) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 1026943867054456839) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 1035933479894564928) (lf 102815948431523) (lf 102815948431523)) (node (lf 119860459299010) (lf 7305658325498614562824) (lf 119860459299010) (lf 119860459299010)) (lf 2040055)) (node (node (lf 117110136283269) (lf 109961363914776) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607889) (lf 112163608428616) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085556881) (lf 7674728317161321299980) (lf 123709085556881) (lf 123709085556881)) (lf 3211553)) (node (node (lf 18143888187405) (lf 105563585773596) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 1080989269525135460) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 882787997316579350) (lf 120410684874907) (lf 120410684874907)) (lf 3440993))) (node (node (node (lf 13221666949) (lf 1080963975187660854) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 8486367063997741006900) (lf 55528894275589) (lf 55528894275589)) (node (lf 7822338331541218279556) (lf 7231754255613330292744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642341) (lf 855785095679164458) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473609) (lf 16107044871) (lf 3288473609) (lf 3288473609)) (node (lf 11879686315) (lf 125358956822628) (lf 11879686315) (lf 11879686315)) (node (lf 13758980237) (lf 882806691161735176) (lf 13758980237) (lf 13758980237)) (lf 140204310257855)) (node (node (lf 10671562903) (lf 14630977560) (lf 10671562903) (lf 10671562903)) (node (lf 169328347742228) (lf 8855473093253559795784) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794259) (lf 720657311219318804) (lf 1794259) (lf 1794259)) (lf 3522861)) (node (node (lf 4228128799) (lf 1144030864054321180) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117047) (lf 1144040764222521440) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321375) (lf 891797395594592282) (lf 15101321375) (lf 15101321375)) (lf 3457393))) (node (node (node (lf 9740205143286557491204) (lf 119860190306376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368103) (lf 1080983769416859700) (lf 1368103) (lf 1368103)) (node (lf 13893165251) (lf 5903633718300100444168) (lf 13893165251) (lf 13893165251)) (node (lf 132507192058063) (lf 936845486496284720) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1543675923) (lf 1144000077459849240) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 2080954) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 7674737322161552801800) (lf 14027448523) (lf 14027448523)) (lf 3178761)) (node (node (lf 10268893333) (lf 8855473066865280729112) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957911) (lf 8855464088253328293964) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 8191246162823429537812) (lf 1827027) (lf 1827027)) (lf 3408193)) (node (node (lf 14966579351) (lf 8855473069064303984668) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 136354877866086) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 936849888300892192) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 85770966892555)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139648178380824) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 116559775957036) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235326147) (lf 9396092940) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 855785095276511268) (lf 15369789637) (lf 15369789637))) (node (node (lf 95118293049477) (lf 1117009264881107028) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416491657) (lf 109963377180726) (lf 12416491657) (lf 12416491657)) (node (lf 14027399365) (lf 8191075019440519381000) (lf 14027399365) (lf 14027399365)) (node (lf 132507191877809) (lf 8191246189211708604484) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 8486529200181396406336) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 6494001588452941152268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326231)) (node (node (lf 120409073885339) (lf 98966515908636) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622839) (lf 126458065109076) (lf 16711622839) (lf 16711622839)) (node (lf 2040009) (lf 6494019608349008805910) (lf 2040009) (lf 2040009)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 1035926877187244039) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 17047060524) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 114361021104176) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 101166210678822) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 1117015861950873696) (lf 1433735) (lf 1433735)) (node (lf 102266259734699) (lf 1080973874214862920) (lf 102266259734699) (lf 102266259734699)) (node (lf 44535388921869) (lf 747672311913824264) (lf 44535388921869) (lf 44535388921869)) (lf 17114783927)) (node (node (lf 7822230218758660702340) (lf 8412634115505134338072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170915) (lf 14631370824) (lf 12148170915) (lf 12148170915)) (node (lf 132505178546321) (lf 936825695286984716) (lf 132505178546321) (lf 132505178546321)) (lf 3195173)) (node (node (lf 1279039888305586188) (lf 1144024266984456220) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 104466155389082) (lf 1080990369036763238) (lf 104466155389082) (lf 104466155389082)) (node (lf 120410617757850) (lf 936831192845123606) (lf 120410617757850) (lf 120410617757850)) (lf 3539297))) (node (node (node (lf 73735) (lf 126456320548966) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 112162266251316) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167501956) (lf 8190984947447971807240) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13282196226605860044900) (lf 891813893100847152) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5436219409) (lf 2080903) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 17047437498) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758931085) (lf 101164197412872) (lf 13758931085) (lf 13758931085)) (lf 140204243140798)) (node (node (lf 6715326495144419672198) (lf 8412724187497681911832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101167217918116) (lf 136352864600136) (lf 101167217918116) (lf 101167217918116)) (node (lf 14698569875) (lf 828753600833699860) (lf 14698569875) (lf 14698569875)) (lf 3309873)) (node (node (lf 6375596059) (lf 139652607737884) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 9150666047623862812768) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114587355) (lf 7674584212968361459744) (lf 17114587355) (lf 17114587355)) (lf 3375481))) (node (node (node (lf 10268844169) (lf 13422878792) (lf 10268844169) (lf 10268844169)) (node (lf 10847144907794593103878) (lf 123157382692916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 7305586267904576503816) (lf 1646665) (lf 1646665)) (node (lf 140203773452495) (lf 891820490707484740) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 7527046284777389129752) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 1144024269400375360) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 7674755336560062316552) (lf 13893198023) (lf 13893198023)) (lf 3293449)) (node (node (lf 88520954912905) (lf 17046896664) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841239) (lf 8855473095452583051340) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023647) (lf 999880488116797460) (lf 2023647) (lf 2023647)) (lf 3547567)) (node (node (lf 53328528777241) (lf 7527082324569524437036) (lf 53328528777241) (lf 53328528777241)) (node (lf 175926222913568) (lf 1144050660229972070) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025113761) (lf 855771897110446112) (lf 123710025113761) (lf 123710025113761)) (lf 702645113813434392)))) (node (node (node (node (lf 1597573) (lf 954848891969896476) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 14631141420) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 114359276273686) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 7674737337554715590692) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 918820095555379332) (lf 123159933149280) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 96768164659336) (lf 14631223350) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663051) (lf 828752500516749320) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 999906876395864132) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657349) (lf 12483493912) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607919) (lf 126456722931776) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085573325) (lf 765688909446594572) (lf 123709085573325) (lf 123709085573325)) (lf 3162395)) (node (node (lf 981871590655615122) (lf 100066027552796) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622745) (lf 136353669906516) (lf 12416622745) (lf 12416622745)) (node (lf 16711950549) (lf 891813891356016662) (lf 16711950549) (lf 16711950549)) (lf 3473749))) (node (node (node (lf 9463472261) (lf 1116991672695062580) (lf 9463472261) (lf 9463472261)) (node (lf 15235080355) (lf 119859251150900) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 114362363281476) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108012517094375590) (lf 8191237165519779430438) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695919) (lf 15301640203) (lf 1695919) (lf 1695919)) (node (lf 26941055131685) (lf 1008918479200059468) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104460) (lf 7453250292487068925960) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2039929)) (node (node (lf 30238247673875) (lf 8412670144302153367576) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388627) (lf 9150593976835685220424) (lf 12282388627) (lf 12282388627)) (node (lf 8855378520966094717072) (lf 7674521155976508391444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3309863)) (node (node (lf 88521223348365) (lf 112160655638556) (lf 88521223348365) (lf 88521223348365)) (node (lf 1432179870104141854) (lf 2080986) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1576312652513787934) (lf 828753601236353050) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3506533))) (node (node (node (lf 1122439) (lf 954868683179196480) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 8486457135990288580660) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106405347334) (lf 828743704423596040) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876173) (lf 1071957878195994672) (lf 1876173) (lf 1876173))) (node (node (lf 14026940557) (lf 6346382606463792283672) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 15302344804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 7674701293364533772296) (lf 6376005711) (lf 6376005711)) (lf 3195139)) (node (node (lf 18143619768329) (lf 9150593950447406153752) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 1144030867275546700) (lf 1499191) (lf 1499191)) (node (lf 186922681532436) (lf 882806691967041556) (lf 186922681532436) (lf 186922681532436)) (lf 3506485)) (node (node (lf 10805829787) (lf 8855446047466539712540) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833775) (lf 1144040764490956900) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587343) (lf 7305658338692754096160) (lf 17114587343) (lf 17114587343)) (lf 3473785))) (node (node (node (lf 106507) (lf 139651399606344) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 8855464075059188760628) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874311) (lf 7453178234893030866952) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080995317645164718) (lf 999907981276201030) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013723795) (lf 8486276976612030644248) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 999873891047030792) (lf 16040845519) (lf 16040845519)) (lf 3244301)) (node (node (lf 12416393365) (lf 7527046286976412385308) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 17047322700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023575) (lf 7674539171474529533974) (lf 2023575) (lf 2023575)) (lf 3260743)) (node (node (lf 87045020344130017658339344) (lf 1144013272941756460) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288670369) (lf 1144050660901060720) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 882793494874718240) (lf 15369789635) (lf 15369789635)) (lf 864774700399067160))))) (node (node (node (node (node (lf 286725) (lf 1008889888475185176) (lf 286725) (lf 286725)) (node (lf 106113677910169) (lf 8265006130714777223212) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115221553312) (lf 9127657480) (lf 106115221553312) (lf 106115221553312)) (node (lf 1876069) (lf 1071944679627227168) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 1080976069815566412) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637157) (lf 131953475846196) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 6493974564656153624584) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856716849) (lf 122058139566174) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801122323) (lf 7527082313574408159256) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446959) (lf 1080983770222166080) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 6272568601973985820684) (lf 62128917192783) (lf 62128917192783)) (lf 3293455)) (node (node (lf 1269787) (lf 94568469331996) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 8412724220483030745172) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843413) (lf 720658410730946582) (lf 1843413) (lf 1843413)) (lf 3195211))) (node (node (node (lf 1597587) (lf 11543085067) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624741008) (lf 8486529189186280128556) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 55531042021443) (lf 108862389141536) (lf 55531042021443) (lf 55531042021443)) (node (lf 1612349146718330950) (lf 7305703377987562766374) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 647215) (lf 1785867) (lf 647215) (lf 647215)) (node (lf 10994466657705893576714) (lf 17047142454) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416439491) (lf 828753600028393480) (lf 120410416439491) (lf 120410416439491)) (node (lf 135255098540210) (lf 936859780147445834) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 99516339626117) (lf 105563317338136) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460881) (lf 17047224384) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556937) (lf 936849886958714892) (lf 123709085556937) (lf 123709085556937)) (lf 3490077)) (node (node (lf 18143888236565) (lf 7822284264148849655836) (lf 18143888236565) (lf 18143888236565)) (node (lf 9150449853405433594008) (lf 1080987070501879904) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16711753881) (lf 7305793441184017317910) (lf 16711753881) (lf 16711753881)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 1026920779659116598) (lf 11074117765) (lf 11074117765)) (node (lf 29140078338083) (lf 139650460450868) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311429) (lf 6272523563778688778248) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 936839988938145830) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473613) (lf 15435874315) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510458380) (lf 14228602964) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082829) (lf 7674638242969750470664) (lf 114912724082829) (lf 114912724082829)) (lf 16712130745)) (node (node (lf 10256632915856606773254) (lf 1144030863785885720) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 20669964324) (lf 9150611991234194735176) (lf 20669964324) (lf 20669964324)) (node (lf 14698586323) (lf 7305631310497920057364) (lf 14698586323) (lf 14698586323)) (lf 3391789)) (node (node (lf 87971467526284) (lf 116558702215196) (lf 87971467526284) (lf 87971467526284)) (node (lf 140200686117051) (lf 1144039664710877280) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025195679) (lf 7305793443383040573466) (lf 123710025195679) (lf 123710025195679)) (lf 3342703))) (node (node (node (lf 9739988966106397196292) (lf 139650862735424) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 1026940573888315444) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 7674512142180183867400) (lf 13893181639) (lf 13893181639)) (node (lf 62129856897071) (lf 7674737344151785357360) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027071633) (lf 85772107743256) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 139653413290086) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 8191237149027105013768) (lf 6375989319) (lf 6375989319)) (lf 3482023)) (node (node (lf 1261025489527668744) (lf 9150611964845915668504) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 170427993604118) (lf 9150593979034708475980) (lf 170427993604118) (lf 170427993604118)) (node (lf 117112149942421) (lf 7674728321559367811092) (lf 117112149942421) (lf 117112149942421)) (lf 3244351)) (node (node (lf 12819095707) (lf 8855464061865049227292) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 1144046262049177700) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 193520556818512) (lf 7305703374689027883040) (lf 193520556818512) (lf 193520556818512)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 10200743947) (lf 286739) (lf 286739)) (node (lf 123705863938201) (lf 112161729380396) (lf 123705863938201) (lf 123705863938201)) (node (lf 13356277955) (lf 12349177868) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727093284) (lf 765702103586127908) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 95118293082253) (lf 1035944471588290644) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508041) (lf 1144050656874528820) (lf 12416508041) (lf 12416508041)) (node (lf 110514274869385) (lf 7305631303900850290696) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792259289136) (lf 891817186803892286) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 46732801187861) (lf 8855247886883911794712) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 123158187999296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192777) (lf 7674566187574735667212) (lf 62128917192777) (lf 62128917192777)) (lf 3227927)) (node (node (lf 120407194837147) (lf 981883685282676764) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288719513) (lf 8855464092651374805076) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843401) (lf 828753600967917590) (lf 1843401) (lf 1843401)) (lf 3490125))) (node (node (node (lf 1409359877) (lf 119858848129076) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 1144040760732860460) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 12349390886) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 891813892429758502) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 1026943869403299936) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 12886425664) (lf 102816082649251) (lf 102816082649251)) (node (lf 119860593516738) (lf 7453232278088559411208) (lf 119860593516738) (lf 119860593516738)) (lf 16712130743)) (node (node (lf 6641530511650192507012) (lf 1144024266716020760) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497320592) (lf 9150503904843137646664) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178579089) (lf 882782499758440460) (lf 132505178579089) (lf 132505178579089)) (lf 3244321)) (node (node (lf 1279039888305635348) (lf 9150449837458353291292) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 102816351084699) (lf 1117018066544164964) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489244874) (lf 7674737329858134196246) (lf 122060489244874) (lf 122060489244874)) (lf 3473761))) (node (node (node (lf 13221798021) (lf 1116992772206690358) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 105565196386356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 7305541231908302716936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 101166479114282) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957257) (lf 16107233392) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 1786042) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432133) (lf 891813890416492552) (lf 14027432133) (lf 14027432133)) (lf 140203773386943)) (node (node (lf 12282175639) (lf 1080983767537811480) (lf 12282175639) (lf 12282175639)) (node (lf 101716973740181) (lf 9150620998433449492552) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728707) (lf 6272631656766815633428) (lf 1728707) (lf 1728707)) (lf 3178801)) (node (node (lf 6375612447) (lf 1008926173768187932) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117039) (lf 131956428636256) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862863) (lf 6125057710773940551712) (lf 140202833862863) (lf 140202833862863)) (lf 3482023))) (node (node (node (lf 9731907717) (lf 1008916276754251848) (lf 9731907717) (lf 9731907717)) (node (lf 30239724199971) (lf 1117012566435889204) (lf 30239724199971) (lf 30239724199971)) (node (lf 15503777987) (lf 6124994647185017716744) (lf 15503777987) (lf 15503777987)) (node (lf 132507192058031) (lf 882809992917844030) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812111379) (lf 6641602569237720039448) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 139654621249656) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 8191246156226359771144) (lf 14027448519) (lf 14027448519)) (lf 3211529)) (node (node (lf 101715631349911) (lf 1144040759390683160) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 9150611993433217990732) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 891794097059708948) (lf 1728711) (lf 1728711)) (lf 3440961)) (node (node (lf 14966841503) (lf 131951865233436) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 17047535718) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556703776) (lf 999900283084193824) (lf 193520556703776) (lf 193520556703776)) (lf 116557292929035)))) (node (node (node (node (lf 1106053) (lf 810733703893778460) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 1144030865128063020) (lf 106113677861009) (lf 106113677861009)) (node (lf 13624729795) (lf 87970862596116) (lf 13624729795) (lf 13624729795)) (node (lf 15369789605) (lf 7305793448880598712356) (lf 15369789605) (lf 15369789605))) (node (node (lf 112710479093893) (lf 139652204494855) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589961) (lf 112162400469046) (lf 12416589961) (lf 12416589961)) (node (lf 13490495625) (lf 720650714149552136) (lf 13490495625) (lf 13490495625)) (node (lf 16174948529) (lf 891820485338775620) (lf 16174948529) (lf 16174948529))) (node (node (lf 99516339626131) (lf 954865385785163800) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 125357211287616) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 828753600296828940) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3408153)) (node (node (lf 120409073901723) (lf 8855247889082935050268) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 8855473099850629562452) (lf 12953526453) (lf 12953526453)) (node (lf 1646745) (lf 828755799991205910) (lf 1646745) (lf 1646745)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 1035926879402246196) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 1144046258291081260) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 13154844740) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 1071957877524906022) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695879) (lf 139653010219104) (lf 1695879) (lf 1695879)) (node (lf 102266125508770) (lf 1117002671233892424) (lf 102266125508770) (lf 102266125508770)) (node (lf 42336231399437) (lf 6494019600652427411464) (lf 42336231399437) (lf 42336231399437)) (lf 2023655)) (node (node (lf 7822230220957683957892) (lf 112160387203096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 1080983770759037000) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353681) (lf 6124994653782087483412) (lf 132506252353681) (lf 132506252353681)) (lf 3162407)) (node (node (lf 88521223397525) (lf 7822338307344378200092) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816283967642) (lf 139653413552230) (lf 102816283967642) (lf 102816283967642)) (node (lf 999919527894007962) (lf 999881587628425238) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391845))) (node (node (node (lf 188423) (lf 1523723) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 8855355988668131672116) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027628456416746422278) (lf 630578721601978376) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1974501) (lf 936849889374634032) (lf 1974501) (lf 1974501))) (node (node (lf 9731940489) (lf 2080779) (lf 9731940489) (lf 9731940489)) (node (lf 11879686309) (lf 1026943872825852000) (lf 11879686309) (lf 11879686309)) (node (lf 936861435992506508) (lf 1071957875511640072) (lf 936861435992506508) (lf 936861435992506508)) (lf 140203706269886)) (node (node (lf 1253401) (lf 8486511163792654336024) (lf 1253401) (lf 1253401)) (node (lf 101167217918100) (lf 17047289928) (lf 101167217918100) (lf 101167217918100)) (node (lf 1744981) (lf 6494019607249497178132) (lf 1744981) (lf 1744981)) (lf 3391797)) (node (node (lf 4228112407) (lf 8412724189696705167388) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866551) (lf 126459138850916) (lf 140200551866551) (lf 140200551866551)) (node (lf 14967070879) (lf 738678306798600224) (lf 14967070879) (lf 14967070879)) (lf 3408249))) (node (node (node (lf 13490069641) (lf 13422362635) (lf 13490069641) (lf 13490069641)) (node (lf 10847144912193109417990) (lf 8855446060660679245876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 7674521149379438624776) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 936856486981271620) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 7822194189957278826520) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 112163071557696) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 909801898499457032) (lf 14966972619) (lf 14966972619)) (lf 3326217)) (node (node (lf 101715631349909) (lf 1144050654995480600) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642742935) (lf 9150621000632472748108) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826967) (lf 6125012669280108625942) (lf 1826967) (lf 1826967)) (lf 3162439)) (node (node (lf 53330676293661) (lf 7822230229749414133804) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 136355548954736) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101206689) (lf 7305793446681575456800) (lf 15101206689) (lf 15101206689)) (lf 810731504870522904)))) (node (node (node (node (lf 1204359) (lf 1035913685262712860) (lf 1204359) (lf 1204359)) (node (lf 7084274890716363292816) (lf 1080983768879988780) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15235375299) (lf 93468823470106) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 8191246171619522560036) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 125358956404836) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166211170440) (lf 123157516910646) (lf 101166211170440) (lf 101166211170440)) (node (lf 12175202411205714526218) (lf 7305649318299359805448) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023603) (lf 1071964470836527172) (lf 2023603) (lf 2023603))) (node (node (lf 99516339658901) (lf 7527136356769936703512) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 8855473088855513284672) (lf 12953460909) (lf 12953460909)) (node (lf 132505178595533) (lf 828759097855049740) (lf 132505178595533) (lf 132505178595533)) (lf 3195163)) (node (node (lf 981886983952629915) (lf 954865386053599260) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 17047388244) (lf 16711622837) (lf 16711622837)) (node (lf 15101239449) (lf 936849887629803542) (lf 15101239449) (lf 15101239449)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 139650057429044) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 1008908583192756276) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 13154189380) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720617126) (lf 882796793409601574) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 927837191354318982) (lf 1080989263955099748) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131661) (lf 13691732044) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495237412451287052) (lf 828759097586614280) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 25233924200)) (node (node (lf 30238650343447) (lf 8486457120597125791768) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824099) (lf 1144037464076976200) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966672) (lf 8191029990041315360788) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3326247)) (node (node (lf 720662262378037388) (lf 1144026466007744540) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1432179319744348190) (lf 139654621511800) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 192420910841886) (lf 765696606027989018) (lf 192420910841886) (lf 192420910841886)) (lf 3539301))) (node (node (node (lf 1237127) (lf 119859653435456) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 116560312827956) (lf 12148056197) (lf 12148056197)) (node (lf 12027736546106338197510) (lf 7010429355525432049672) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876141) (lf 7305766433879904206896) (lf 1876141) (lf 1876141))) (node (node (lf 10805715081) (lf 7084252369413516525592) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 1080989267377651812) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 855758702970912776) (lf 7449747535) (lf 7449747535)) (lf 3227907)) (node (node (lf 18143619751945) (lf 1144037460855750680) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 14631403596) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681532436) (lf 936849887495585812) (lf 186922681532436) (lf 186922681532436)) (lf 3522869)) (node (node (lf 10805829783) (lf 9150593952646429409308) (lf 10805829783) (lf 10805829783)) (node (lf 140200551833759) (lf 131956697071716) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587295) (lf 7674593220167616217120) (lf 17114587295) (lf 17114587295)) (lf 3506553))) (node (node (node (lf 221195) (lf 954875280248963148) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 1144039661758087220) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 693629116385280008) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144046262788145326) (lf 108864000032838) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 12013756563) (lf 94568200896536) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 1144030866470240320) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 7231790286609372577804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3162383)) (node (node (lf 10805780617) (lf 7822194192156302082076) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361651925142) (lf 9150666036628746534988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967005335) (lf 6125039690877872898070) (lf 14967005335) (lf 14967005335)) (lf 3293511)) (node (node (lf 87046200935750735069642768) (lf 100067101294636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115624272048) (lf 81372987424776) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789603) (lf 7674737335355692335136) (lf 15369789603) (lf 15369789603)) (lf 900803497418096664))))) (node (node (node (node (node (lf 548869) (lf 1026904286984699928) (lf 548869) (lf 548869)) (node (lf 123708011454623) (lf 105564659515436) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 81373255860236) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 828753601907441700) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 119860995612756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508069) (lf 136351522422836) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 828750301493461000) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792662138960) (lf 130854232637544) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 29139004497941) (lf 8412526029114077249560) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 1117012567241195584) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 6493929530858903093260) (lf 53331750395977) (lf 53331750395977)) (lf 3326223)) (node (node (lf 10404098780955983101962) (lf 1144008873821437980) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416639157) (lf 123159530176596) (lf 12416639157) (lf 12416639157)) (node (lf 1745097) (lf 6272631657866327261206) (lf 1745097) (lf 1745097)) (lf 3391821))) (node (node (node (lf 1597603) (lf 864790093561856052) (lf 1597603) (lf 1597603)) (node (lf 8265006124671490523280) (lf 125355869110316) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 46734412161093) (lf 114359947362336) (lf 46734412161093) (lf 46734412161093)) (node (lf 1612345848116068390) (lf 7674638259462424887334) (lf 1612345848116068390) (lf 1612345848116068390))) (node (node (lf 81605370723245044590002182) (lf 136354072682616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 119859653853248) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 113263389532354) (lf 7010510420318724866056) (lf 113263389532354) (lf 113263389532354)) (node (lf 17114800375) (lf 8781587038866296668234) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108525670533) (lf 9150449835259330035736) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174817457) (lf 1144050657679835200) (lf 16174817457) (lf 16174817457)) (node (lf 114912724066449) (lf 101164465848332) (lf 114912724066449) (lf 114912724066449)) (lf 3522845)) (node (node (lf 18143888236557) (lf 8412580074508629049372) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 1035953273251348580) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867118911640) (lf 7674728322658879438870) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3342687))) (node (node (node (lf 13221601413) (lf 1035927978913873974) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275619) (lf 7822284277342989189172) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 6493884492663606050824) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243913) (lf 7305703380186586021930) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957261) (lf 1080990363466727526) (lf 5435957261) (lf 5435957261)) (node (lf 1351104630041640972) (lf 1080980471284629588) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13758980293) (lf 792708308187611144) (lf 13758980293) (lf 13758980293)) (lf 16712122552)) (node (node (lf 100615582834835) (lf 1008926173499752472) (lf 100615582834835) (lf 100615582834835)) (node (lf 20669964308) (lf 1144039663100264520) (lf 20669964308) (lf 20669964308)) (node (lf 14295916739) (lf 7674566191972782178324) (lf 14295916739) (lf 14295916739)) (lf 3440941)) (node (node (lf 2214846491) (lf 8855392004271011168284) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 126458870415456) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 882790196339834906) (lf 15101321423) (lf 15101321423)) (lf 3408241))) (node (node (node (lf 79791760533807327459983364) (lf 918844284206678088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 1035947773143072820) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486189767) (lf 8191020976244990836744) (lf 127007486189767) (lf 127007486189767)) (node (lf 13503521126143398363182) (lf 891809490222497840) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027202705) (lf 8855139800492854706200) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 16107651184) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 882780300735184904) (lf 7449731143) (lf 7449731143)) (lf 3514795)) (node (node (lf 88520954929301) (lf 1144039659879039000) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091763) (lf 8486529206778466173004) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295802005) (lf 882786897804951572) (lf 14295802005) (lf 14295802005)) (lf 3309887)) (node (node (lf 14966579355) (lf 1144039660147474460) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588483047582) (lf 1144050660095754340) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 193520556818464) (lf 882806692772347936) (lf 193520556818464) (lf 193520556818464)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 1080947482513244184) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 1144026467081486380) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713411) (lf 111060070252556) (lf 13624713411) (lf 13624713411)) (node (lf 195719848296484) (lf 7305703376888051138596) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 112710479126669) (lf 14227767307) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589989) (lf 12483739702) (lf 12416589989) (lf 12416589989)) (node (lf 14027399367) (lf 7453205256490795139080) (lf 14027399367) (lf 14027399367)) (node (lf 16175194321) (lf 936853183077679166) (lf 16175194321) (lf 16175194321))) (node (node (lf 46732801122309) (lf 9150395792063801491480) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124835161333678096) (lf 9150593972437638709312) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750363153) (lf 7305649320498383061004) (lf 53331750363153) (lf 53331750363153)) (lf 3277079)) (node (node (lf 102814874558611) (lf 8412526031313100505116) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184567) (lf 9150611997831264501844) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040033) (lf 7231871356900223533078) (lf 2040033) (lf 2040033)) (lf 3539277))) (node (node (node (lf 2483101701) (lf 1008905281637974068) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 131952938975276) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 12349423658) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941383) (lf 909828290939273254) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 1035951068658057312) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 1026930678686318664) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1679437) (lf 7674593206973476683784) (lf 1679437) (lf 1679437)) (lf 17114783975)) (node (node (lf 7822122132367603810436) (lf 981896879153971224) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 116561655005256) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 7674737324360576057356) (lf 132506252353737) (lf 132506252353737)) (lf 3277089)) (node (node (lf 1279039888305635340) (lf 1144019868937879580) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 104466155454634) (lf 139653279334500) (lf 104466155454634) (lf 104466155454634)) (node (lf 122060489244826) (lf 8191246163922941165590) (lf 122060489244826) (lf 122060489244826)) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 139650190983175) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 109963242962996) (lf 11611185315) (lf 11611185315)) (node (lf 8412670170696942895236) (lf 7453115184498247565320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 7674737340853250474026) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 16107044875) (lf 3288604689) (lf 3288604689)) (node (lf 11611234469) (lf 131956026589296) (lf 11611234469) (lf 11611234469)) (node (lf 114912724033677) (lf 936849886690279432) (lf 114912724033677) (lf 114912724033677)) (lf 140204243271902)) (node (node (lf 12282159251) (lf 1117012564556840984) (lf 12282159251) (lf 12282159251)) (node (lf 99517816152213) (lf 1144040762611908680) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 6493992585651732906004) (lf 1728659) (lf 1728659)) (lf 3211569)) (node (node (lf 2080595991) (lf 14631010332) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117023) (lf 136354475212896) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862815) (lf 828752502127362080) (lf 140202833862815) (lf 140202833862815)) (lf 3506545))) (node (node (node (lf 10268778629) (lf 1026930675263766600) (lf 10268778629) (lf 10268778629)) (node (lf 56628540203047) (lf 139652607934516) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503843527) (lf 828744803935240200) (lf 15503843527) (lf 15503843527)) (node (lf 140203907735759) (lf 891817192172601406) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1812127763) (lf 837764098891808792) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 8412616123096857378880) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 891787499989942280) (lf 14966989007) (lf 14966989007)) (lf 3227913)) (node (node (lf 10805780631) (lf 131951596797976) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091735) (lf 1144039663368699980) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728663) (lf 7674755343157132083220) (lf 1728663) (lf 1728663)) (lf 3506497)) (node (node (lf 1318945) (lf 136349911810076) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 9150666050922397696102) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321425) (lf 101165808025632) (lf 15101321425) (lf 15101321425)) (lf 123154362793995)))) (node (node (node (node (lf 1204357) (lf 819740903148535836) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 1008926174841929772) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161600707) (lf 12349243412) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 7674728330355460833316) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552966797) (lf 139652204912724) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099600830600) (lf 116560447045686) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399305) (lf 6272631650169745866760) (lf 14027399305) (lf 14027399305)) (node (lf 132507124760752) (lf 8191291225207982391364) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117108525670547) (lf 119859250921496) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 8855464081656258527296) (lf 12953460911) (lf 12953460911)) (node (lf 101553901350691461298454544) (lf 7231871351402665394188) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3490073)) (node (node (lf 120409073868947) (lf 9150395794262824747036) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288703129) (lf 1144040763417215060) (lf 106115288703129) (lf 106115288703129)) (node (lf 2039961) (lf 855785094336987158) (lf 2039961) (lf 2039961)) (lf 3391829))) (node (node (node (lf 4630618117) (lf 12080701492) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 1144050656337657900) (lf 11476983971) (lf 11476983971)) (node (lf 117111747322053) (lf 13960151120) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 7305793449980110340134) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433759) (lf 1035953267681312868) (lf 1433759) (lf 1433759)) (node (lf 102266259726498) (lf 954875283671515212) (lf 102266259726498) (lf 102266259726498)) (node (lf 44535388872717) (lf 828755799051681800) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943)) (node (node (lf 7822230220957885309060) (lf 8855355973274968883224) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550856883) (lf 8412724213885960978504) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906966728) (lf 828744804740546580) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3211559)) (node (node (lf 88521223397517) (lf 8265060165114212745244) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 16107913328) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7674566195271317061658) (lf 1826911) (lf 1826911)) (lf 3424613))) (node (node (node (lf 319495) (lf 136351925198968) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 1144026467618357300) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 5534689829625983565832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974477) (lf 999900284157935664) (lf 1974477) (lf 1974477))) (node (node (lf 10805715085) (lf 1117024658043895920) (lf 10805715085) (lf 10805715085)) (node (lf 11879686285) (lf 15033909344) (lf 11879686285) (lf 11879686285)) (node (lf 5436465227) (lf 7231979435594699227144) (lf 5436465227) (lf 5436465227)) (lf 1148553160883421374)) (node (node (lf 18143619768341) (lf 123155503644696) (lf 18143619768341) (lf 18143619768341)) (node (lf 99517749035156) (lf 9150666034429723279432) (lf 99517749035156) (lf 99517749035156)) (node (lf 22817710148) (lf 7674638249566820237332) (lf 22817710148) (lf 22817710148)) (lf 3424565)) (node (node (lf 6375596055) (lf 8486511165991677591580) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866543) (lf 8855473108646722584676) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612367) (lf 828753601639006240) (lf 140202699612367) (lf 140202699612367)) (lf 3424633))) (node (node (node (lf 13490135177) (lf 1080973870792310856) (lf 13490135177) (lf 13490135177)) (node (lf 12282290339) (lf 8486529193584326639668) (lf 12282290339) (lf 12282290339)) (node (lf 57729259987013) (lf 675614717875765256) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144046262788341966) (lf 107764488405060) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 14161191059) (lf 981879286967664664) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 981901279884902464) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 8191291192222633558024) (lf 16040714443) (lf 16040714443)) (lf 3178765)) (node (node (lf 10805780629) (lf 6641602571436743295004) (lf 10805780629) (lf 10805780629)) (node (lf 135802505322647) (lf 131955086458956) (lf 135802505322647) (lf 135802505322647)) (node (lf 2023623) (lf 828747003898052630) (lf 2023623) (lf 2023623)) (lf 3211591)) (node (node (lf 53328528744465) (lf 981883686356418604) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691389089) (lf 17047617648) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709957996704) (lf 7674728328156437577760) (lf 123709957996704) (lf 123709957996704)) (lf 819738704125280280)))) (node (node (node (node (lf 1335431) (lf 10469212171) (lf 1335431) (lf 1335431)) (node (lf 8264866511433774596240) (lf 1117012565899018284) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8338874188302428700867) (lf 114359544709146) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 891802893152731172) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828892453732493) (lf 126458468032614) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101166882275464) (lf 125356540198966) (lf 101166882275464) (lf 101166882275464)) (node (lf 113813212455107) (lf 7453223270889304653832) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 8191291226307494019142) (lf 1859795) (lf 1859795))) (node (node (lf 117108525703317) (lf 7822284261949826400280) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686289) (lf 1144040762075037760) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 7674638245168773726220) (lf 123709085573321) (lf 123709085573321)) (lf 3391773)) (node (node (lf 981886983818403986) (lf 119859250954268) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526425) (lf 1144046260975435860) (lf 12953526425) (lf 12953526425)) (node (lf 14295834777) (lf 999900282413105174) (lf 14295834777) (lf 14295834777)) (lf 3539285))) (node (node (node (lf 11074084997) (lf 864791193073483830) (lf 11074084997) (lf 11074084997)) (node (lf 15235113123) (lf 1026922981702271028) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 5903588682303826657288) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243941) (lf 7674737338654227218470) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 139653278367751) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 119860996030548) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 7231916385199915925512) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 25233924200)) (node (node (lf 84022336846697872777953286) (lf 116558433779736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 8486529204579442917448) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906933904) (lf 675621314945531924) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3162411)) (node (node (lf 87971467575444) (lf 8265096193911231774748) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115691405495) (lf 8486529217773582450784) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321435) (lf 936849887898239002) (lf 15101321435) (lf 15101321435)) (lf 3457383))) (node (node (node (lf 1368199) (lf 1035933476472012864) (lf 1368199) (lf 1368199)) (node (lf 15369412773) (lf 8855392017465150701620) (lf 15369412773) (lf 15369412773)) (node (lf 113812943986883) (lf 7231790284410349322248) (lf 113812943986883) (lf 113812943986883)) (node (lf 1679533) (lf 7305793455477668479024) (lf 1679533) (lf 1679533))) (node (node (lf 11879456905) (lf 7822122132363240767512) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 139653279072356) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 7305793433487435923464) (lf 5302214727) (lf 5302214727)) (lf 3252619)) (node (node (lf 1261025489527685140) (lf 8486529178191163850776) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1396149973036613654) (lf 1080983771027472460) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 186922681532436) (lf 999900282278887444) (lf 186922681532436) (lf 186922681532436)) (lf 3359031)) (node (node (lf 12819112095) (lf 1144037461124186140) (lf 12819112095) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 136354743648356) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9371954918371161129118) (lf 747685506053357600) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3539321))) (node (node (node (lf 352267) (lf 1026932874287022156) (lf 352267) (lf 352267)) (node (lf 15503646887) (lf 126455917625396) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 6051252706886319079432) (lf 57729259986953) (lf 57729259986953)) (node (lf 9372026984762097385646) (lf 1071965575314260038) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161240211) (lf 8855211858086892765208) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 1008926176184107072) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 7453151215494289850380) (lf 1712209) (lf 1712209)) (lf 3211535)) (node (node (lf 12416458905) (lf 981879287236100124) (lf 12416458905) (lf 12416458905)) (node (lf 9076626847213796245654) (lf 1026940576035799124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14161600663) (lf 828750302432985110) (lf 14161600663) (lf 14161600663)) (lf 3342663)) (node (node (lf 87046201075363972919787536) (lf 119859251085356) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115624272032) (lf 87970057289736) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007363) (lf 891800694129475616) (lf 15504007363) (lf 15504007363)) (lf 918817895927611416))))) (node (node (node (node (node (lf 286731) (lf 1035911486239457304) (lf 286731) (lf 286731)) (node (lf 88521223381137) (lf 109962706092076) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294659) (lf 84671790792716) (lf 4765294659) (lf 4765294659)) (node (lf 195720049893444) (lf 828755800930730020) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 81000833945388945089052676) (lf 1008922873824018516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11208532105) (lf 17047126068) (lf 11208532105) (lf 11208532105)) (node (lf 12101532530700077006856) (lf 7010483398720960593928) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1657386792662138928) (lf 7305793463174249873470) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46731190542357) (lf 8486313005409049673752) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 8412724209487914467392) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 7305586270103599759372) (lf 62127843418185) (lf 62127843418185)) (lf 3162391)) (node (node (lf 1270031589404983306) (lf 837768497206820892) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 101717107974297) (lf 8486529211176512684116) (lf 101717107974297) (lf 101717107974297)) (node (lf 2040021) (lf 6493992586751244533782) (lf 2040021) (lf 2040021)) (lf 3440973))) (node (node (node (lf 873787397950718084) (lf 900818890580885556) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2617548835) (lf 1144039661221216300) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 10738270240) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 855785095410728998) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 17047437447) (lf 1187975) (lf 1187975)) (node (lf 102816082665643) (lf 1026926280639807552) (lf 102816082665643) (lf 102816082665643)) (node (lf 119860593524939) (lf 7231871349203642138632) (lf 119860593524939) (lf 119860593524939)) (node (lf 16712130791) (lf 1071971067906293840) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136348821) (lf 1144019868669444120) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686353) (lf 981896882375196744) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353741) (lf 7305793435686459179020) (lf 132506252353741) (lf 132506252353741)) (lf 3178785)) (node (node (lf 15944730714125) (lf 8486367050803601473564) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 15302606948) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 8191237156723686408214) (lf 122610245066907) (lf 122610245066907)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 981890283963154484) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 828739306377019400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755017) (lf 792726999885283370) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731785) (lf 1117019160485757030) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 139652205330516) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 855785093397463048) (lf 112713566560397) (lf 112713566560397)) (lf 140204310388927)) (node (node (lf 100615985504407) (lf 1026940572009267224) (lf 100615985504407) (lf 100615985504407)) (node (lf 169328347742228) (lf 126457259802696) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916691) (lf 8191075026037589147668) (lf 14295916691) (lf 14295916691)) (lf 3506477)) (node (node (lf 2214846487) (lf 9150539909450900865052) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372703) (lf 8855473106447699329120) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114603743) (lf 7674737332057157451802) (lf 17114603743) (lf 17114603743)) (lf 3441009))) (node (node (node (lf 9740205138888510980100) (lf 954873081225707592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 14631206964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 666607518621007880) (lf 15503794375) (lf 15503794375)) (node (lf 140203907735783) (lf 7674755358550294872112) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7674638256168252833928) (lf 9150287705672744402968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 16644522104) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 7453376393276635529224) (lf 7449862223) (lf 7449862223)) (lf 3547567)) (node (node (lf 101715094462613) (lf 126454038577176) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957927) (lf 125358016593996) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112082825364) (lf 7674737328758622568468) (lf 117112082825364) (lf 117112082825364)) (lf 3350935)) (node (node (lf 12819095703) (lf 126454307012636) (lf 12819095703) (lf 12819095703)) (node (lf 9371806279240076607646) (lf 131956831289446) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1585320401457250336) (lf 891813892027105312) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 83571943604235)))) (node (node (node (node (lf 548899) (lf 1116976279532273688) (lf 548899) (lf 548899)) (node (lf 123705863938193) (lf 8412670155297269645356) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 114358605185036) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 792723701350400036) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 112711552868493) (lf 1080980467862077524) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879620745) (lf 105565330604086) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614601) (lf 7674566185375712411656) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175194289) (lf 7674737355146901635140) (lf 16175194289) (lf 16175194289))) (node (node (lf 86321931657363) (lf 1144013271599579160) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 1144037463540105280) (lf 11879702701) (lf 11879702701)) (node (lf 62127843385361) (lf 738667311682322444) (lf 62127843385361) (lf 62127843385361)) (lf 3293463)) (node (node (lf 120407060603027) (lf 8486313007608072929308) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639129) (lf 1144039663905570900) (lf 12416639129) (lf 12416639129)) (node (lf 1843353) (lf 7674593214670058078230) (lf 1843353) (lf 1843353)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 1026919680147488820) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 136350985551916) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 12349472816) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 936849888703545382) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 15033171979) (lf 1302663) (lf 1302663)) (node (lf 95669055742114) (lf 13423296584) (lf 95669055742114) (lf 95669055742114)) (node (lf 44535388921925) (lf 8191102041038283653128) (lf 44535388921925) (lf 44535388921925)) (lf 2089207)) (node (node (lf 7822230220957885309074) (lf 8265060162915189489688) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550840499) (lf 1144030867007111240) (lf 12550840499) (lf 12550840499)) (node (lf 123709085524113) (lf 891789699013197836) (lf 123709085524113) (lf 123709085524113)) (lf 3178789)) (node (node (lf 1279038238836817932) (lf 109961632350236) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466155454618) (lf 15436824678) (lf 104466155454618) (lf 104466155454618)) (node (lf 122060489179290) (lf 891795196571336726) (lf 122060489179290) (lf 122060489179290)) (lf 3514795))) (node (node (node (lf 1105927) (lf 109963646132296) (lf 1105927) (lf 1105927)) (node (lf 12148056227) (lf 981896881033019444) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172895966150788) (lf 7674476113383164837896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 882806693846089776) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436088337) (lf 16644104312) (lf 5436088337) (lf 5436088337)) (node (lf 11611234445) (lf 136354073100408) (lf 11611234445) (lf 11611234445)) (node (lf 14027432077) (lf 999900281473581064) (lf 14027432077) (lf 14027432077)) (lf 140204243271870)) (node (node (lf 12282224791) (lf 139652607705112) (lf 12282224791) (lf 12282224791)) (node (lf 101716973625493) (lf 131954818023496) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 738671709728833556) (lf 14698569923) (lf 14698569923)) (lf 3244337)) (node (node (lf 4228112411) (lf 1080983767806246940) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 17047486560) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070927) (lf 7305649331493499338784) (lf 14967070927) (lf 14967070927)) (lf 3252619))) (node (node (node (lf 13490004101) (lf 1035937874518523976) (lf 13490004101) (lf 13490004101)) (node (lf 10846928735012479320070) (lf 8412724202890844700724) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486430125394151096454) (lf 7231799291609604079624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203907735727) (lf 104465953521726) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10134659219) (lf 7084324427007554584600) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 109964048269376) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 8781541966586139164680) (lf 16040730831) (lf 16040730831)) (lf 3260681)) (node (node (lf 12416393367) (lf 136349643374616) (lf 12416393367) (lf 12416393367)) (node (lf 105015642841255) (lf 126457528238156) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827015) (lf 936830093333495828) (lf 1827015) (lf 1827015)) (lf 3522881)) (node (node (lf 35736342732825) (lf 17046929436) (lf 35736342732825) (lf 35736342732825)) (node (lf 1441187619047604256) (lf 1144046262183395430) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321377) (lf 1071957877122252832) (lf 15101321377) (lf 15101321377)) (lf 1105931)))) (node (node (node (node (lf 1335429) (lf 900805696441352220) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 1035947772606201900) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235342531) (lf 108861583835156) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 882795693897973796) (lf 15369543845) (lf 15369543845))) (node (node (lf 774704907479523460) (lf 123159932829703) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101166882275492) (lf 1026940574022533174) (lf 101166882275492) (lf 101166882275492)) (node (lf 936859236700815496) (lf 6493992579054663139336) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023651) (lf 936856481612562500) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 1026922979823222808) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686383) (lf 1144039662563393600) (lf 16174686383) (lf 16174686383)) (node (lf 114912858317001) (lf 7674593209172499939340) (lf 114912858317001) (lf 114912858317001)) (lf 3522841)) (node (node (lf 837756402579759250) (lf 1144013271868014620) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136902151184565) (lf 131955623329876) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101239497) (lf 882806692101259286) (lf 15101239497) (lf 15101239497)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 12080021515) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 918836590645182516) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 1507432) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071983720075411622) (lf 7674728331454972461094) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695903) (lf 15301640199) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 119860459159628) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104516) (lf 7305676339897124077576) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2023607)) (node (node (lf 1237015) (lf 9150503878454858579992) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 123158724870216) (lf 12282388643) (lf 12282388643)) (node (lf 8265082710607389065360) (lf 7305586274501646270484) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227943)) (node (node (lf 86322065875085) (lf 8412634117704157593628) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 16644784248) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1576312652513787934) (lf 828752501724708890) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3457381))) (node (node (node (lf 581639) (lf 900825487650652224) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 8412670159695316156468) (lf 11611185285) (lf 11611185285)) (node (lf 12027736542807803314182) (lf 6124985639985762959368) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1974445) (lf 101166881767472) (lf 1974445) (lf 1974445))) (node (node (lf 11879456909) (lf 139654620831864) (lf 11879456909) (lf 11879456909)) (node (lf 11611185293) (lf 1035953271103864932) (lf 11611185293) (lf 11611185293)) (node (lf 5436465223) (lf 7305766411889671651336) (lf 5436465223) (lf 5436465223)) (lf 3187075)) (node (node (lf 13745439023113) (lf 8855446045267516456984) (lf 13745439023113) (lf 13745439023113)) (node (lf 101167217803412) (lf 116561923440716) (lf 101167217803412) (lf 101167217803412)) (node (lf 22817710100) (lf 855785094202769428) (lf 22817710100) (lf 22817710100)) (lf 3473717)) (node (node (lf 6375858207) (lf 123155772080156) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866527) (lf 9150621013826612281444) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612319) (lf 7231871362397781671968) (lf 140202699612319) (lf 140202699612319)) (lf 3449251))) (node (node (node (lf 7379382255801213173892) (lf 1117002667811340360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 125356405981236) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 828747002958528520) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144046262788341934) (lf 936857586492899398) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10403111059) (lf 8264916047727113371672) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 8486457142587358347328) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 936823496263729160) (lf 16040714439) (lf 16040714439)) (lf 3195149)) (node (node (lf 10268876937) (lf 7084324429206577840156) (lf 10268876937) (lf 10268876937)) (node (lf 7010591510958326464662) (lf 136353133035596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1630359) (lf 7305604289999667413014) (lf 1630359) (lf 1630359)) (lf 3227975)) (node (node (lf 53330676293657) (lf 98967589650476) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 17047683192) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 8191237162221244547104) (lf 15504023779) (lf 15504023779)) (lf 102264783036440)))) (node (node (node (node (lf 1597575) (lf 1116978478555529244) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773784) (lf 139652607868972) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1613893) (lf 12349341728) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 936838889426518052) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828892453707908) (lf 1785863) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166882259080) (lf 131953610063926) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410416455883) (lf 6272640657369000624136) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 936857581124190278) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190661) (lf 8412580072309605793816) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 131954281152576) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178595529) (lf 792710507210866700) (lf 132505178595529) (lf 132505178595529)) (lf 3440925)) (node (node (lf 981886983952621714) (lf 1026922980091658268) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711688377) (lf 1026943874973335648) (lf 16711688377) (lf 16711688377)) (node (lf 16711852185) (lf 101165136936982) (lf 16711852185) (lf 16711852185)) (lf 3244383))) (node (node (node (lf 13221568645) (lf 900819990092513334) (lf 13221568645) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 12483723316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 6051162634893771505672) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 891803992664358950) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 139653278654564) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 1008922877246570580) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 7305703361494888349704) (lf 114912724082885) (lf 114912724082885)) (lf 3080313)) (node (node (lf 10256524826167014998022) (lf 8855392002071987912728) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 6863008549520194945170) (lf 125357748158536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8855446076609772716176) (lf 6125039689778361270292) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3195179)) (node (node (lf 87971467575436) (lf 8412670146501176623132) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115691405487) (lf 125359358771296) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 999900282681540634) (lf 123710025195727) (lf 123710025195727)) (lf 3309929))) (node (node (node (lf 1630343) (lf 12885426183) (lf 1630343) (lf 1630343)) (node (lf 15369281669) (lf 9150539922645040398388) (lf 15369281669) (lf 15369281669)) (node (lf 13490512067) (lf 7305577260705321746440) (lf 13490512067) (lf 13490512067)) (node (lf 131956697825452) (lf 7674728336952530599984) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14026940553) (lf 8412417942723020161048) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 15436562534) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 7453367386077380771848) (lf 6375989323) (lf 6375989323)) (lf 3318163)) (node (node (lf 1261021641035644936) (lf 125354526933016) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 170428463505446) (lf 8412724216084984234060) (lf 170428463505446) (lf 170428463505446)) (node (lf 14295916741) (lf 7305793440084505690132) (lf 14295916741) (lf 14295916741)) (lf 3522871)) (node (node (lf 14966595743) (lf 8486529180390187106332) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588751548590) (lf 17047519332) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1843297) (lf 828755800662294560) (lf 1843297) (lf 1843297)) (lf 3187075))) (node (node (node (lf 614411) (lf 13690830855) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 8855473082258443518004) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874309) (lf 6125039683181291503624) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712428351662) (lf 111063023288394) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7748434236364146507923) (lf 1144008873553002520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 1026940574693621824) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412361) (lf 7674512144379207122956) (lf 53331750412361) (lf 53331750412361)) (lf 3244303)) (node (node (lf 12416393353) (lf 8264916049926136627228) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651826838) (lf 14631469140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966907031) (lf 7305631311597431685142) (lf 14966907031) (lf 14966907031)) (lf 3457353)) (node (node (lf 106113677910173) (lf 12483657772) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115624206496) (lf 108860778528776) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007331) (lf 936836690403262496) (lf 15504007331) (lf 15504007331)) (lf 954846692946640920))))))
set_option maxRecDepth 524288 in
private def p28902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c4e78980628823104420786a29e57010c16b84d101353c7e0e887809e2f0f741ef82ff1e2b1abc786c5c70d991f3e3748707027d00ce16f80c300660afc3e747e381c614da3f0c70d02851f7e35b838086ff1adc1bc437786ee1a6c1bf47d784e63ccc22a47cf80f23caa3e5c0791e3d1f0e02a8f0c8daf015c36b46dd85ce1b723e0c4df1e5d1efe02f8f768f7b071c79642a585ca0a92033c05100cd018e028806280d30144034406580a20192044c0790111061603d8184830f01ec0c3445780ae115a22ac05708a9021603c808488a7015c229445b80ae116a22cc05708b109ce02a82728287014c0a1413f80a604fa0a0c053028104f6029813c893701fc24d408780f2021a3dac509096d1ebe3eb87b48f0b1f8c3c247438fc61d0a38ec7e30e3900463e780108f031f7c78a47718fbe1e023b7c7710edd1d6e3b8875a8e931dc43a447258ee21c9238bc7710e2d1eb63d787ac8f371ebc3cd478b8f5e1e2a391c7af0e451ede3e587bc8f131f2c3c4477f8f961dfa3d2c7cb0f6d1d9e3b387c28f471d9c3d247938ece1e4a3d0c7a30f7d1cc63e087a08e5b1f0439646d98fc21b6236dc7e10e61004636d80108db31b6400841f9818e01440fc4b73808e2dca140c05d050111be02f846e82a3016c0a8407780b201da0b3c1671ec53b1601f8ec49d570174755416b80b6076c0b5815083f307e4031416583b6016c0b28f169e6303247984f7d83be17bc10e4f098bba1d962a485b08ec71e8c3b2473785ce01540e783b71e121cdc3e787629ef71bd438cc7df0e313de6011844e8e030be433f427180aa09c2052c70101493dde07284eb01753dd60728f7389da02ea78fcf1f01113dc618a80ba9edf0c5c05d4f6d8ee61ba27b5c7710ede0fc27b4c71b0ee93d9e1c783789ecb16d42c047838eea1f843c1477785da02ea190c32101751bfe070821c8df7029437d86ff0fbe1f3c37487771eca114a36ec1cf00f61b727b2c00500cd002e1ad800a8dbb03b41ad86dc8e831bb43a0478f8f1e144a295c52b01751c1638280a49e5b01440ac813e9e2b1bec0524f0d9e1a09c2137c05104dd1ce6376874e84df00b4031400b80a23cb43d1873904de002c0018f149e5b0144378870f1e593d8e0778f448efb1d9c3be4f1f9e3e029237ec6fd01493d867ae83f083f33d0c0fc4f5f85e20f8a151c07d05451cd606b82d10e693d763ea876a9eb73d644848a5b020e26427accf59020a04244e14f59927a042c4714f5782da1602372c6e50f353d5629f85e48fab1f5c3ea47038e0602923cac7e30f293d4e27b85809ea318fc56c4f4f85060de27a6c21107fd3d2e31f8eb69daf035476b4f4987ce07742014f4789de02ea399c0d30e653d1602d81e706da054239ec7df0e793d0e39586ed8f9e1bb2798c0551e611b7602986dc9e83038c2f982229e7f02dc1f34f2986861c2e77c86bc8dbb029437f86dd0e16050a39fc73f1e520c2a0b8c03b02e13cc601580628def1f8437b4f039e060c2a39ac043012d0a9603e805504563cc415287351e7b1f8439f4f3b8422100a79cc0551e613c7e37d87df0de91cce01c80968dbf00e401d81c08daf1ccc39c86d70dbe1ba43bd8f1e9e6f1bfc0524f1f9e3e019a79ac7cf0eed3cce39c87a30ef53cc611582709e5f102422d4f2d80c6000409e4f2b810a0c2437b8f298fc21d32793c4e901753c8e79180a49e433c840524f258f9e1c2a791c70b0f9e1bfa790c7010e1a04f23a8c6df0ea13c7e00284549daf06e476b47078fbe1c1a78dc0531e353c7617d837c9e031f7c399471b8fc21c6a3b9c7df0ee51c9e06681f9014a3c043934f1b81da3c6605286ff0dba1c2c09f4f1781de054278ac13d00c63c4e38387df0dd13c460668f049e1f1b7c39c4f0d8e72029436f87029e170bdc1584f09845609ba783c0f7033d3c161848f03814a1d2c780c7df0df53b5e02080968f9302ac1f346e38dc61f221f0c25d16d50f7e1f080b507bd1d7e33386ce8dcf142c3278ed684731b9c3af4237846e08e435146e58dca1f6a77fc1f10bc93bf60a5837c9df7191c35d4ef98fa61d4e3f187528dc31f54370876b07d53bde19683529deb1b943d685e49de708c401347e583ee0fb23aec7e50eb93bc60f983ec8eab1d541f686e10ed53bbe197812106a51e5e3eb87969ddb1a9436747158dca1c52775c3af07620cec1574ee99dca1a8a773c71f06531f5c3aa431986520c6405d4ee58042008c3004ee3811a083c0df4ee1847a3b7e17c82ae9dbb083404681be9db70bdc1564ed985ea0aba76bc6bb0bc614fe3ea87d70f5114d629a80ad0a7d3b5600a802308913b4e1d783b3045e3b4617b82ae9d9f0f0c1d74b73869a03cc0954b7189e2104c2554b6b87260d425b4cb6916d618f43248b7296d72dec31f8b7096d32dac5b4864316c91d863ef87609d9b02b405b821c82e3016406d817100ed1c363e0870c9d970cbc1a84ec983be1abc2ee42338166009a118c23104661a8a763c4f901753b1606d805902f6124c03b4ec382ea1692112c0ef0259087e11280a9043d3b06276853c9d7f02d41104ebd81c20caa75dc26504a6009a75cc2f905613ade35e86091d6b1f4c3d9c7e30f653ace33886328a3b147429780ba9d6303f40cc4eaf8a8a151c0134ead860a1a2a755c23505ea0a02754c30505812d8e283850b16c5) (ReplayFast.packedGroup 6 0xe7c36250d1837e06f4020809aa19f190430384b7219b1e2c3dc50cb8666045c1aa50c9885a10f40134f79802a3de2863c045013d41363d787c68f7741343dd50c584aa0b62861c25506ad43062338638a17f01d414f50bd9c96349415d8e568ebf1ab43af50bb876a1b3a85cc1010aad07e635486c4838b07140fc50b78d4e1b1285ac247068d42ce10b8402a16316d433086d2a15f10ac30350ad8f361552855c42b0aa942a608490a4a14f042c852c3450eb6428e3ee86bea143408c2f2509f820a0d1284ec69f06a9426e2ab9099868a1d6c3ce4fe589ba3f921b0c5490ba216ca11cc3610d7e08e43ee5097a052155a84ac6e50aad1a261808688a127011404d423b847608f435150918d4608f41d9508f81ca14ea270c4e10812188422d508da02e12aa61ec0c3019a30f2845c11f06ad422606b82c70135420e0f183a9032d3eb60708d5b83ba02ea6acc0e103be02ea44dcd5b090235621efc03d00ed0b2684181dd0446086c164889b0bde3e240ee8f170bde40641d183df076a07b41f280b105f60bc417b83b3036606341aa824104b6093c12e80271f5a42242f98694a1132eec8448bb2969319343248b48a1132d0435e87d30fba1ecc3b7860907da2c5a5a0c6430c8e18fc5a04fad8d6617f431a4eb58c92183c67dceb50d79226e0ee887d8b16088a164c1dd0436088c2c18f171f0640642c581dd21060e8c1ef821b0446077417f83e5059219b433386530d1e02ec02c805d0532090444d42c983ba0bfc1f286af1f063c5c164865b04ba0cac43e8355017606cc0b8867107663aac14c42c983ba0bfc1f28f1719f60b241d981b306aa095432f489b913a2294434889b0c823ada67dc1dd05fe0f943578f830cba3eb443e80bb09ea13bc3388cfb07663b4c755835502e20a6267dc1b3036a0d54269804b1f4121f602d805d00be02cc2c086790d3a18e2258c4b110ca10a443e44b18856109443642cd896212bc67d42c983ba197c16682c906aa05c414c805d1d5619c483a50878d0e421637187d887bf1a6c19783dea10707742c682229fb73f6c229508189ee1b3283fc4d708f63db422c46278ade105c366862708dd41f62b786329c430b8c710507b808e04c21efc1dd07ba0f7c83cc0ab044541de0e680ed030941d617b80baa0e7133c04d86570a7541c607d819ea0df1b643754f1980a63c62836c2bb054708ac1514f0d8096009a1efc3dd07be0bfc7864f2381b605ec03b4d3b8bfa1ad4351445189e2114269bcd3b0ade34da0a0c1c71e460502835c1e307520bdc1ee4edb87523b6a834d0230bc5419e1da82a1075941962c1858b0891418e16a906181ae026a82fc3290ed541761de83350759416e17883e6a0b31ecc304505782360d4a82ac25506a104d60788196825f04d400a812ea0a71c743d3505185ee0f92228c41308dd111e223801908a1413e06c809aa09b1d6c1a1504b8f66181a824c5430acd098e1318354a08f0e541ab4095812a41160c881c0a08710fc2b350418f0a1e9a81fc14b207b1adc2c0503b8d6e0dea81cc25d06ad40de35b814b06f540d62da85aca06708441fe50318f4e178a817c1910b5940b62f5902b8a7e1afa814c79b0fb61afa813c325080540963e986bea0471e9c3ca8556a04307dc2f5501f883e181a80ec5fb0bf2009a80dc5430b5540660c890178a9216b280ac6990b550c862e385f486270c4c19050138cde19b405d8201202314cc2fa500f8cde02ea806c6bf20173d741f64201841e080405d5009824e0d52803c2ff0cf1401635786d0a00709741a8500182f206f27ffc5d10da13ff611782ae9fef01fc03c8ff69ff70c6c1fd4ff99fde1c7a7fbc50909713fd618081ed07fd1b2636483ae9fe701ec03c8ff183e606b27f7c7d50d7d3fb62768feb8a6602ea7f4c4f50cf11c863c487209e6f1abc36a400780aa1dec79a8f0f1e6e001c1384fe781aa02ea68ec0cb017e032468e4fe5881211f47f1c4551edb3db40334fe183be038c7b94fdf835202121dbc763076d3f76017847708aa3f6e7b680649fb300e404c4fd785e61a447eac4ef0cf13f4e2e78fd18a9216aa7e7c1e101ee065a7e6c5a71d613f2e05680ab0cf53f2607d832f032d3f1e2b685aa9f8b1a8c11880270bf2099a7e1c5490b7a16aa39fc0f103b206cc0cb4089818a00d425a808881fb065c0cd80fd0b5508a615c82290e7d18b6313862d0d453f0630086a29daf0b5476b4fbf8d621b327dec417082a1a8a7c5c2d51f153eee33686cc9f730cb41a84fb78dd213643c04fb580b6079c05d4fb38be2088a7d8c6af0b8e1b427d7c1e902a13eb6179865506553e9e7d383e29f5702e429b4fa983d60f727d3c3e5066a0eca7d2c3c101753dd617881eb1ee93b1e0f58ec69f47101c229472983f6021c37b87289f43104422641f9805206940fc4f9789f23e5a1bac37506e21a8a763c2ff1d8d3d0e7a181fa9f2f1b2c7cb4f9f896a021a7cec3430ea61da41f54f9b89d614da7ccc02508951e3e3c0878e9f2f0bfc33e4f958226093c0134f8d9f1a0f723a0c74105453e4e11882669f231bb40334f8f87be0f743578f8d85fe1b327c5c4cf01353e2635786cc9f0f079c7c2c0ef02a11cfe16e873f05453e0e36582ff07c93e0601080f906a6099a7bfc6ed00c53dde205844c9ec7018c797c6e90e0e1ef2796cf25027d)) (q (ReplayFast.packedGroup 6 0x21763d8850b2242235423c86c10fb61eb43e9879508e611ec238805919a24444672911d18ce223c2c4885c911f11cc2858555111d4486239847b08f211c402c8ce5223f007c00986550ca6112a88ec1790aca169288ac6ad2229446e0be82228f073d54360449b8f06126a420c0b3003e2102886c40909353c6e0e68f1a9fbb1f4c3a98342990f0d6c7904bfb80b22fea435c2470c1d21766c081550bc9210632a84a4907b380466547b19b661ec405780a71fba054c11185910d52161c7f1883d221a210443c86c510ba1744434484182a620244358857015e029c111805f00ba016c02c8841192631fc6458c690c3e0d6c643886ea21b02bc05381530446006c009910d21fa44440aa911302620e6c88cc05f00b2332c23c8cd0a227017c02c9112907b02bc0538153044620fc41e910d21f9444e633847918bd3f8e1c887f49a6f003c0018fe2990f34dc643511180be016c02c8c7508f231c2886c05f00b6121423d8daf02b237f287ec05f00b2324c23c8c8a9fbb07e41d08fdca1e319544654fdd8f623f742c885950ff540c6433810b102d3f764018d810a0a19543fe4e038902055c6cb4d3980b6016469c4e0188f612047384deb8dd21dcc229438d8d560e343624db38d52434a6c0c8030a1620326bec4071fb9351e3dd86089a6f3e0c31d4841815e029c02c815303ee088c64847b18f62164469b88409a7334d469c8c5900b601646a0c15518d934e602d8d3500b2321269acd3902b2056c69a4d399a82055c6be4d378b0e15c469b86c518b60e7c69c815300be017400f80130892351c6c08dff1bf637d46ed911d0c3e219c4379105096136060a9805f00b6056488988089a8f017c02c8c8f19ee33a46708475101134e60588655014e1974195805d00b20e6c42c82989a6f02bc2b88153014e434c1114cf582ae366a420c587108131ae0ac8dea98b702cc0538c5a90831aa436285910f62016405980a71082217467a8c5b8a7a315632a853690bb0e7c0a9801b002631543fc885c98ab017c02d8db31b5a360423e880890bb055c0ac8d469083054c05780a7073e088a3fcc39b02611ec62ca87b08feb1aac36247b1902202bc05386a50b2a442c1cd90d304461fd43d888030ff207cc3f8858710812166009801d0cb2197413348418036004c09887f7105b2004412c19103791ec63fa87b122160e4435290d30736165402f805d00b2006c009883d104a07dc41688590b0e04c48868c551082042488d8c650d9618ea42cc05d00b6016400d801318d6055462b858702612096352910b21a61fd43d8839b0b2a017402c801b0026209442c885d0b0e04c4886911118ab017c02c801b002604c4886810918be187c6334859a2160e6c35290d3104a0e443fa883d0f62165402f805d00b2006c009863b0b0e04c4886810918ca315c365884180b6016400d8013026244340848c5506b6316a41ec84103ee20f23fac7b1015e165405386a52216434c11183910166017c02e805918fe324c6478c8b0c3e1fd442291150b2214f23fac6a50b2a442c05780a721a6088c3d880591922017c6458c9300ba31fc30f805b18d20e6c1ad8c870d9618ec2c3911a8f63442c35290d30736165402e80591a6e1fd440187f90f621fca3fad10b07361a9486985871a6e21643fa859110d64464413485980ba0164414888710b21ec62f487a70f621d4c3b7834307e2090418082989a6f1fd42ca86a521a61644404c86b0ff607dc42b47f580361654009910b0736161c09880af014e1a9486982230722016c69c911b0fea20240ac815b1a7a11f469b47f588e2006c00981310166029c02f805d00b640c429b90f11b0637f47008ddd1a9218840ab8e030fea1b2c6f8c35b1be143c600d80130262017c02d847d090635fc6a18df302ae43c426681c2a063017c02e90fd1bf6187c6ff4d3988e202cc053805b003e004c8829115089a14f4818911d02b2056c69c511d9bea120c6ff511b915a201c42e8833111607dc88cc1090bd20d1488bc3290f51445602f805d0cce18ea889cdab08fa36c2888c10918ad443e1e183fe9027204c878510d8ffe221c0fb8858a2171a943624de780be016c02c8d99199605646f3510980ba016c196837ca20f016c02c8d9b199a05646f450318ff62034401880520621ffa882c05f00ba43ee2fb8638a063435c81847c380ba016c1e4837680cb1bbc3bc847b08a6001403246d785be1f0a138c6d704e13e7e34e86a1047d3e4607d80f303793dee19a83ae834f03140e881a71f3e3dec87d45118a221e467c88790a20700e40698076a20308cc23750ff89ee11ba87ecdd908f6376a87dc0eb034e061287cc6b10d9d1d9e2a5841b0d4519960248565089d0c1e24f8fd2854b01fc11587c304e20a9439d83070ece1992805d00b0d8143de87986a2a1eb086429485f4a1e713d420d84a4931b08042fa4905920a263446f8109137d2636082810b12712416482898d020e295a878c7f10ffe042c3f94813a1e2204c0848818a1e3041c0828828a1df412c3e950ed8cce43ae35686cca1d31504873c6b70d454396214855921c71e743ad8346a1c3052c35b859321b90e1e1c38ef6a1bf1ac41e486d0a1bb15242d584510b01436e213864d0c0d436632490d90f4a182277ccef9068d43663ab8346a0eb077483a50d78c964356214904aa1a7) (ReplayFast.packedGroup 6 0xcc70a834f10b1217602f8e34900f126c02f8e35093611dc23e880702f23592403c50d093611dc23d847d18ae0754271885d1d2e1f9c02f805d009e38ec4558e610d2218dc4038e9a90bb126c23b847b08fa02cc053847110ba14f474b485d8b1a160c407885d0ffd317e675813e98af016c6d44c3988f611dc24d8c38910711f423d84770a1a138c24d84710166029c02f805d00b6013c71a8d651d2e36a471d81790a6e14e40ea85f31bf205643f388ab0d26398224dc4710166029c00f801318be126c224856518ae11ec23e88831add315e02c8471003e004c22485650166029c8898c631107419429b449b9106359c2868c5f08e2126c23e870b1add126e02c84ad09c601740278c6318ae12fc63084090936319a6b3cc5f00b211ec23c8c6698bf017c02c8cf91106359c6b58c5e910711c44414d6980be016c34e86970b0133e6238870a8937187c24d87c099d71c442dcc7a30b71338635088ad8d361602372c6e50aa922ae06482df0f023c64374800100c5229e1728f388e1702cc05384cb0e15223e0e9800a900f1884403470ba23e14e236ec0130cae413a31dc70b0689143636e88ab08e2017c02c801f0026143431d85ed19d633e423a888f19c518ee455850d0c76229c23888ad08e601644418ce4915b18ec28680591156229c67b488983223dea43dc4b110f6109c44448a788e2016423c847519c2220e2b28c168c7718ec286805900be1b7467585c7114d18ee286805900be1b742de8cea8a1b1b74455863b0a1a160c23b84830902107c02f88830bda3a82441c05f00b6006c0098dc31d3a36ac0bc85ef026204b46fd834f0342031c0ac81c7115a3862286c6dd115618ec02f8d690bda220c0bc850d1cee11f4740450d80be11ec28648838dba18ec4558d690bda11c402f801f0026220c4478e011ce5220e45586dd0c7635a42f685ef1b4e220c2c180c708e2017c02d801b002604c4096834f0342305c6d2847b1b4637dc7094da5818e016c6d28e151bef071c4564da788e2017c00f8013111e37cc23d8df49ad311c400f80131ad2369c23d888f1d2a17cc6fb4da780be007c009888f1d2135a6441805f00b6006c00980c71ad23a4473c8dad0aca05e40e38131025a0d3c0d088ad1c3535a6238847d0b063a6460bc01f0026221a456cf4304dd220e238801f0026220c447c565110f113432c84489107017c02d888708f63a446d185ef1105221e4438e951b4a17bc0ac8df4910f17b42f98da702b237da36ec8ab0c761ec445886dd111e22b432386bb0fa61e5460b847b08ee35a48788589110d35a6458864708e244748944c178c761b7444788ad0f6222c432388ab08e201646b49120910f1574443488f8dba18ec4558c170f6222c423880591ad2223c890cce508e6316c67b4d7199a211d46644d69916211c402c911d111e334260bc47100be007c009847b182e38d42b29121089921766b486c08dbb1b74455805f10ba35c42428c171c6935c642e86dd08e2017c74984812255217631d87b11162017c02c888f19d91b76455885d0f6211c402f8059223a1b7242ec7b1115611c488e885c97f71d4c1a248ab80be01644558c5f17f6359c6b5c4851ad535a63e987950ab92fee455863b17f531962a0856697f7017c6b48d6b0bda1ec4458888f8c8e193444748ab88e22fec23d847d1ade35c42f68c5a911f22b489088aa8c7701642ef84ff111e1ec48978c630c76016402e8c5718ca017c62f8471003e004c2c4857118ce11d430f8c5d089a4414896463b88e202cc0538537095a01642d290430a82159c25f8c6100b2017462b805f18be319c31d861f226738dc463512f8bbe223c27f847100be01648978c5b19d144be27f888f225e11c43d88059223a316c67b913188ea3382897c88f00b233442388059111e13fc02e8ca3003e004c23a861f199215942269121225b41a444551278d7e203a71bc6470c9a22d2019c179015e029c02e8df51c6e446c10e83f90372397c1f481a1006634a260bcc1708e21ec488e912d08ee44a260bc471090611f4898488f982e223c27f8471224e44bc24191318f62017c88e8c5b1d1d44be238912d80be44ae62d8e9ea24f13fc238847708fa449c894cc5b1d2d449e60b888f08e21ec488e4c1789fe11c460b847d18b635ba31dc40909ba186c24d845a8c6f18ec34b8636982f017c60b511b815e029c88d50f188e21ec402f90f09bcb365c0ac8de4a1e316942b28e359c6a3a1e24184771cf538d6738847d1ce9370e73b8bff88ee39ca447c4ff08e2217423e8e8108e2316a42ec05f18b639da27fc05f00b2217427f86dd999614362428e7a89ff223c240885d09fe1414286850b08e21ec402f805b17fe054c89386dd223a368c441c1591be51b7605780a700be017402d801f0026087411181b307ea220c878844b1b4638d474386dd1b85220e32c86531105449e5ff888f090a217402f805b224e055c6d7512790ba223c242912580be35aa891d0ef0d812ffe447885d0a1a2ffc891848500be016c6d78d6b02fa00ac0748f631bf9448e240848510ba141423887b100be203c3fe86c10fa61ecc30391231009410e2a09042a2473a4c21f85a4a2431acc8824bff911e1204242885d0f6205e440786c10fa61e54080805f0aba1ffc2b28e9282830d6c1738140911f017c42e805917fd))) (q (q (ReplayFast.packedGroup 6 0x68e004815303450296063870b1e26029474c450180160024060817d02a6068c23d847d1bfd068e07481a2899b1eb42f5426f85be09ae0668f18827b0fc42f587ad0ed903060048101018234e402c800b08e2016c09e8c6d08f6201c67a413d80b20304004815708e2040469c88070279030602c826f018204f688c8ccc8183002c02c8cf904de35c2008c03100f203a40e3808701821be437a8f2500221e04135813c85cb3cb437c426f801611c405980a700be11ec23e826f017e031c71a8e811a4a37b426685f30a6d09be004802b00c6002c23e847b08e202cc053805f0dd21dc471a8e8104de17cc29b84ad097e39fc26e910c84df33e4004805b0dd21c1c005847b1bd2366c0e380e9027d02960ea813e8017017c052800b1c6a029402f800b08e239ec242870b1ced002e2388009014a002c403817d05ca017c02e826f02ae03a43f3850107ea446c2f78599090a38f47318e9d1e6207543e7459982ae017c02e804f1c7e3a7c7328ea105be032c79881d51f6d1406137805f00ba140471f8e9f1cca3a2c16f80cb111d140602f805d090a38f47318e8905be0324447426f80be016c13743b7860a0fc2172c3f908e2017c40382e506171fe424084831d3d0b9605880a7003e004c88f832b0cba196c225400b80160b1e02f8c2284df36ac2428dae83f703a42f0400b83f60a8c052848500160024063802b0a0209ba151c5df061509be02f805b1b5d07ee0fd80a50012016c02f8dab01d2056c0d1c0c700563d8a005c1fb014a00240ad80c7014e017c02e805b002606840d481a3076e38f46d58d2d1b8e071c04b82b700161cd41638e191c9a09bc11382e50e81002e00d805b00be36ac02e8e3d1cc61664798800b0dd23a2439e9083054639321dbc0090342029424281a900be0edc69745e19e5e3cc21dbc0a700260eda2ccc05f00360b7c17382e51cb6420c7224501838e166227fc1a320ed0a960e380c70b3107ee0fd81c700b6017c0e58dad014a00242f6805b00be056c063802b08e202cc0538537095a36bc2418da300c613343758d070dee021a0fdc47118b60294004815b018e00ac0fd8f7f0e5507ee2ef80a50012056c06381fb00be00240528143035211c43858d27090634ba0a1c4710db9029602f8059001211c402d8ccb18e203a40a18c8b02aa071c09f8f250e56029427f8ce90a02030415245018bbe016402f805b18e2071c0aa81fb03520a9227fc5df00b2017c02d8c71038e03a40aa813f1e4a1cac0538013019e07ec0d081a918960ede04c865d012d029602c805f00b631c40048ccb0286322c0e380e902aa04fc792872b08e2316c67480cf061607ec0d081a9014a312a185c5e109fd0296067805900be016c63881c701d2055409f870f0ea21c3402e8ca9014e013c0098097056e0edc65b830b058e142c2808cbf0fda0b7c05243b780b2017c02d8c71038e03a40aa813f0e123cf402e8ca905ca0a8a185c0a70026025c15b805d00be016465482c7197e0b7c066830a810f06a4043422b80fa08ac36c41a78062021e06080868287017c02c805b18e203a40d3911b07d2016402f805b18e20fd466b81d300ba32a41fc8cbf05be0d6c0a183b70e1d069e2f984710b06305c2864035806e069a019c1a90e510026238803518b600ca003c61f05be0334003845b0012003c36b449b98ca1692019c49b0066143602f80590696143466e434b98ae300201ac0330936017c02c80350696337464585f30a1b33a423f8cec869701641a58c890be6315c672434b80b211d41a585f319250d2e23a847300b233da01ac0330936017c02c80351ae2332a01ac6ef0066126c286805f00b20d2c66e8ced00be0164238847f19d200d4152c6dd189500d602c805f08fe33a40e58471018200d4058805f00b200743e586930cae1a344208cbf055e33bc67382df196e139c30e82a48f9702cc05880a700be0164027801d0a7212b432e84c1055e339c65b84df05ca1f2c15d82bd197e0a3464d434b8b060d2a36ec0b3014e133c36e85388697126c01980590696317423a8c2086971bbc24d850d0b6a006c009817902620d3c1a5861f073635a430c91330fdf017c02e83f38d6618e21a5c49b00660164672817900661434377801b002604c41a5812d0b6a07b42fa84e3039602c405780a7003a3184293865d099e13043f782af037e3f0c0cf83ad0b7230f41f9832a987b07b402c804f10ba1c1461e80c11889217616f885c8b73138c0e585df0b71318623880b3014e14e4329887a98af11e4898487b88e221ea600cc01187311cc6724c2180660164601485d85ca32ca396c05b00b231bc23a8c748ddf00cc24d805f00ba01646548ca708ea32c22ccc1591e86018a019c599090600cc39686ef22491cb624d885c8ddf16640178483090200cc286847100be016c00d801302f236bc74f81d518b6201c2ef8dfd018e056403186ef0e5a07ec0d08583025922ae2c086af1021201e2f98c5a8b3300cc24d805f0b321fe674784851d250b261fa82c88b3311c462d805f093600cc7388d5f02f2016c6d1801b002617cc6f98159100e220c40785990ff1220e327864d101a194c4024807893600cc02f8e92806730e423e84770936315c23b849b006617cc4038159184100ce403888308fa11ec23b849b08e2016c42e8d65006605646d4403398b6) (ReplayFast.packedGroup 6 0x22bc385c5090bc51bd645186f50ced1c1e0c888528df301ec03c807d1146214c0c88c1b059e301a37acff70d1322bc2e088d2835b20dc0d686890e0e214a344c677103a218437a88af1fee1c847f941ad906e1a0433b807f00f21be445785091fee1e343c587250e921f340d6885311a60f0c34486d30da21a6c3568ecf075a06d425f8c0c8e0f406445141ad8e0e06b2384c69b07591a261e186d307fe198434441ad80f601e403e881d11a6214c41181ad07863fd4161470780f601e440e88d310a606b41e181ed06360ffa37cc8370deb19dc2c1888d0dea162c43946f580fe01e4283842509721e1c3cb855d0212163c40546ef8ace04041a446e58c861af236ec2110be91b5e0c881a88cef19dc32c88808cef22e433b88230cba220233bc07d00f2091c162874506520d0a33ac33506f119161cf910a8bc30f2487c45b98d5e1b3a2ccc69f0c7115fe34590850d81143606482708a031a841be44ff865e0eba266c0d9013912fe27a82f90cf109c669b8270890f13e40f586cb0bb9116e2e89016869719243218ad685cb19243218bd28597258449a842b127d0a8e32586450c9e2f5a137c47b061509ae35b857f06f907f631e864b0c922d2a0fdcb4316822cf20e3c0d31fb106a62a185ac834f079409a41a38d4610440a1c5ff004d050611a8ed881d30f8c7df83dc818303dc7a240a58d6618ca044c22d050100de33a80b90ced004620384d701121be479a8452801718fc8914009816602c432a8678800f001c0058009006e0042043c05b1b0500de23e847708e2016c3858da880230024003800b08e21c2c396400980b6001c02c8009222231ca004c00700b6002c23d8c18800f002c01b847708f611f40088e9708e2201c0038009006e055c3f3800b08fa11dc00880e9020211c405980a700ba021c29e8c650b4a1ec46fc8e3b03aa138c06381fb1e32398417486911d35021e004803702ae002c23e84770056004407484710bda02946fc403780220024005847100b200dc0aa8087028213f42f980c082830044286413f836a0262060c14108ea322201bc011001600dc043c47100b2316c1a54037800e00dc2c6880e806f001c008800901d2002c01b847309ae177c02c88010b7a338c0ea8c5e806f001c44186c10fb21dfc24380070b061ffc21287fd085219644024011806e11c4060800b001202cc053805d00b204fc04381570282305c2c38011028631fc647861f118e38dc21f85830a6d050e238805d00b2201c656861f118e193c88f88c48023055c2388c1701d2016430d870b0022323c67884dd0812160c02e8059195a446c1fa845b19b21de40e9835b0fc1050602c8cf7100e324a043c0870b0e021c09f8037083e001c3ff858d100615543ca87a70bd5021e003841f101e050404387fe8283001c09f80370b06200c89384cd0fb504fe09f800902aa001c0a091270fb61eb42ef84710b4a157c01b805f00b6178c2da88aa828311c42c38c16827f00240aa8007100616340048155000e200c003800902aa203c2c187ff018b107c043c6e50d7d00de005805908f611e4601403180b22ff2008c0b3003e131425240078016002406081a3000e0044018847900ba0164658858f0016002406081a3000e0044018847909ae05f40a980e9009e165487e81c7019e0a8c09f87ed11623c940a08f190e560b7c0fe80338dc21b02018ccf902fa054c074805d00b233c46568c8f09ba10240e3813f0e221df422d861f19ed00460038471003e004c00885890891004623880070022068c060817d02a600240748059095a131c01b8031191e071c0434031801200c40d180c102fa054c06290fd038e0a8c01940378346002c02c8c4f08f2314a008c4bf0b31001e0d180c102fa054c00480e9001611c405980a700b2178436b80070a02071c0088537095a130c01b8c49010f06a417281a6806f11c405980a70a6e130c25681c701d2016401b84750dba1bdc0438c528023054c0be86ef0a0203a42ef85ed0b36050c203803718c2071c02c84ad0986004405084e300663142008c05d00b2013c1358ca100223112135c1c701d2017402c80cd006631041378c508287071c02e8059194e32f467182df019a138c78c40078016068c36b86ef0bc203040be8153001203a402e8059009e001c13584dd0286329c6448cbd19aa0b7c0e380cd190d050e02c8475192611d402c8cc508ea03a402e8059059632941708142859703340e380e900b2013c16f8f2106b6336a135c0590de9001e00581a30dae1bbc2f080c102fa054c00480e900ba0164027801d000e32346558cdf1982071c2038037019a1b7438d86f70db208ac1138cb9193a09ac76d84ff18f109ae15b82cb1fbe31320a1c1c704d5001e00580c103461b5c2f0800908e2050c62d86ef02fa054c02c85ed0b36001c0e381d51921001e20484dd0162016400e8007095a1974157870708ea324c02e80591962102426e8059009e004461e85b918a11c1e02e8059009e329c64480111891001e02e805918c2329c6448cbd000e3392137c1d504dd1bbe0a186ee8deb337c23a8cf28ddf01e402c8c4908ea314a36ec709027d1b5e0d1850c8bc3068c286869308e202cc053858f0a79140602c8c8908ea324a0d1c0c102fa002c238847708fa14040d1870b1bf1166605980a7003e004c29b859b0891)) (q (ReplayFast.packedGroup 6 0x16022adc3290caa156c2538bb911b62eda2adc6550652194c2ad84a9081a10642b38101143232945d34c1783e61792194c55b0b060ca238fd09f11f50ca62ad85430b5a060c36b84990652195471e86570ca62a1c4f785430e3d0d261a487ec8653156c2a185ad032619541948e3f150e150c2d681931c7e1b5c4f785430b5a064c71f81830ca6195c2a184990e3f2de425dca3117be020c123871f0202159c20f84ba8e3f0d240d743298ab6150c2d681830dae0ca45428a4b132229c43298a77150e43b453e8cc500161f4c20f8c728653156c36b8655182e194c32b85430b5a060c60d8bdd16ee27b45908bcd145e091c74e83290e3d306e8768f4b183627844c18e3513cd306e87685430b5a060c7ae81010e22159c27a841f0da6306c6604f4b977e288471a8bc4982f156c3298bf70a8616b436b89ef179e2c8c0c18c17020a25c42ce8f4a9ebb1a243f681af15e6020c5024cc199822c4a7a5cb2317ee2f7c4f78b530c9a1b043e9871d0fda04142c489709e8719fc34a4a17848e285a79cc6b51e6317fc3514f2f8082035c04b4f2d83ee3c4a792c14107593b461d98ed1075d32961238ca49e4314142f14f198c9a3ada455c1f311553c4e7aa86be9df30cd4874432986521ebc1a38e950c193b9e34481ae9db301242254ea182020d1271fc3c31c7d3a760418ff09d371acc3514e9984fa37da74ac41f0202159a749c5431d23012c02385669d1f0cd435586a28ab719542ad4d6ba15a1ee22adcd6b0ab6129c3578fba968316545a04e79885610a4594478194ee29c45288a7d0f022932738c1090aad396e21485549c9b07b48064e458856412a67cc27d19f135ae2ad8bb8997f0084157490f820e243a2adc6570ca619542ad8cbf21da38f45088a5b17122e4471a8b98997f156c5cd4c018a5a1a522adc6550ca6195c24c8c0121da38f433b8d6b0ab627844dc89ed197e279a2add0a716ee2f742ad8a2e9ad735ac4c84677835a1c1c27a86769c7f195442086570da61c2427a866f00fe02ea71ec6a50fc2236c36684a521e610642d683a70d4538ee1e18708980340644f786550ca6195c6004e3783260f5c2d686990da138d61238f4a9c370c941fd4df7866a371e35a837c99e317dc35a8cf08b5316a43514dc3848e36be7ee86be9b530c9c05d4c4f811a06fc62781c09b4b05046d24da78a4e17d238bc79d0e2e058a6d2c3890ce9368e1938f6e9ae31a943664d6f848e1eec30644bb89764334306455b8856020c2ad4d6b94a227dc53b8a7d0856020c25d87870f5e181c31f8641150a359e2c88a4c8087010c04f4d5f848e0d0a2adc10b09761e1c3cb855a98032a1c0858bdf16f210ac60090b5146134de19a83bd075d33e635a867499eb040484b4cf38d3216b2678c27d0c7133be20d860099d7408c2f54ce78aa206542d647818a0a1e02671c42b0f9d337e34d8ece99ab13a42524cc58c7e1af2600cc010eb133060058b18997f10ac0054cbd87a61ac43684cb9866a34ea65bc41309e21292384c7090da132c635786a2995707cc0f78950994b3be435f470f804e04ac387481d903a269264ec1f311c5326e324864b16a132461c48376991b142c2f54c87800e21e263cc00710ed215e003885698e71c742b38c7182021fb2637c0b702a1318e0118c61803204c2292c5250175317e0f683ec98bb152c0134c5b86020fc262bcf610d7d314613e8636989f081c0984c4b87a6312a626c4fd0d09312e35886d49893156c61ec79b0f71308632786ba983b0dec0f080f70331306e1da887190e21afa60cc0e30a79305e7fc87ec8eab1d541a24c0d876a40323f3c3c30fcd301e3b384aa98031e6c2ad4bd7a1c6155a5a5c6a70c652d264f5810b172d2d0e085810911d12d0620c80230d5216043b3833502a12cf6013833d123f153435148db8d4a3eea469c10b139923362a6814d207922c6085810911b522be1a2905f07e122ae1f88f5d0d79223e814855c911b02d411148838bd614fe29f86c090e72fd42858b5290e33d747784853800e209a41bc4291d69208e3e986ba903b07c448f481783e2248a1a4cee70691202e17c8694900f119c31b4803800e205a3fec00710e11fe600388668fdb07cc0d542f583e617ac82981aa846b08d417a82b48fcf1b4c36886ad097d123624686368fc31a9436847cf82161f2e84c855c8f8318f46a3451181961442313c5750c4d1eae12d8f948f1703bc7c04065819601923c0c427219d1dfe065907e84df13f4137422b80aa08aa3b8c47d18ad1d260e881868e8f036483947418c7e2d2239ec2f11f59015e02b87c08e5b07ac7c1472b872640e2394c0d91f151c9619783ac870f046c1c3472183ca3f32377c07f0dde026a388c4a7094a150c387c40d0acd1c1e25384a5004a106481782b28df30a4c34a46ef802e006415780b9094919de36686d30d320ea42d645e78c4209c2162c1910b5d06b60c885ad0d420eca03fc0ab015a0abc01284a480f306b441b867700fe01e403e88cd0bce194c45c8247058a1d143a383290f1612ec451841f085622342a186ee8deb13e417c80ba8d133b9c1a245e7919a195c41141ad906e06b437a87890f561e3439285b511461c3c40e86890f5616d433b84ad00f601e428485e703da1be43838c0721a2036460e470f8cee01ec03c81af02160414446880b0b36) (ReplayFast.packedGroup 6 0x227e1e18c6e848701a40c8824308b62fda0d1c1a30b5d1b661f28eea8b3f152435b8b32884313cc252424380d2064422d806903223f7c32c88571736425c85181010eb6414c0e080450b3d01a65338069176d043613b863882070e3c77e40698cb24094814847114322d6c44f88a3214a428c35f8109020604343ad87d312920d0c3ca82410486155420f842100ea186436c85f70ca61bac5d78bb500d2190c601459f8b3e0d0a841c5f70c3141fe2da86d0a0e71ad4860506583ee0fc23ccc6af18111e2621285050aaa12dc3c48798a0bb16d46045025a04a2eda829c1bd0382035404d504d802e009422450258cb240a481290418f2a41042aa504b807e0a62820cb5b084a2cc281cc5d1203100ce1828032a053215c5bf4fdf8d3e17ec7684fdd826238ea7ecc05900ba0a727dfc0070ff538fe7b583ac9683007411f82ab0175215e71f8857065e049c30b835490af38fc42b85430dae06442d884f316813ede81585e29f3b13cc27a8d709c7f38fc197812704ba0d5271fcf9d1c7e215e42b8a669f5b18e4319827b0cf53e7642b85410ace049c5434f7f80b2017c05380b31efd3e2e23086369f070ff414683fe9eff14ec24b4e3b9e320ebc0ee81bc96932a0c3278a4c90af3e0c71d8445087210cc5a485410d5e2ccc7bf86af0ca602cc42b83c31f1616e27cacf6b075d3e2e05891050cf13e0e1f48e3b088a10cc21f8b490b1215043578b331efe029c0579093044615940e14f818a8232c27bfcf6b004e3dee0c68ed09ed70cec19e80269c772d2471f85410ace04042c38f6a98df0ebc34d8e3a96e32dc42538c6f0b01337e66f8c089edf0f0c1fe4f6ba14a2eda7aec50b1d593c660de81c101aa088a773c3b50da13a5618283ea9cab097c30c4e3f8ba21b5a71dc3c31dd60ec46d2c2f90d9d35f620e8026998b0cd41e986b11e4a0e02618c33518960f4c3588c0f875a3b843514c0987861b425a4cbb90a861b5c0c885b109e62d042c38567020242945fb4b41887e10342524b33867617ec3514a2d8a12141459948cb8a1214145a74817a082178a3c3c20d07fd1dae35a827d0bee18d22adc0b503d63baa25dc2870c6d0b0e3a2876b07d60fc41da81ed075a070c1508081058512e61de905d0d6e36921a4c33507a60eba17ac33507a60eb20d1c1a30652126417a841f081a1e1c2ad87e7102e196425284b9119602e405684e909ea0cac6b884bb130626e41a489a88977429c25d8b209453042c1a248cb96921f2a40bc41f170a1f3c4eb47b5860a142c3cbc64f0afd1e1e17a840d0cb2406425442f583460ca424c82f50ab61f9c3cb8659196e12e43da8787214e12ec40b8b208977042c65b84bb145e205e3f08d7107ae13d45a084a48f0f1f9c3cb8659093212e43da898313520c1440b878713d9205e4dc8509196e15fc84b864f0c863d6408489af13ce01d435685f70c7218cc24b8619050a13d4847853b1ca239547278cbb017a138c6be47b5945a2d244f58b75163e020c0f9878d8d1206c225ccb9714222d5c4e18af9097207cc1828f6b0f191e5e3f38b85179628844eb8b0b02160c1432c9097179a1e1e3f08d71076a43cc7ce859f848218622adc2f503460ca424c8bcf0cb22e6c2ad8bf48973142404184b88ab728c44f78b790216142404184b90f0e1e5c2ab44bb83e610d618288ae883304bc10f8c1285eb0ca417a84190cb219da20cc7e71742196425380b9015a13a41958bb514322c045ad8349860a142461842f5a0322ee20d1c3290832150c36b85ad030612ec3f38c0f05ea167c20f855b0346205c5ee8bf3145e2c841a4810512de16745a88c9b0a1621ac8268eac83470ca42ad85430dae16b42cf840d083e1f9c0c18ce70932232c0d18f5d020a38fc35d87d30f661e1430387b516cd068e20f8441086a1ff471a80270676068c5148b13140a2bbc1238f18945322ac1828a25001628a20d1c6ad0345232e206841f0a862f6c51688cb048e002c5f386ad198a1104749804516ea020c6044cc5804e0cec0d1455b8a861b5c2d6859f083e260c4f589e10ab627b440bc4c51c75167e3f381830ace04046628ca50692167c34487ed102e06aa1a4cbdd145e2c841238348998b260c4f589e11352091c18290d913da33143f042f58652106425d8c0f0a86339c17a843f081a11142528233067617ec65842f586521f9c36b85430b5a060c2b381010cb238ec74a8ca517e62c845bb850905e93a5665289ec9c771a943f08d71074e43da607c7e70a862f2c5108c0f1c762efc123855b1d2a4362607c6d713ae28845e58ee7087e10e45b090c70a6a2cdc0418507181d3b9e36b89d70a8616b40c18567020219645b080831dcd12ee25d88738b0e2fda25dc32908321b5c2a185ad030612644398ca51ede2de425d89ee9edf10d471a8f6397be28c47a5c2471d6d38fe71a86490b3a257a71ec59d12d921ce19484190dae38f45e78e3f0872431c29a8b79146227bc4398083181d38fe20c8543194938f62a1843f194938ee5e58a21179a2efc58587e1048e0c14662c3b51f39106620c8587176d10661948419198938d671a86490c9e2cfa71acbdb0c9a2d3a3f3c7e71c753316660841f176a28642ad8ba69983150465244198cb212a420c840d194b159c639c1012149156e1238eb48653156c1948a668ab7195c2ad4c1b82a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f363e685d711422e82582c6b30d46050e2fe814291431b5c2e888a09517052c74c410d8bfe0432450c54303221aac35b88a094d706441d7494d885e159a2ebc5d716821f342a0894d177128761c48e1a8baf175c35b87cd0a821aac0c88c31177122860c88b052031175e2eb87cd114229ac2a08ca5083e2d2a450c7cd0bae228450e8a6b8dae064481c8b04943b417c4fa45d782e6175c5a08bb6929b0f0c3578c0f0b71175e76e81730bae150435b894d0d5525ce1e986b10ce9175e2eb8edd02e6162471d894d83222eda2ebc8a114d63b7462781730202047409283a30a82175c0c88a1d114a2eec12386af1f8a25322ebc3af0d560ed43578b250bae25ca535c173151640e45354b058ba640024a6c1b30322373458281f7129922863e6812706aa3b4c0c88c4f1772228486c4c31998a15042b98c30a1b3096c12790cf1d5e159c3578410a19f093c12d8026a19b1ad413e85fd08c218e2860ced303660d4a3e6c4b717722d043e650ab84822daa3e6c4b70f9a2ee284ac3e521230bfc17d86368f9b3b7425b81911da62e6c8488a310f9a370c543509183220ebc76e84b72002077467a81bc9dbb12dc0b98bf6968306441d98ed31da205040c883b3047a00941d783c1203215242e785b116823b742525079873a409a081c6b702053dee2a58d3a8f9b0e1476544b780d212dc81c87cd143135be81c8a668f9b1f346b78f7b2072417a832c69f0149417e6e18a669ef735bc81c8f7b1fdf2ed435f86550fa62d6c3ca90aa9ef7192475b8f2584820cbc1aa81011dbf42543604e8f8bb21b326b7c17318c340e45db47cda0722dfa3e0c5b50cc21b52341c0d10d060b8c7814553864e14c434a45258f0e02ea0b9c17300d22efc0b985530a4a1f045d08191113e1aa480c85490b2a173c2e98f090d560cf43e647c18a4a05cc2a98a71144219545e582470f821e045e2452582e614945d0455382e6154c5d04675866a3c9433a4c4f80423dea36cc0930385149680c854903221aa4355833d066a0cbc81c85d30db202ac2ca85870446167a0b9c1730a4a2ee240bc1090689149629287c50b2a1aa40c890190a9216d42e785d30b621aac3d8833d0f9a3b7405d83bf07621ddc1cf83fa8f9b129400c85870f991f1635483970d891e061cf90b68a4b05cc2928bb88ab70c1483245258322149435490190a92173c2d886ab094a0cbc19e801920a6161c2ad4525832205cc35490190a92174c2da85b10f62128435583351ed6024c36c852520f206fa355d0911da1149608c809303810e9626481be82e701a40b98655074a227c1e181911dda19842c88587176a2e9c598850b0c96149434243a58b2205cc32a80690d5631841d28bb5174e28641238b310a16192c75690590f8914963e290d716fd0e961a086a50322149435083a50b620ec426483b5037e07040f681010ea91aae81c8fdf14cd0e9619d83a51dbd175e3f2905f0689154e19781911d1d149628b8ed107660ebc00b801d00420bdc11d83d70176150c62745178baa127c2d742438a2e14920b9c6a50b2205cc44f8c09032216d42ca85530b0e299c1218b5a8aa70f0c19783970e4a3fbc117835082e701a40b984b7a0722e9a0b9c5531fbe1644355878121b214142138b4b032243042da81730a8616c424c8817096d05ce0c881730bad2d2e6b78a188f0301a45338a5b0322150c36b85b10baa197c24c8cb7094a1e0420d86671695318681c8b009867162448446aba0722cc22a9cfdf0b2201a46308553219a2e9a2a9c553088e433c8668e790d5630ca86cd03916b5433e58090cd832205ca630c55300d2175c5d38a671662252450c8109048e4392601c1911c75175e0c88c0310ae40bc2d88ed10baa175c19e84a518c23c627efc39b22153b7e76f8eec9d1f3b4c1cd8eca90af005c01087cc8b3f06f40df8041026105ce451910a80ff04243e540698cb201a432c807e80d301a40b9455b8b2a04c2034c857203201a40c88fdf0d5216542a485cf0d4616c419e8e8e80ff05cc0c8845b065e064476984ff07660bdc7658ed100fe40642cf855b07c943060c886770b5d4146284902080ff06441e083f521a202b403f8f09058905ce32c865302e53fbe1e1872520a20aba0b9c1731fde299a83ec5f720f93fbe7f78ba0a16b152c75d4fef865e0f847f7505185f216e27f7d051176a2d6c58085091fde1ea412e85eb1d9607dc1cc8948a0a30cbc8288bb6a15b038c11180b70a7542662a58cb0a0af0e6482b5085872a415a834c4f3094d41461cd9002a083097430c4fdd8a961a8a747c4a500321f36098905284872cc45bf89490a0a042483441738682090c6d9817283471eb43e6417382e640e40d14c038322300a5d7d0530ddf01140e041a380d205cc42b81a30cb2442c5bf8b010b221aae5ad904116621e9c28285eb03ee0e844a4417380d2215c5dc819120323f7c2ad865902e64004350869b067a16c427984a50dde006420686c502fa2ebc8294173832201a442b90190cb23f7c19a86ab1d1e3b442a880170dde3f7482981730d8940a61d086c4a04b400405481dd21a140061d99051075d3e9e182868698df10f430c41a3979e2e840c885d10345300e35085511da2005c7ee4bafa0f61862451c17d200101a6034819108b6090c54346ef8ab606fc86880ab015a3bac7d386ef1e11) (ReplayFast.packedGroup 6 0x106c21047178e2e15728b7c203078e10028b6c3831ded45ae1c18fb8a2d3034426c8f049fa3012c8954ea58ba23f4226fc4df09b2139c752461d8c42187473d450d85be1432153c2a700d13dce0ec819689bb037c02c81eb1ee5102626e840908a545368a68daea2cf0ed483f51658192019a8b1c6591efd45862da85e4a2a7017c02e86368d931a6c34c81910d9240ba451c19111454536120829898d736746358ccea21302cc05886570cf13d5632b80689d2f11dc74b48b391661abc2c28c869df73d5477d48b38d5e1aa446b86af10761abc44a86af0d7e1f4c3a98007068a0424408859310f12266459889920fb1abc02f805b20df15248374fdb8d6e3f6a837c5d10b013f6e1c291089e67055c0aa8c929e37017402d869f0d2e0df23ded06f00cd1c3635a910889c3107c27e849680cb1a9c83e400d8c421384799827280030564032847b0e1a1ef400680011fb5308603d8f1a86230c7c18880ba8f8f45343e3914915312a460248ed502591f1e27e858b1522458454f91531e2a198432786850f8e1f5461051619e2a3ec44238533201e0f5c546515f807601da8aec6ad0ce61b3a7ebcfd70da5456e0248448a2b30ccc1a9515781c63d1a8a6d1530d5e171c368914d151e0ed4726514d8d5e171c8a686d0a2ab1b3c17c84b7076203ec0cc51538b1a2a828a8c2192295453e08290a4a01f19b4807514d87862a326acc2f31ab1452e1e683cb017545262e085f49cab0ce419b86b5220a17dc86690c91caa15e28a3c0b5016e19ea1bdc37b050a0e020a2c14506f94516350903aa2870c5c3358694a1cb15e487240d381a6026a13ac5fb04a209d419b823ea28318bc351513f8422070a89ec5ab0b623f4c0f280baa2771ad431c4fc5888a3f12446c0ab111944e60ec819ea26f01240985135a23a009a0ddc1dd037544362a5841c9fbb1adc7ee4d4184ca443269ac5bd202d321669a8c851a823162899c4330a8a159a48fc6b3123d44c60cf81be9c7707ac1d7418f831e38ea873c54921cd44be197835281ef078407b8150a25b078c0cf512b881a009a894c2f7056942d689090e521692106350869f1081449e17f867ea24b067c0de437f865a0dfa890c32d21cd44762a8818f223a447e21085b0a23b16ac2d684a5031e08ca88dc18b0b59446634d91051ed5444e28284bca21b3aec86c910ca2231ad42bc86a2a21b044c1a950fd8816436287bc0ab01520f8a878c479090a332a872c6b7123d438e0898026a1b30cc419980269f8b10cc7e24579866e43622b6c5790ada1a8a86cc339004d42e627685369f8b049c85c4f199f8a3c62860c5050bd542e686583550662009a855c12706ad1f7e35b854d06721a8a0f4c4870bba07a43ef4efd8d6e3bf2844c14b06ed417e08d8356a07f40fc2d25053829e40f2812c0f301ea1a8a7f7c0ad016e088a7f5c1dd07c53e960e08fa520f53f160ef81bc9f4b06fc0ba81c09d6b022c0df4e3b8aa216b2593c50b145a2c9a1dfc3bf1f4935be8608350998b40bc1628c298a9e12925f6cca517712eee359863494ff18fc3248a7e90af09d47cf4821800e2082420c41d1ed51c1e2908fea8cef0a741ef8296858719045f6411d823a160c034411d823a0b0c33b87071f8a35ba383c0690e0e1a8419e88408cef04741618069074b084426342c380d204741088d6f0586215c33b86a10cbe0e947e246778e0e2ee2161c069023a35bc197865f0cee0b0c5cd8bb50b162cc421490ab1d69215e0348cc502391c1e0c8867710ad131e1c99026858701a410884c6823b35bc08e832f1c763f1208ec11d05862eec3838bb8977719545dd8bb88e0f064432a8c2907661c1c8004bbb83223b4c1d78bbb06a10476161811d1add3f166188a66823b04743408fef023a2dfa6d4d0ed0ebe36a41ea8fec9b5343b4333875f0b961a541ea8da8858738ec5da8e3b1ade3f145bf82c314313f1671d8b009683433c1a842c3860a1afc3e987d516820b0a771c41f00151b8637086be9dbb0f4c7d84e998cc23c5271dcca500d121060c885b1108208440c8902f0b8616fc2cf88a30f9938de2e390ec874b06441d285b09b4b17048174d6f80d2313c6528bb6998b0f0c7d84ca58b7a4062627c58d00d10b2610582c890af01a41088ed1076606fc42b80172112228c2014c2980d20644768801720a60ecc0a0802510ae40642df84a502d205e42d8869906f91c1e03480b70b861c1c1624bbb870a40925a0c795217122861cb83fc8cef06441d783bf078201a40c88ed11dc6007405d849f0b7e0b12337c3d703120eba294c3d50cde1b3a28bd0130d99131e1e1839307f912de1ea8da5075905ce29485190175047603481910b820ebc7688e37058a0f5400e86771dc6145c05d406980d2047425b8ba700d205cc08e8bdd0a86064436b85b109e6131c0938a7718522d0445044b780d2047425b8bde9697160423385a48baf303c79b411d8bae2d2c5dd811d185230c6851875b0686091c50c4c298d42064481785b109e631cc263411d82e62fdc5dd8173176e05cc51782471696175c19a832f06761a840348191205e16c444f85d5098e047409283a304ce30a25ddc5d7065e2a1c2eb832f1add2d2e76e84b716962dc66e18a309697175c19784b7150d2c968348b708f9b0c6420144c78ace070426387108baf175c3e68b411741)) (q (ReplayFast.packedGroup 6 0xf0c87e8c08a42f084c90a52138ba23022870c5d121c148461239058a24f0c641ff4ec79c0a38441ad8d888c5f09f43179141046e0cfa249c493088d19963328ec705fe07ac36581bf038603c490883e7074e449c3599212a42b0c8c201521183d61b2c0df9215038603c41de912d0cca3b1c27c8fcb05fe1f341b2867f2422439a6bec1250aca35f2332c1c300be016400f86cb05fe13e433d868d0ca619543328497190d485617f81eb0d9606fc39683e3032206340e18487242a004c2c192171fb604c290bc2ff0d9607ac1f192150e5a1adc02d833500ba0e3c1be51278d9613e489352158d9613e48938ec70e5a1b2c0f582ff037e0f8c35b81c3031a0cd4909d2110ad21a8a908c1431f9600ec346868f01cd483e08281091345483668786011dca005c095520b9f1a18da904d14b2362403a903c6ad0b9647ae33886cca1fb0ff41fd8d590d9d364602f90fc833b065c0ce81e50b5536160248c630899020604089431b0a0afc6c8507b802e00840964f8d85f63ea27b6c025209a19642264a598246044c0a1493b80923e821a7c34f20f52386470893b020e042c483493b9276041452c4e538d5a1b426f5cf8d0da1102623b840898bb47ac26b8dea97c306fc02081bc88133db42044b2781ea3172380c701224e0eb2516c0f103310b0e07881d90331026606a804101310a8e5938a2d16b907ee0fd82a3058619343238bd485870a8c1618be099f7170c88d42c38c060a8c161460f8c1e193467d4e4f9976394c2408e4ea40b05dc8ef52038732417a900c1eb0ebd47fe80e8618a3fb14243424261824609828fdc12323e1310e62183e0a13b427430c44418882159a637c5f718dd47e68b5804722d947de18e8298a3eb119c62851f38bfa11ac3194f4f88ce43ea68fc2551c4d3466196916b07063d3c1fd426184c247c2687c023003204aa4e2c9c5020e04244c949c5938a041452e42bd857a347c68782b91a3145168a2903ca3db195c8f6504f94fa190c5414e4781ca3b02307c64d0c1d383e0948e9323e1382e32e80689ab71a7c34b83788e830bfc6ad42bd8e82391c15e8e0e8e830afc15d8e0a8377078c0dd41fd8986413c00c8cd483f707ec3a081fd16a900060638000a3e30cbc1aa51ef80a21bea26ac02f090213528f6c65d0a7147ae23d8d62a3d30be431b4f4781ca3d1a255c5ad0955479e31586310d45450631491409e8f0bcc7a34f0d84760ad2737c4f70cf1361e2088f0c9adb00b46b1c0cb00cd12fe17c84f5097e12940128657055d34162f785809a030d4477b8047025933fe2a08e6e99fb15d42b586a292eb022414f494392860af415c8d049287340415d8d8691d7243c4a147918af240ea25ac4b50f2225ec08489748f23041408389f2896b23cc46c810b11d512ce6f28cc8859b0b346b144af895e35b42598cfe895f12d42578cfc89ab032c3c884d4a3cb172c7dd44d5895e13528f1c3b303c60eb25a1d1d70d45238647089c10212263a487cb43121e265a6f8cd831be237728f0c0fb032d477e06f915e915f04144574c3988f630e28eec017004a11328edc5411d35476613e829c9ed309046d74d578a1217aa6a6c083021606c2678c46719e132ce15e82bb1a99325e1e48fb0992b090416c44bd810612f2622c1571aad0c2e23e830a98871a7c30c4c3f9886325461f82b91889325615d82bd192d0fce2fb83f28b331a6c2cc474984fa18e434f837880af015c7b487489887310c64a82bf1965475e0128023067d475612a905e9e631ab479851d38046153c8cac5b1232a16aa8e8c49f0b7e16aa8e7c0d7013147362e88f8892d318fc4b451cb94fe29d43218a789ea73d4c3664525862214926a3c2471a8d41e610b9078a39317647dd49c792ba190c4b04995938e04244ca51c7971618fc5c951c5862e09e414e51578cd6455a8e1c6b5070139be2c0858521fd178686f8d590bc138c67188d9f06b639ba8e0c3931c35337e0ef81d919bd46fe1d58721181d46f62b78636a377409401351b987923fea8dbc3c307f5069e2d881a70b5542ee1f5866121753e6600b8f98a36b090475b51b381b60872032c0651ae1439687280269ab313e46ac51b18d5e176c3684e3b83ca38ea849c4d10cb6424a8d7c44f0b2e112a8d6c0c9019a03446474eed8c92277a069cd711eea3bb201cc03901a516a62d483b29f7313e48ce4e6d81e203d42d64e27870a3ee26ddce6d0c3e389a03ec07d00f636ea8d5c6b3021a45d401345e789ca179a8d4c0bf00cd469e01b867909f21b428d2c2f90569468e1c4827d052d46868a586d0a33f109c303519d85fe19ea8cdd0250255466615d82dd061109c630f8270a32f02a405b8538a32700548c9519583ca065a8c9c023089546460128023067e10424eece2b06b639b24eac9d511c207dc4d349ad807604c24adc0db044523a64748b0f124e07c44d648e991d227740f7895a91d307dc0f988e8a31f139c26d85e286c7014c02a8362a31b0e7470d518b8b8216b23bbc3bf0e4a1ddc1fd518982420d5a8c3c20920f1144e8ba85791df9135626a8512a30b012c1334ee78ba23b9a8c1c6690c6946061cd825d06a21a6c362517fa2860f728bec63704f602ea8bdd0d9004e04441a951798c6e45de247829ca2eb17f42358638a2e7192475b5171824e3bda210c0f70b01106e34e85ad0b62) (ReplayFast.packedGroup 6 0x162c44c48858b261ff2408c8850ffa164c408907d1001225683e88a4910b3a5c67a889520fa221267ad1211d6a33d469c5121990e3c6e452907d11ad3ad605780a702a6088c2c587fc9d2f16143fe487b824e159c35083528967016c02c84b290cf016c02c8181190a3efa258c4b110f6219a643c5912216321a3d8cf650f61218e27e857e8a033c6c02d805d0a02448242dc86320fa216a31ec63d0c0d33de1068eb48ddf01243774ced8a863ac261cd14b243514ae1ce921684df09bc67b8e971d3d09be1378c3919d9146e28d852aa4130f6c8d84e35a412452c2dc40019d0639ec2718e7b1bda3a046cf800119a1326e71a8bdd19362fca91cc6cd07cd3ace2308eb2a1cb3abc2b34fdd9fba4392919c6a3245f15442a7802681c303841fb832a9e3f02a405585c101d21b4a622cc45198d03fe0ca855101fd01ee03d8f1ea453078c1d391e0a44f02fc2f35213815202dc29e520b87860eb2902c329203546ee02c803b237532ce4e288e50216242a5fcccb318092fc65f88bf90c7a2f928f9c1e702a135663678d590da1479e072853ca1fb437c1e4838321f93bde1c28ef68a8f1a842a28547219e4022624c42b189242ba8eac4fd2291467e320919ea3a71ac42e086d0a3930f648ae51a98ea61f928ccc1e5033545f6357840b1e0e11ba8bac5090d1545be0a5838f2075455636887ad227b16d460b511d880e31724cac1dd23611f963d3876903ee1f948b385e49107193c441490f838e0b62475c90f11d626544e44133804600640994a5f8af2297a78ec24d04ae009a52fc6b71e3a1e424d8c23723ce09f419f47d7936219344f2468982161a243eb4995820a2982486c90d132a041c0828a5e921b2504473810b12192eee34f8bbaa23735247998d8296b327bc8538b9a937726ec8538b58a103420424c50db83e6042c3aa50819342042c561506d8ba2116c35786d103c637aa827c30f063a02ea81ac9091616275c0f789549f9f43cc2d54fb9a1ba15cc7e790169f672e3c85389e49f1b060c81a4f398a92174422d86af20363f3c65b85809e430a8c61a4f078bb24202779c69f0d361a8411d8235234a18d272ac0e32451310e12e8c429b430b7c8364c3988f230e26b7c4a123a5030e06191989adb077c7d942c980420b2208ec6030239359e2428d6c993b1acc8f94c33873247525a4c6cb1f712a161c491b8950700a48d4438b8d6645d20dcc38b22dd02660dc809894fb125490242c383660b0a53bc6af239107860f08f0694e30f548aa401188e6004252dc549227907a627c81e88d07136c341400d85d20032164c0152239083e10782c894a30cbc6b7478b802a1e2a4bac3371e71105620584150acd04fe4ba829c81ab035409f4a4d808e3bca272c2e909c9140634c8500907b20f473b4a4b824a04540a14991a1da3e343af4909921207c40fb89a89213327449148358856448a331c01704b601bc713921d0531126641a8425150a03cc5418499150e1abc8e4865314ee193431f8a4d14fa119c87686670bb6154c8be4499884a2a1433183b50932484c9174663950e1abc33186d089332a1c24c8a772426292c6d08a7103e626440798a83084a2a145a48a4d121218fc53e90ed0cce1d7c32b806923ea119c90549099b4229c44848a5b093229dc9098a4b03e626442128a85224610ac91d8a509693242452d849914ee109454289f78c9a48ca484d2131496368453881f718651a1e3d990da8cc71744533449981e6194c54140f39b4229c424c8425150a03cc52d86bb1dbe28fc3ed87ad14ce04044fb8d5714a217ac7058991020e2424285859314990c0e18186630d0d27de9098a4b1b4229c40f681f3104a264224cc425150a368453886812426292c913911b13ee29441828509147e01a44c8813d83e604f2079ca870d0210945428da1106a12648278b49244e19243568a770bee10e4841825104be3abc351856701e639542ce812b00d20cfa24cc49918651e2665b901a893310945428da114e2484c52581f70d821f6c3d68585191a2932212cda114e248e452884250a0a359a212cd67247229442c38a5b084a368453892131496299c51f87890aaa12643ca87a71e4217ac2da81f3058a264291ccda1247248ee7058a3ea47319646d092130b2a087c32a8a83132229dc9098a4b1b4229c40f98c270c96359a91bc6a10d3230242d38ecea46b0e2490d5213950e1abc5339213147d3eee2ea8fbaa46743544115231820e155a88dca830c92446a6f7c1f70bc930763588349066a0f4c60e4da19b4237ba843d0870d7948b627c867aa44f2a0c3249226a457041c76f511b8cb229da6f7ca87223637bc541922b09fa17d42c58fb1149a2d242838a51245a0ed40f6883522a248be8058a4aa45b0c1c533522b9bde2a0c78a86610d7e1f64371858b16921a12914c4ef0e81489e32d8a76a44b3ec43a08f14a44713d478a4def9bde160c52d4def9bde446e2c68a849bdf1954528858b149a10942c789091b422a1c41a86af0d7e1f4c3ca855d14ce041c69a89910316145a61ecc3d0c0d36862e38a869b0b487475583ac8faf042c0d546219bde36840ac8cd289cb139431087d69a07174c88d49438aca3612040c0811286340a910c0e1044537566ea8d8b02b2328a90fc295243b0bec14043e583c60f9290dd0fd0da142d619690b4a433))) (q (q (ReplayFast.packedGroup 6 0x16144488109068e1d643d688a50b16226445985491eca178a002c05900ba0a641a7838302c2162c12084fd0166029c00288590a75001645988990b0a017c02e805b20563edc2f585b51ad2160432986390a921164002880088b336bc41440058d7e1f4c3ca8e710aae20bc419863f0009114e1ce800282c305841c1c00300ba01641c9829c82c30e0c1a7805f00b2114c35f87d30f2a161441481610aa9114e1c1805d00b245321c1c34f08a620e40018383073a203c02f8059092e161420f807f11210e0e1c1800288a7000c1c9838391ae46dc42a434f9fb231e402e80590532000c1c98f6910a50b1e0018007073a0e4c7df8827229e21a4401884f194a1692139c0070006040443381ed04123c4c81885b510a6089c1a9426d8e1647f42da86610d99092e0938809201108e662c8c77188e332401a8cce844f017c02d8ce082ab04ec0eb823881473dbc0cf4087820e3122042c13b1b3a072c0ae404f8bbe000c02d80590036004c0428d5d009e31aa042c4e3010901ee00183830f85013e108812c80630cbc905400f824e159a002c05b00b205540ad8c748007000c44287f7015e221405384b10b16088c0018031000a040441640058962000c44285850ffe425c13640038962162c42d826d113207dc043827310b622640fb80af110a029c11180a300f609b425884e1000e017c02c85850006323c64584d71926187c44584590ef21c5c398810910663f6c422813b0b763c4a001c85b113207dc0578885014e088c03d80310342001c0ab800f00061cbc36d87730e321bac54180051a8a342c0db90771b6900162588585110a2044003805f0036358c002802d009e350c1a78dce809f135c229400f80f6055c258858510b622640fb80af110a029c11180a304da001c02f8059009e006c009834102621d5462b90971a8635140e982e7235a1fac26b86fa800701ec0ab84b10b0a216c44c81f7015e2214053822301462044003801b058e092c0078003044e31746a2834f1ba1092e0518899015e2214053822310b607dc13984b10b0a01ec0ab82c71022006c125850d069e1b0c256450d895a187c6e944ad8962161413684e1111e222a125c899015e2214053822310b607dc13982c704da00b4125800b0efe3092139c4b100be01640b0c41f092d028e03d8885000e216c05780a700be017402c87e91132088c0fb8dd918fe055c69f80a31bb605846eb802f223905860578885014e088c02e805918fe017c6ec826d1022001c00d8565226e37741a783411b9600b46b3877f18ba1bac31f800f0db6092a051c89904da021e27e902c810b16dc3cf8f351f46156203dc05d00b601ec2588885015e029c043887d1af501ee42d84b10f62058405080a3010a138403d826d0d7200c44428811000e12b43ed871502ba00ac03386e91e0209cc1ac83a310a208e419783b514d62272256c6bf04d90586042807b04da221400380af014e017c02d80870fd2088c6bf850d0d7e3d8442d408790b61ec4258408590b612c43d884b1110a02bc053805b00b221f4634407b8962216c3d8826d10b61afc3ee876f0fb61c543ec86e3006206844428007015e029c02f805b009e004c0ae81610056021c6bf82231e8217bc2ef8dab1b5a032c26c8d630a221ba437586f3095a1bdc3c985150c860edc04283031a0e01ec06a8d76810f09b442d86bf0fb61c540ae816100561f743b78031034212c44428007015e029c02f805b00b2007c009861f0fde021c1118f410bbe36c424b80cb09ae358c28886eb0de612b437b8793089e145484983b7010a34223f7c58509611fa62c584b08f6307dc67a426d8fde12c2018c4b109c2221442d80af014e017c02e801b0026086c2c885850b1604b444c803103e609b4463880f1122041c69f8d430d87187c6a4426d8962162c44c803110b607cc05780a7110a086c0038c570d7e1f4c3ed87dd0e3a1eb43b78ff3182e17ac1f684d901a20b840eb86c2806312c42c28591110a206440f80311026425a018c4b10b22207c2c288110b162264270881b10b622143f881f71e261afc3ed87ad0bd613643f4801b002604b405780a70436001c02f805d009e0e1440a87b1027600c40ab80cb1a7e350c13686fa806302bc0538885043600c23d8c0af014e221410d805f00ba016c6bd8d7f0c3e360a361c05f00b2308c8f78bfc8963204400386c30736138443787b110f21ff400388770caa194c43684b1001521e6408800709c221bc36187b1073621dc42d86bf0fb21b8c44288750c8621e43fe85a51e2a19848848fa71041202635085668f63001c35788788d87204444286c307461ec435b87fd8b06001c43b86bf0fb61eb4442805f00b62264404854122c216023d8c0070d8621dc44288531f7e42a43fc46c39022001c02f805b0d8621a42c685490f61138627087fc919f095480444e189c21fbe2c888ce89c3138488a88d089c3017402f8885000e216c90b86ad0c724414270886d1dea2012270c7ef00ba017c31b866110b62214356863909c2203477ac58b1ad222642da8f2c89c3192436087d30fb21ecc37184e08fdf2214003887510f21fbc3248d690d8216d42e387db1132202477a44e180be0164324860709c21a1290bc05d00be18dc05980b10cf522d632188b4a2431a7434c805f00ba18e275ac30118ad3a5e12e829a99eb) (ReplayFast.packedGroup 6 0x2600181ad205e0aa49174007a272070a002c0030246438a001c003000a0e7c643800580ba013c02f822700ce004c042801f00b2113c0018161003600740988393015e029c79584cb037e0024002914901450016009808500b200140b0801d000e454c02f8241003604c446b82731d6e22fa004c00500be019c0098085003e01642278003044e058400e80a71e56013c0df801b02620e4c0578e0b033e140483e905a800f013c02f822700ce004c042801f00b2113c05780a70036001c02d8e0b1e5613140df8009033e44842d5405d809e017c7c1800280b7013c02f80031f06013c02f822700ce029c7958664800f019c0098085003e0164227800302c2006c00e81310726001c1138005064a40cc2918b490db9013e02786af00f5013e002805f010a058400e805900ce004c00f844f0006089c1088e0b003604c41c9805d00b60fdc6488325016602c433d9153009d017e00980850006058400d801d02620e4c17340598006004c0b0808500360074098839300ba016474b401d8006089c002831b014e004c00e805f0136070a02fc01d00ce089c26881c2803b000c002805f00ba016c1fc83f706ee00741ab8353225e1664027c855009e211a00ec003000a01741fc806700b2007430b829a80f7000c1138211113200141fb81ed0da216d42f287a90faa1afc44a401d800600141fc831b00ba0164009801d0705019e04280070006089c00281610166017c02c801b0026019c1c983f90262125c03d8747038501ee003805900be0014033849700260584042801b00060e4c09882270636029c291809b227d019e0038471000a000c18d80b100be017402d8059003a01ec6cc8d8b18da367c6cb84070c3e00bc1578d93114e1cec780877d0dd21154050806680f7017c0038059000a09c41a3849709fa000c6218471064a02cc058805d036633446648ccb1946187c2038185069e139403d870d0cfa334a0c2c05900ba328c02f8ccb000e11c411381a1000a000c18d801d06b604e409d8457198e1dd43bd871b1e1e229c65a8edb030a31da0d9c05f000e01640028347092e000c113832500ba016c0ab81b31baa38ac7148d5104223b5c0178f7f1a26130405f84091c5906ce1a38007000609c4621805900be001416381b3092e13f40ac8453069e04e4238822706360c94058805d00b600741ad84ad206638c44ee8e6b1efe36ec203802f1c16115c156877504563922256c005068e001c2388003063602c400e83f70966379c6f6802f080e187c22b877504560abc6ef4453800a000c02e805b192201ec38683f711ae09cc6f6434f800a000c19283011096210c42486490afd06ce0018227000a0c6c1f480b100ba016c02c801d06ae3b2c6c48e0519320ab40ac8e071b9a0fdc0d98e111d8e1cdc6db4347800e000c1388005064a0584180805f00b2203c406845310c6125a173c05d00b20a6a163c05d00b2090414d427180260584042801b0262001c113800500060c6c192805d00b2007414d824104ce09c469c821122c509c60b0880f1b5e1fca042c585000d013e002805d00b609cc7184007800e160c0274007844e31e400180050636004c042839307f2001c41088531b86429443681010cb2418c0e1408598f20014001832502c20c04042880d0ff636043cb4085800e00140598003064a479c44c8227009e017402c8875010a0fdc8838d390a12049c43288590535021663c804f044e016c02c80851b2a331c6228157024e4294429408598f2016c02e800500060c9443a80b323ce2264180805f00b202146cc8d8b18da366c17380cb0a06179c1389086810b226402d805d06ee20fc0028003064a21d405991e7044e0d6c717850910ca382c427404f82c216940b08fbf044e31e416380030422058402d801b002634e408081310a02001c6f387f9107e1afc3e987db10d21e5438a85bd010a013a113c00500060c940b080b30036004c2568393044e203c46a84b109c2138c43b812d0b0622648f3850b220d089e00184ad000a0c940b08347101a089c1a78003095a0e4c0b0801b0026135c1ab422782c2000c2568347000a0c9440687fb044e0d3e120825d22e62012113c161000612b41c98347000a0c94406801b00260d5c5b5812d044e160c2da86e711310d1e00184ad0726017402c829b000a12c40598003064a058400d8013095a0e4c270812d00b2160c8f3856500be0d1c137834e89c7058400d8013095a000c1c984e1025a02bc05385830439138605383531a723df411344b1800612b41c981610036004c25884d78b0a04b2256c013003605840958005000612b4407881f1072041463c84b107f2162c44c81f1182512c605780a71a72162c10e44ad896205847df85850962058425687f2896312c441d907d105512c62588585229e200a258c161095b204c85244598c923d2a174c2e9244d114e0b0800500060c94406839300ba0164324829b04ba20120b0c1611e350e0e133829a84e709740018325070609cc45a83838c7e1924462434f800a000c02e8059064a0a6c43a824104ba45cc436434784ba0d1c327864910d9085e1ca821707f90d1e001832510ea1934139c003064a097445d41618b1e16242c987f9212e22642298272800b0014001805d00b20e7414e400580ba016414c8241000a203c1c18839069e058427e805f00b6)) (q (ReplayFast.packedGroup 6 0x464c4088bae907f0e747fd483b89c60b6241cd1a70d9d20ce29587cc905f150439e482d83de0eda415c6ad02861a8a173c5d105cd20a605582fd00ee0a62413c0ab1d7d208673d8d251d02004473a42d5815a02dc10d42cf8bb202ea0dac3c305aa0b3c88781b50761207e1fb879e9037039c36b4819a25a067c40ac5cd0da1204e35785d923d5001e00381c0902344b48d8819e901f44b41ff4711824e3a948e684f50e2120365a184a49013049c89741f583ea3c12402c49d23cd200e19788ce9003464422547ff84ee3e7a36aceb91e161b523fec32b05e20bcc36a41bb9bd606ec36847f985361fe414b47fb85360a5c01f87f981ba01da0c2c18515651fde762910303851fce3a08201017603640e144cfa2060b5414c4271816a02dc0f181dd04e21d0426781be8fe30f0c32b889f237e066419e920a8fdf0f0c8c647eba0f60d523f4c3c30f0e1cc653b8730872b0f0c1ca86af0ef11f9e91b87e70b551bae19186ea8fab02ac29c47218e42066419e8c0e80b3170402c4579a1da17342bc40d781ae0272001c00321c91bd600186f48a37000c28d47cd800630e23e1c00324651ec6001922e8f57000c7ee47a9800629322a3c0030a8d1e7e0018d588f2f000c78e47938006413a3c8c00314bd1dfe00192248efb000c525477b800639523bcc00324351dde00192188eeb000c6d14773800635f23b4c00323fd1d1e0018b268e83000c4c641438006050a39ec00316091cee0018a588a27000c28947378006449a398c0031c691cbe0018f268e5b000c6c3471980063f42387c0031e8d1c3600187408e0f000c3c845258006149237dc00322211bde001901c8de7000c59e46eb80063dc22f0c0030bc11ba600191a081a7000c06946e7800646aa372c00322ad1b6e0018e3e8623000c18846d78006452a361c00322a119f600187768ccb000c8bd46178006403a2f7c0032269179e00188408baf000c52d45bd800644aa2dbc0031a8115fe00190b4877f000c1df4579800636a22acc00321b114ee0018fc482e7000c0b9452380061c1a28ec0030af1090e00182428a2f000c3e645158006433a288c0031f291436001870e8a07000c8644501800641d2272c0030e790c4e001831289c7000c7f3420180060802270c003202512fe0018fec8967000c7f044b180061eaa256c0031ee90c66001831888af000c75d40bb800602ea22ac0030a39009e001802688a7000c757444f8482016a212c6570239101e19a83f987a640da1f5c32f073241521c1c399225d0d3e1db8ead03da47521a3c65d02390bde2e0918b185216ba173c6af1f710b1e80a80a0856b000c35886d107b6145a156c5491f6233ec78b427381fa16ba138c003016e465c4c642638306116a130c6b1034508ae33085b521d5089e00186ad240e46820d9c5d121bd06b615a91a505ee1b3a0d1c003079248d2058c393063609540584185955a192455841618482480a098c0030d6243f2058d0c3053e05c420140af80061ab487592070da2198417f8c4d1319028e74c8fa6803f007c5a9408582163b7a02dc3991d9500ce1058824803f2cc4051801f00b62bbc1da80b1166e2abc05180331eaa26bc0f983ed0eda1eb40428b2d21b61094057913d1ae102be55780b1166e0ed405186a5166200cc7dd8085165a016c57786cb015e26bc0f983ed0ed21e542ab839b020244ba057c655198900ce59880a3003e00cc24c8085165a028c35280b1026224a408480ae8263165405140b18b1a028e0518b51010a2cb435f87d30f2a15540588653167d02c632a8e7881472cc40428b2d016204c42fb8aaf2072152465889af065e126408580a282632d3c5a88085165a016c5778b31155e2d1c37286430fb63b7c3d68101026216d42e08b37182e17944d781ed104904c65a88085165a2d3c5a386431dbe040459880b1155e40e42a486af135e042c24c832f04c600cc2eb40b196a22abc59f8c9b1d6e1aec76f82410fa604048f88e4509322ca46e1810b140e02544d7408582622cc404286af016104c62c489291662021402d8aaf167e058424c858302621a940578105135e064478c86d682632d4409886be82c32cc42a180850ace107c55791f1048218343d287d90d7e161c5a840b181622aba098cb3f16a22cc42a180850ace107c55787d30f66181c3068c9b0482195c8f88a070167370c24c40b18006150c2b39043226611145998f6b004e1a8c0ca841a815f016c5778929166e004c24c40a7867a0cbc09540858b0e16240808b31155e021470780a3893242945a840858006116c0c985d119ce406c35790390a8604ac1978b050ece43740138f8504760bd203dc10b14521d643cd855680cf044402e4033969e01ec0198fdf16a100ce557805b15de0cbc1da8b3100ce1ab43648b47135e00cc3218a07201641540f783991251019e1da805b15de2cc405080851252174403340a18b821b32042cb37155e0cbc82b8871135d01ee5a78aaf07a6016c577832f076a2cc4363872d00be2d44033892907320d4412e8c9b186d019e557806707d60fb418281ef140e26bc130800880cf1dbc851405f87361b1202ec003168100ce321803280b72cc42e88799155d016660486990786394c36987090b561f9c32a84be809f1abc80b80f721b9007e2e887e0803b17ac0d18eac80370424009d1a90689) (ReplayFast.packedGroup 6 0x22fe31f808f15c522ee2c988b5811e18fc3268b4c914b061445283bd143922ce00a809a914f020c50748a5914a0f2457448a5943a061243ec5410b0121e60d484f3034d21de2a48d02834f150c0d3487593ca289c0418b6c8faf3b4c0348cec8eab150c351474988a61bea28fc51f0a6202ea289d1410d2907a61e783d1017506e60948874828b404405d40ef8d3a18ac2c0408f8d6a061413e838b011e0e2419280ef0cae0a5c8ec803d0a3a0df42898f92811f0614047814503d212620a2c14504fa0cb41c281b904d7199c876826b0c6d07a60c2827d03d215f633391bd21d907a60478877030a07a40a2808f10f2160c85488a483d3023c4538185028a21e40fb827d03d218dc5dd86b50aee30341c045138d3a15f489d41e9830a19ac047814504fa144c3a4887d03d21d542b991c28eab229c43c81f7076a0f8c3aa8101020a300c3eb474984fa15bc2cc4513830a023c0a288792152229428985410cd619a413e838b0d6a18b446690530dce02ec3ba806b04660a64396c7a90acd144e04788a7030a051443c90a9114a15040fb827d07161ad434f8339066e147475a82330ace1ea48dd82988467012c825408f830a051435a827d08ce47d40a3810d0b32199c33582330a2621f454380bb00e606142988775092e161414c872d1ef2461404780e703da162c2da874915f62c3c4938109214121f62e485d303d11d260c280bb0eea01cc2988299092e16142b9872d230a0e047bc808f076a39340734513a3ea19ac437869d04fa051c23388cd20a61b9c05d877500de14c414c804b092d051613e86b502960e3c0818513211205146fb8bbb00da199c335829b1fd6011c0c041b984fa1ad43a441478cd2119431b414587120c948ec91a3007a09f435a8145028e06e40388143078a460c05d4749865a0e143a4423384fa1ad4196838510fa0df41198378914f2f0c3268b3a914b2cbc3268b8e90f32594326892a90ef2bc43268b168dc3150c370474990fa0de41be90f703ce3d7c33b423383ce3d7c1f191d90cd6450c2478c50828f0e3c13e86b51ece1d241bb8bbb09ee051c33580bb0eea01c48ec41858d7208cc0fd858b0466061431f86490d7207ec43b826117dd21de31f864910ee16145c948778c9218fc58d8bc710ee27a40f990a714fe0e142c9889c90ef192431f8bef176240e457048718b16007a119c1850c9a007c43881850c92164c2c28233172e229424c423384fa119c2cc838b0d6e0e14119837d10f221da452c6492152429c472487190e20614326801e90e321c424c81850c9209f42338599020616145cb81850c9242a44b6487784fa21dc14d4899842a1c320c2c899030a2f8c7d883d315b52266327801f0b16061243ac117004d051619c814490db42a45c545bf8b7e16ac8e886dd094633520c2c86d030a2f0443a8643177a09f44388a6f10de161434f8b83020642a44a8489587a62222445c7671d4909fe13f913a90e33bdc713827d071612c2292c4f90a4906160c28bda87f319cc33880ba830b21b40c283870c863bdc68f8e2709620634511889512ba2c440fb830518ad063613e838a830b06341a583f904c20e240c6864f0d720614119c27d07161ad4437846723ea1a7c2ff8d5b1692467427788cd046601bc14d872d092d1b867498f9287f306341a5818d07f22a9c327801f10e209f40c6888b076a0f6c1ec80bb147e01cc6d7824105320c043704891822a000a445c64f003e09f4437869f238615cc72943f995ba06360c68643111506364368643031a2f641e988891749063643683350c9e09f41fc801f10e20bd41a4866f219a06321fcc86d0c9e0fe41c788910c9e007c4368a7b12ca22641da8889175922660fb8755021216145c7489184fa0cd457690cd162e21c417a83490cde063603482a7031a1e5c05d888580e647da1fcc6430d7222140fd8a7507f225748548585170d0fe632183f8910b2a2c67c83d3076a2c5c4b281f7201921b656c886d1782190c5de889914de190c5de8885071e274c8a78950910b33e41e98bc290db221456c886d070a347c765825b049e22440988be29123278c58a81f31121227610f8c1e91230cd478985b517c6312c35882f5183a3b843e1486d910a29e44f188910b1221b244cc38510f922468a78960910b278456c8643110a0e1468f887d112222560988bd89123288c58881f3060a307c61788271d79222e1de838904c233e45ec488595b2190c4428a7511220e3c445489187f2222e8a7895c87f30cd41fc8bd8910b22141c78499229e257a442cad919f20f4c5ef487d9d96096c68f83350d6a09f41be878b00ba050c7de913a90f3053428a487790e2433413e86b500de01cc28e837906fa0f647da487188ca19c462840ef865a45b443880ef06f921d659a864f178121c628a916a90d321a45c3486f84fa41ca436c9e31716429c53c486994ea429c4ef4867872644bc1978b6b049e096c427874710ca1cf439d811702222162432c7471d35218e2a5873c83270cbc5b583931da6064c33e885b8432485242cc32f16d60e4c42ac25b1da644bc429c0f1025921460f88d56909f0cbc1c9905490970d1424c4849864a1a5432a87e2908f07743e4c7c90439211613d83e6854b0e4c861402d805a0a92421c33503ca0eba420c6af1ffd1c46093865700d2195438885410ace))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9426391c1072607fc36f4269807200cc2c48269064a131c1c982050432184c05d86690a421a52134c0330b1200fc19284c723820e4c0ee8ecd10921c3430986e50cce036c1f3829f053a0cbc3eb85128073126430887ef10320c9432a86bf0fa21d747a683b506be09a46d790a50482040414c8039227d20663f780690c9a2b623f7c4990c9a27848a78bdf12be1cb63f78ad88c23193401f8a9c8067184432d8033165a00cc396864f172d031682691f1065e47ec43240338066184412e80c50c21202e40c818b0b8237aa3fecbb515ca06441978ed08f23451c1f34033803e1cb432787690932193c39690a9212e04045da8ae512da00cc03440c5818a420a3b4c499214a042c4f547498e4a3b4c0f190948e5b194c30847078ef21f3436192148c231ae43088c9a855b40e415646118c22007c3268667239a2e9a36fc3e70c2702ac13d86768c23007c2bdc64d17bd0f6e1cc832f1d9644bc127825b0222050c43243738cd211b431b42a382ea05e41fe423f850e0a441be408f8d3a17047e780a0807f023c45b803f093106362bd8380807f00fc2c2803f011e164c2c582a3087a10b428e83db1ed206340a68373047e0d020c6c82907b60f4c1ec808f007e0634452858b054610f4216851d0dbe196c30886131e16215c3d546df90520f6c1e988b887b7023c01f88290b160a8c21e842d0a3a0f6c358814d0dee32c42bd86d087b7023c01f8829031a22942c582a3087a10b428e86de86830d041b6cf5b21490a8e01f808f105222940c68f6905460f6c0a6836d06e61da4037829a87b70a8c1ed83d90c32196434e86130bb202ec0398707211e15bc24b4707853e0dac14c46138d621b34737903c85471ac415184438ae61b42151c6b10546097c1bd869f0a3a196422f86d1221a10fe2e890688547186434f86de831b202c01fc8290d62023c0c6803f0b06110c222843f0866147487486f7029a068c45287070b6a184c1518ba08e0f0634047803f088620a422284330a3a43a437b814d0d62068c67f8c4b15951b7e358838104f220e2309cfb71741110e660803e886317440d183750da1068e2e890dc80db3a9487991cc807f023c0c6834110521ac4036803f1f623c5464b85c722fa0f641e988cd0b1e44dc329867909de13d47e188190b1e196432d85f5175e0b5201fc03f02071ae42d2403f9ed2052c1c788a500da023c0c68829007e110c21890e10e0e0f4c565403f8296023c41486b10cb618440d1803f2132103419a8ea5159500fe1c7844922b600fc0c0829b053e09e475e409b866a2b2a036c18d105201b4011872d031a01b4011854d011e20a43ef8613029a005435881a30cb6194c35c81030b4a176c2ec838f0f2202ec038874880db20a435881a3011e196c32c818d0ca60d040368fb11e2a171c1ec83d30b1e19e40568f0709de13d47e987fd0bea206416a86df04be026c7d246df8c321da434e86df207a0db414f406d8d7222fc03685a4917f063404788290d72194c2fc90990a960cd408188b98ba22b2a081c6b10da240fc36683d91cdd01b604782510ed2023c30c869f10521ac40d186530cb60e3c0a5810300da09e43a4c29f1d7a31cc0c0472d9e2a171c87f88cc831b20a4358808f0bee1f7c45c854112ea1d24841818d0e591d2621987489173023c41485f70fbe1ac413e876b0cb643ec1c5867304a21964841904d196e0abc75282f5159522d612e88b48bdf439c2fd85ee916f09747134829914a023c41488b70c862faa45bc8a517e920a635b85f704fa1dac43790fb071611b43ef88b704a220a433d425184be0944013482985e6420c1198828916f1adc13e90fb08da1dac1c7919d211108fe21e85030dee196c11f80691e1522d630c909d0bf217ec0dc47498bee11143a448a58ca6023a2e1c5c30be920c607883ae901733c404742ed855e0bb44054815a0463bfa37ec9d503de07cc4a9457f83e6430222bc4570bf215fa110c0ad016e08820c3cee52049061635883db1029023e37e8187030a023c7d892091e2a171c1e984e10b16007c173864d0c8e2e9237ec6fd0b16061a37ec8b50dfa191c5a246fd811e22d45ec41879062161437e8831030e164c5c4895f215212641c288a48dfb18fc41886fd011e164c5c88967215212644638ade9063023c00f864d116d1bf637e88b9003e161441848b9811e22de3238bd2906320c437e8bbe90631bf441889e0914b2b6424c88699a3e25ca418c869030a20c4323801f0dfa1a042c9895f116e22e407548698dfa229458948318dfa061c0478869070a347c4b98ad68dfb023c31f8bc50dfa19343c7c585003d1c6e1a48aca8dfb061404788a5030e18fc37e871b0c9a1a043c78831070a0cb445d8d009063230c483883101d6263a45dcee50fbd1e3e1a088e121491c6e57b89a7214e29241c28d1f12e62aa237ec64d0b26007a0d8cc1722ce3bc20c3c8bb178622fc32388bb114a06143408b17118222f4462896501d627947aa8adc81d71afc3ee876f0fb61eb43e9871d03ee3bfc2f58c5707da136406881d705c23c0c3c786fd01063a7438d81b101d6061a467c4ff225e060c63848c79a3e01a2462c8bf0c8e22ec2c98b44917f22ec0478bd891772294047863f116a22ec45f858517922c744b581f7172a42a45408385225e04048118def0b6a307c5d99019043d) (ReplayFast.packedGroup 6 0xce01981b1087222d46608498836309943e4825f036212646d786bf04821f4c841865b0f2a107c03485551585097e019826512ea09741aa825f0bee1c4413b886484cb00e432187c904ca06c41ca8ade84cb00cc01c86430f9209944ba865907c21afc3ed8bc512ce2dbc58c87ad20a10db635688c280730db401c89a717e90e5632d806886db254c493836d12a626bc01c8399006601d446a88c511ae00fc1ca896903e6315c180813f104e307a1cac03906da0e544a949dd8cca008402e48338d5e20ca4d7c03312a609941b648c5918a254a132c25d12ea0e641a84253824e092c2b3826504a5254e01c8bf512a600e44d3cbb520722b923a0c5c10e81263e0f5905a8e83481c87586730e812636854849892eb1a7c19883330a0641024b5c2d120c122d621c88b492d32c5431f8b1a92a713ec4a940eb9fe603aa4aec96912c11c1e35692070e0d254e01c895d12a62e5a4aec03913d5254e01c86bf0fa61e542ab810712d9019e1cc8067225d24ae1b68033125617dc1cc825f2082400c216855892570db4493864907b62b621cacbf5072a2b92493c36d07b600e4572490784b6047c823436d86da126246ac8d50c863bb21b6c1b106da165c01948c58b4200ca461c6730c690db6483836c84bf097c63741b1806616140d884988cc70f0c72941b18cc6190c0d88b91214e279a0d8c8c30bee00cc6d790a50d7e428c1208b590fa61f6c3b7908318de420435687950f5a107c21691190aaa23143518b85138648dc0d88af8920f164c01946638cc6126246bcbc10c7e2f1a331c0390cc600cc851875b13d6427c71e44218ba2108480b48d593d218fc4f148c39186198a468cfd707fd233636b8fb0918f07c42f548c38c92181245fc4ed09de48e23ffcfb70d5a41723f8c1f119d51da67d890071e29198e01c85318ed22e5a25dc2a90ffd0a9e27f872503120a9c05d448f8bb63e22076c48f0975015e07680568073195c01c451797362a1c51489ee89f7161401940398066161401c448994ee1cc4054820d0a2d11767b791b719be1bfa01cc653007108be2448580807300cc2c58039045e01a43f8434190ee17446f5422f8066162c29880390682230c019803f117e117410f86550d5e29dc37285290eea147c05d822f00e6039c3928663013d1176197839900ea44bc76581111da6093c02e8d85053a0c5c193852d07ae1dd430b8a2d0a3e1754251845d09f522fe01c87f19ea22b7a372c3d7236114c601c84991b5e14c4302cb89214e2782298c63f0c0a1b921a0c8c3007200cc01f88c1064a22fc298869506820f0c1ff8cdf0d5e1e642e887f08a6300cc46185310e610d061a08a3e845f0bb411787ea918b1afc3e987950aaa2dfa461c0390ca62fac31f8bde81ff0cf407f48c180ea0e7442248bf898e0e4c8e081dd108a01d4039821c908b0c9414f829d01120bec1fd47d7a452078c3b8c13506a5154e452825b049e2062134c8770a92063c60d4039806600fc2a9803904d21f5a01cc65300722ba408e8bde8aa700e4019803f00d21dc44228552914b0d441ab81230ab12066002855906a51dc6019803900d21dc45744737864a386c20181dd07ce19ac13d91792285170e05580a9015a08341f387368aa700e4246c06915d1051e10285c280732064019803f0072123445288bf21da1d7c0f586670aa61ab4294851f01761a541448146917f00fc4228032914b43b43af81eb0cce154c3568845065e14a4765912f01763b4c7dd8a2c908b199c4c88806891b27bc24687c98b1600ca246c039103200cc01f8ae90f9221141cc832f1ff2428c474876f07da0ed41d683af0282060c0d5810123e2093c7fe82ed0cd61232422c03916451f261978ecb225e0f9476980f10cd609ec7c5851487cb0cbc765852d07ca3b4a296c32f1d963ff41d64039903200cc01f8771098e0e4c8e0832503ba20a4127825b007214b42cb8453043a02ac2988073108914b68e084c703ba14b442c87c880730c9403a852b053a09ec28f80390175215e05a82af10ad1fae19887ea90af0f04392484587ce0a7419785128a5b131c8e081dd0a5a41e48a1885907cd20a614b8ecb108920663298499103243b44148dc30ba22e9a414c5d1143120665b88bde8ee3199c3af83cd0ee11fbe1ce90be8faf1d7c87681eb0a5a15e48bf4771864a0f2c390c51f0d291c463598f4e8dcb1afc3e987950aaa2e42019c01f0c8e193c01986e517cd023e34b808e8dcb194c323864d00662f4a334c65315c9174e865882e84a7094c2294193865e131c1c98b6b032644bc1618ed283270c9426383930326184c1028523007319a434a4033803e00e42c180328af7170491486d0897f07943904039897e196c01c864f179600e42e984bf0cb2193c2bd80690d7e27ac58f8b750fb607cc3d690c08c23097490145d38072193c2bd806917ea1ab41e18c09113e1b3c0f285d10e4115ee01c864f15c912fe01c864d0c9e2f6a185c30b0ee2337423f8ce8874b43c4666847d1ced00e632b865300710d7e2a085ab0b621d542e991e080730e941af8039007e01a42bd86ad0cce264431a863706e6189a1afc35f074b38dc2bd435f807215ec326875f076a428c3b78b13177e3bc44f042698d5a4794333875f21da0f341e58319097e1a5201cc03904d20e9413480330072162401f80690e22)) (q (ReplayFast.packedGroup 6 0x23ec40b8a108e23357c56c46838b06161403489ff1abe2b6448c8ad5155e410c0fb90c1157519ae35c83a30e2100e601c89e0830f061c096463f906a2aea319c033174e189641a8b5a8c47003c401841f15b2002c56f45e59e2a1da427782d506410fbe65989c5127d04ee3578fb11e2a171c3b480b7027500b61a1834504820404016908286b73ec478a8769076a13bc62f8320827713bc6f58321041e3b2a065c1f702ba058c2f585e50276032c26c91ef0c4a188c1ad868307dd189e2858b5e859f176c1674613a3be11dc66845d3823a2a322dbcb89102e257a177c2ef0501151e32e8a92801f151c007425384ba094a04ac095153515ee8f88aba87b70f6c655881d160d14ee2b1862688831a842204067865e019a1e8c3d1108503be34b80ee84a714ec12941938d36064a070c2f101c1158e3578f068a8b038c6b642c980460b2227dc545129912ee2b0877280a301443de44b3816a29c2230c47b18b9102601784088843005c7b643e38b6e2292016c5df04821fdc0168c5b053d00b60d081ed038606f488180f719a200b46cf43db934a237c0fb89d286e71c7c4c1426b9cea39ec2398e80807300cc4dc88351385007600e80390cb60e641f582552312164c3194039803a197401c424b825220ba01cc01d04aa00e48f8832f049647ec089873b10ca12ec39e424b8496007401c884f124d092e125801d04aa00e432d91f102020cbc13587fd1026129475282a580663b7c5bf426b8066230a125c01d04aa00e48f88129065e174a09ac1a7094a02dc09a88788073007412a803907260a945b5831b0cba3bcc8628099080500e600e80391a3e108457441938d4215ec8c54039803a00e468f8ae90d7222d42d24039803a1614058801d04aa00e412580ed8066160c27d4039803a196c31f401d806600742fb825d2082196401c83990c223b2c8638394818b19c43e64039803a097432c85f7208200e48f8804908c203b476a80c5025903b600e8039065e17dc8ed403995d2007432985f720821ab407683930e560f8481280490ab236442198039025903b6356801d04ba19642fb904108c203b419791f10d4610442b1915a81db007445b906d1595007600e80ed098e064c1c2832523b209f419686b506fa0dcc1bc83c501b63ed2076c193065a0e1413e801d1dfa0cb435a838504fa0de41be81e704d626bc13e83e31ebe19ac8a191c50c2603b414b426b84fa09aa0c9c749003a0f6c1c98325098e386c0ee84b3105215e41978a511da6216467686df0b2e064a36fc21d01b6038c289829c8af3386c19287370dbd12ce33390ed079612cc34a448f8726386c26381dd064a161430983e70cce160c53b884887b70f6c00e88330caa15e424780330b16230e2238b9b17be39e461d4833803a0f6c71b8ae8891f160c1edc01d07b601a446143db95d2199c247875f13220f7431b80ab2286119c32a8f9a821b1764419401d821a00741ed8ae4821b00745fa810d0d5a0e4c3bb801d15c92316197912f022e20ba086c10d13ba00742c186ad118a2b924eec6b9021a169400e89e70a82277400e8f310ffa06e48f88ae493cf0cbc57247fd8bfa4262086c4670d5a043400e80330b161ff427d49dd803a09040198eb717b526be7658555865a1ad41c2827d06fa05347bd8514803b00744d78555003a160c5748bdf023a269a2aac01d0aaa26be1ed8ae8934f00cc5cd89ef245625c22aac01d00662ba44338554931b096c024835692eb2c0474a8a1892cf1f743b787d90dc60c1485d8fa6803b00741ed896692d3204c419496788c200742c48632803b007435683930ef2204c3bb86d70646100c10687d708b62b2a495c1b90a2a0d5a00ec6ad08c200744958103118b259c903832f118a1ab425b80bb1f62171c78a865f02e617d427184e501b6134c60387670a92116c0ca91410a2a0a624b3c32f1f4224ec12d91f092a700cc35d87d90dc61a1427e85f503da402c4d4892324562be2495c01d08c218ca45acfb11e2e078c3e3cd35159518ce00f8ad913ee2b0a00ec0330b0600742aac06909f50076230801f0aaa160c01989ff1556268448c8ad503de142c00e45558a82049c31f856688830cc40dc84410ab11186230832d0d6a0e1413e837d219a01760a6805c80731ab43bc8633079a0f2c5a486710176083401c446188c2155457484610aaa164c21045558b1601a2210c4211595118623088670b0a118457483930d5a1f1c483852b0f921f342fe8eb288c322d4230892688431ab4233854908411186197839900ce3b2c0128023003217f42308555065e3b2c76986ad0f8618cc0cc867307ae14b2493c58b1185215642a8eca918b0f5c71d8e52918700cc27d48b58b0a1d243e347c9873215644ee47c780662684561922b12311d261cc8711806630da31fc41f06a915561f2874904f647a227dc21f206a309a1cac9ff182226840418aba86ab00cc36087d30f66181c56c42e58b72176436b4277878620e2132c211227e03c40df425f95c218fc56d4009904a41140f680910bca16d400441b1a28e48b460d40958f8e2a8a01cc6ad0d9a1de4201867106461b5a019c4fb006600e43248ba715b20b945c487c9177e06c44af892b00d230cc07990a50d7e04043ed8825012a1eb40f68d5716cd06c635f898d0fa61e542ab8101020e47c44f0825500d1) (ReplayFast.packedGroup 6 0x3c24c8623089e18f44f08a290b362e2231ec0330d7a1f4c3a98f4b130628a42c18a10889f113c019863b0202082c4128c31174d18ce7a58a188c47003c0048499089e00cc35e87d30ea601a431189e1145216245c4462380663d2c308c983214e1624508444f80661af43e987530e2227fa01ccb13089e00cc2e98af90d761f4c01c8aaa889f00240598a0480733c9482c40098cba196c01986bd0fa60024007803916ce2aec090c44f20b100e601986bd0fa6002400781210f660fac01c4517820200cc28b8edf1711145e3d990af0c4500e656190af15b1002600780090a2e184432d80330d7a1f4c3a984990c121ecc01c8a291712188e30384270b422cb2308c5830a2f196c28b4609937228a45ab45178012182400780330d7a1f4c3a984990fba1dbc2c485170d5e00e45148b8516fe3b9c77846098cb62bcc5898033106a2be42e9c589001d16de080835a80131974004857b8b1e003a004c65b0af6003c2c48b5700661af43e987530ba600222bdc00f0b1200cc35e87d30f6615ec5df90af170915ee00780330d7a1f4c3a985d30fb61eb42bd88350b6d15ee2c480330d7a1f4c3a985d30af62dfc81c8ac28837064420d45d38202046c425400996c200cc35e87db0f5a18cc0048aba8b6f2b640048ba68af700cc35e87db0f5a2ba45dc8009179d156e28491fd1aae1c2c345918f05c6072c39345479f921dc21a0c6af0681016e12e805a86e7305c7c687ec86b7107c82443558b8243aa090c1210732430a16ac3b323c628b2129c611001d07d622083528277150c88f81a881db07c450140eb8c5a1602065c87b08660f8a04ac8b1241e2472016c125022a1bda007c00f005a2a7c0198a8f12221b043ee876f019627ec1db81f70129032e0078911005a2a3c54f80330d821f6c3d6809503ee355c2a3402d8ca600cc0078a8f12221b043ee876f0fa61c743d98a9d0cae27ec30485d3133207bc91583f1152a0afc2c18a9b1fe22a641318aa2801f00cc35d87d30fba1d4c3b780ed001e00b406580eb093200740fa813b1e2a1da47d884ef05aa0ed48a48975176904ee09d80330d761f743b787d30f2a40d42ad855704a60edc47d922b1305094e4b6810713d504ee2a08583027507d601986bb0fba1dbc5fa8a3113de20b44b8413b80661aec3ee876f0fb61eb481a83ed076a07d41db82531306288409d8a3083eb2f2c57289eb17ea04ee60b832f0e4a16d46588ee11e6d03ae1b9834501460edc7ac85832069032e016800f01da04ec00e825501d6032c0fa89a71e2a3ec42e38661076a254a0fac033172e25b491589ea8197196c06540eb8b0603b4007802d027603ac81a821f003a00cc35d87db0f5a07d456a85eb0a161e3a0fac0330d761f743b783ed076a13fc39280f71d5637c2075d03500661aec3ed87ad0fa61c74464896d179627ac07590c10cba2dd209dc02d00661aec3e987530d720e8c24c83451eb2160c81a889c814725b484f89ea805b003c07680330d761f6437181f5005a0074051825d06b604ec1aa8bed0af50d6e01986bb0fba1dbc1ad455b927a28445cb855b1709028e01986bb0fba1dbc3ec86e306b616dc5128bdb01462f7a2dbc0330d761f64371811d15ca15ee4ff80a315d10d6e0348ae504a727fc48c855b15a900b60fa800f01da00cc35d87dd0ede1f6c3d687d30ea61ae41d18499068a0404341871f1abe16dc2bd802d06b6094a016c58b005915ee0348303958642a448c41f58cb619ac12a801d03ea003c0768033060604ec5cd8bdf106a19745bc435595ca32945da430384aa0074065c2b70cba00cc35d87db0f5a0d54065895f17b62efc8288b66819700cc35d87dd0ede1f6c3d687150fb21b8c3db87d3106a24cc43f8b7516de22045b0830321ae032c080857a86ab24f45cb8b5720a22e12129cb9b102e25c20fac1f5003a094c31141f58a8200cc35d87d30ea612641a281010ace107c32d80330d761f4c3d9860706aa2e9c81c8bde801f03b401986bb0fb61eb44918b1f001e26a491581f515f1149e7728cb083eb160c58590350bd6142c2c28aee801f03b4491800f03ea2c4c31e801d04ba149c09d8b228c7b12648548af90b06149e0348aaa83eb0474555400f81da2c7c0fa800f0cb62c4a007c01d163200cc35d87d30f6618f420f800f15f220d429341f58932248c01986bb0fa61d4c0fa881715f107d607689230b062c2c15b8b1f10c2217c01986bb0fb61eb43ec86e303ea149e32e8af283eb1c2c28491fd1aae072c345918f05c607d2076c6570cd603b439d87bd0ee6194c3fb85270e922b62293c52715d23ec42e38321132a3e3a3fbc0330d761f4c3ca871d0caa00e43fb82411d6e2e24915895e8fef0cbc3f591f11da204040c18557035607bc49e47bd8b061dce39d80ed00661aec3ee876f0fb61eb481a83ed076a1dcc4d08ad515d2305c357907e8ee700cc35d87dd0ede03b432b873b206a0fb41da821f0cd61c9427f814101ee37c239dc65300661aec3e987b30cae19ac39d87bd0ee62b646528ba68ee704743b947bd80d22b6403487738caa1d26019863f8c7e2b0a39dc03304a6160c0348ad9203e003a076c0330d761f4c3ca89230e7626a4076923115f103b6076873b8cd61cec57c865300662c4c41a865515e51cee00e8b1904a6003c7718b128e6f246440b8ac28e3f))) (q (q (ReplayFast.packedGroup 6 0x30c10980110472093c12d82030537169467e84170cc9080e1c9834d0ab211a405d85a50aee080c0c0401184260e4c14d824f04b615ec20580110a6a1dca14dc0c301120c5411cc393023d05a60b4858084270e4c00885350749047e1a8829b06620a02061c393018611ac0b6811f049e096c33285a4823f0e4c1ab83510ab2047c2d2416d8b62476c19983311255030e0448323002214d41c980c302da097443386b306ae0d4483285a5018a18f4151416d888e1ce2061c089072616c48ed8333066224ac00c80c305061b9a061c393002214d406183568113004429a8393011205b4109872b003e111c1c14213872604fc14e82fb1d8610020b6c089002214d41c9816d06ae0d4c395825b088e007c2ac817588d614c20b6c0c9008e0d3412781118e8e1cf408885a481930e4c14f4089802214d41c9808906ae093c00f830b06ae096c1a9855908d60ccc34f869b049e44bc2c48c9d04de1c641af83fb090e47cc43e40898b120e4c0448331069a0a54064921d0f1e0a02064c01101120e4c09485590a6a11ac061c01f0aca14c2044c11702520e4c1a8882f006b093c18540119b660c94008402f9d860d4c350869b1ead00a64c68d9080230e4c2018011005205d48b6402980221624329844707260044044840307f6084c39885170fc607741f382ff003e195c04e82fb05b61f5c0a9868107d205d40b680290a6215bc65b802f1a3a19f431184df006a30846dc40359a6636346c780351ae500a60618f090051030e65b85308113100c0ba912e80230e4c20186831d9a1f8c2d28011065a04c487485b11e8500462d28393002220a4897848f108900462d285410726100c34183fb03ba00441f386af011208dc247921c81130e4c1fd80110fae169420181dd0d060f9c22d86af0d26150476687e309c61a041f48295003e096c118857b095214c42b78fbd069a00a401784d51c5900be30f8c351c9e226c16f8e03019100a611c8c3480230e4c20183fb03ba169410e80bd1d9a1f8c34184e30d020fa4197845d225e3b2c0238117118a195c33f80891da63ff4161824f12561e242028531002200a40178d1315061bc43a8830d01863882017c2df061a1d3c3769165150600bc690402985d234447118e2500521182174ce591ca20ba468d40118022217465d830d0e9a3cf46238da119691a4e0b2915902a10c6634983190db91e262b7878889532c9401184a89053159454843198b92171418c415ba236056c0ac8d3c904f3c542778768895f247c4318026859b12bc1668d60903b008c226427183d609c20fac12703e90bbe177829e8ffb2d54595850916711fde7998c748fdb0b0c27f47c3865e3b4442b8a2c8f7b1b5c46847b78be609ba3b8cf4907f51c1e4c6840d0af5141628289570a0e24ba289c4a30175131e2638205064a4704127921d05f61c1c2bc832f0a46144a26ace291c5e135465145138a26487233ec7711c810ace15782b3015602d405c867c8f2314c400f409981320b623c7c68308010e961d2801e8af715642bd45058a0a142c49a47738706007a3b8ccaf090238e2008c01119411886310861d1ba91d267438de4838b120c23b8dfd1b920714697473b91ca237c473883711b91ce6137801e872f0e5c20147279bf2371469581c519c918461a883310c2100466538c41195a32a464f82bb00210326064830d0e72018a392c96f12da24a449e883712bd1c7e8b691f910a634da388c023003204b2341c0ab016a0872335c32f0f8519a60b9865e89d713ac8f3463d85fe1e42311cd170902345230fc02b00523012185c29d243a0fea137c30b04dd184690f83fa8c13100c42383fa87070e0c304848508fe3322304ccd1090239d22e9c3df00ee04a41ab43a5874a174a298c83d0a622ffc666442f8aca07d621781f48ba73344740847b1cf50d3e197912f069e16c634f85fd0bfe15ee0dc83528ac314145bd45319c0211cc664451781723cfa112c35106a6011c112444f9cfa38cc30f8e8487073a0466684831ce50d3e2b086a280bf1a9c02f42b58b8e0ad21a0c51d21d10ac60c286b105621704050827309ea129417b82fd8046065a158c3d323a5094e35880a082c3150c09d840d0b6104861ad90ee80b740e41a0403985fa1b3a007c98302162842004c57b0012094c01c805b001e00cc0b0405b9556003e090803900b6003a129c12104a600e20b0c9a113fe2b5445583050cd1048600480330d7a048401c8aab0fb21b8c4ff8ad50ca62b9475685090cb22aea090c00900d2174c0048039093200cc35e87d3001e18ec08087850242184432c80330d7a1f4c3a984990fb21b8c304816114522e1445583050ca614c20b0c03313ae194c29885091d5904865028b0b1352429c57c865915e6020c58090490b3a107c8898aee807300240078039089e05840908ad9144a00cc35e87dd0ede1f643718ba717be0ac432a834f17b50ac6019859b0d7a1f4c5b3851707050486007844f02c2048401986bd21de166c56184290b42007a0b0c44f007200cc35e87dd0ede1f4c38e8009001e058415889e1177e07cc1f683b515b20e6446742b1824200cc35e87dd0ede1f4c82c89ff13422b540f983f107320ae460f8c2d104e0ac2090c0330d7a1f4c019812082c300240348ad9001e113c01986bd0fa6058482c444f80661af43e987530012) (ReplayFast.packedGroup 6 0x43635d87d90dc61a2c02b82cb0e4d015e6358dc11cf639fc31080571b3d0376058831505060e4c12a825d019214543c580f50196093c12d857b002216440788323051e0c041a68101048216042da8f7d01ba0ecc27f82a1095a125c20f810d146a0b043a287af0c1a2f92086c10d11aa044408dc6430c922f62088c95d11ae20548e3410d8d761f4c3d987950c1615745c740dd931e3e0a065c6b30c6e48b42c040c9802202c412d802309ad031624e841c81630e4c1ab83510d3645ac062801100e61a8405883931d962ba2062c393018a0c9414f40c58726031414f40b18ef23e1c05840c586460c541c983510d3645ac008811f01921f34062846520c903261c9916b062a047c1a8801106661a7c34d86a108ce06c405240b18f9a118c2ec8580807b0f7c03b803b06ad00461c9801080533c3416c400d9d4e390c751800d1d3d00460088029051e00f47918402806b2d8c2b08bcc805300441ab8171080600441ab803b01ba05dc03b401187260044014803520660f141e38f3b22da044c8b5845706320b4c42d80bb0b8a19a436e4035805200441c99171070e0e342d24029802200a41c990331e760c641388011072600a479d903305e2163c2a9885b006a008c2a580bb07c205442e28469115900d6008839300523cec81982f10b1e160c2a9885b0046152c05d81510b8a11a436e858102e61cbc34b8447221900a60588029230200d400883930052032c10485a4806b0e4c2018011072600a41f180190cb200d408d905f12d6070a01ac0110726032c2d2402980220e4c01a802909120fec201820d00d2145c3868c550d2900a6008839300520d4c093810c8187134c32f4029806a00441c9802901130824201402987260324198832f06661a7c34d803500220e4c2c3812710f642ac383801f083e07d40148baf048203dc43e85b503ca067c7528fd3053a3eb490e81fb080207b45fb86bb0c1e1f6c3d68ad317c6142c2f44035806a022406180110726043684280c983f21692061c03501120d3419783330d3600441c983150646096c36285a5041206040a481c3017625ac1839124811300441c9812710f620241a9898d03ea112c206831506460ccc4b585d7000d00d6192839300220d4434d8ecb114a0c54191803508d2104c3e685d715a100d61c9801106a21a6c855905f1d960d5c2d28323062a1e04350803503fe059440f80bb0b02173c568403591423e1c2c08f9703d60b9401a401181120e4c00880c307f60ef464b87d71a6a2b42061c08900220e4c2c1858f0d6e0cb48b5822505060df2044c3930022030c859840304320224064824f04b604441a98747021904461c98011018603242018219011242cc350810d898e19da061c325011302240088393021a42cc20182050d26030c1a986a10d360ccc1988d0507261454235830a818700440868089008e0e4c8598403040a1a4c127874706161acc061410d821a00442c7839300220d4c42d831501120ccc28a811107ee163412e912f0b0609040e2816d02e6079c6428724838b0c842fa85c920b5044634d86a1042e0ff410280bb0d2611a4682410d8112011c008825d0b06043422680230b1e04b2086c0110b1e0e4c008808902220fdc2c1831504ba011c1a68735048216341f48225025a03c41018867078207ec00f810d04261c9c39d81c518a6324c0d28c7a840700440448583008e04b407887c682db465c29c84ef1e2a416a088c31500220e4c12e8047042e0ff41028583025a008c226801f0f6e04363df8382811300441c9808901930d4434d86a106ae100c3088165018704346824089811200441c98ecb0fae1f1a044c31507260d5c1a8801110b61a6c35083fd02ca081468280bb08da047a008c39303f2004201ac089072d00be48981f11335004600881310d6e34641de8ae88023004432a80c3005e0e4c01a80c8805f00bc1c9846b02220d5c1a983330a29044601780c30726043614f8047069a093c257862b0539030e0178011072613ac061835706a61cd4199802909a6104c28a40c3802205b401780c308a20c5418d8f2f0472097412d8f7709a6484c3df40c3805e05b41c980c306a2093c12d829a818700bc235816d0ab2241c2d2402f802219540b6810d00220e4c061835306a2011c12785a50f920444101829d027e361490e80b91ade1004764802e84070e4c061835106a6011c2d287c9049e415418a8323040614b43e18307077d080e3578d6f15a104461c9801102da0434061835106a6011c1f085a5049e1d1c49d81690616391c39c40c3865e169448380c30f910436008865502da0e4c433810d049e096c08883530b4a25a42cc828304f61dc2088c34d0221043643386b307260d5c1a886a11d8616940b4810d04060c54916906484070a54200827b03d60f9a0b6c203002215042c48393085e15d424d811702da08e43d4834d1f7908e61c9835106620c2c18a811e82db11ac0b642138e923342101c0110caa16241c9842f0936045c1018213049e1454185831506461ce49098ec102a21cbc43e86972219084e1c9842f0a820d4434f83310882007c20e830b100a09ba101c0110726219c0b680c39ade2b2a008c011071a00441c98213065a1adc7de91f922da45ac12780c32202045c14d40c38aaa45aa008c7c50021022682d88a080230e4c04483150646)) (q (ReplayFast.packedGroup 6 0x41540ab4031800a044401887f503a904467ef81d4800b0e141cd8399012e1abc0dc8255038a0cbc8f88111041e47ec4018177036e361400287471f7a16942c088850bb20b3c1ea82a6836f19bc35782a907660eb40db83d505b20a2418e87931f3e084e1678f52841f0e140e2839903720cbc12a91f10222025c357820f0ba2152432d858119621e247de87eb0c01083e1cd8205803a2eda101ccb704d105de32b817683730e1404b86af0732071419781b90ba2152435580f70b0232dc75241b9838a0cbc1c28097073206e4101866f00d207e478a85c709c1080e0ac8f8103e907e60bb806883eb41ec0ab41b9838a0cbc1c280970d5e47c4127825d02623b4c0f381eb03323ec42e38177041e12dc0dc41eb826201a4769819903cf153429341d5803a2b9a0e2c01d07362b9a01cc281243a00e20dcc5230be903fe8f880ff0a29027602180d70e66027404f82990156005c14041779f62171c413820f0be905967d7816482eb3e64208860082cb3d14368415b8336078c0f286d0803b000400e8d1f0011007600e88b702ed00f65fc8d4a803b007401e865502ee05940ba912f1d960cb4769803d038a060c080824112e600fc00081b91dde056a0e2c6b70cea0f3c1968ecb049e04c44b98a5100d2148c2fa85c50eea3d0a0dcc17702ea05948978ecb065a3b4c12d8973007e214c2c988c282eb06e45744169882e05a201ec01d02ca05d4897803d1d96093c08082411dde07140bb9171007e0cb40008ed10306056e35d87d30e3a3adc4f2896502b62c5a0a4c1f7029107160bb816512e605940bb803d22e2057c565403d82ee0cb40b283510aaa05dc196816506a2090477b8101038a25cc01e41c5837205dc196816506a2090477b8101007906e60dc8177065a05941a88241007e3adc56441b982ee0cb40b28351049e439c6778ea4807b00fc01e41b18d8206ae5668aa512ce27f20d3d1d3030a170412983d91fd209ca0bbc001001105d60b28c370696097a0b6c41f2245059600083850011057e2c282e6809f162c027415b83de06aa0a4c1ef12fd02c6058814903ee276a0acc2d5047a055e76881311459052649280b1135504c605a82af23c5025e018839b012d04b6149890e825333ec05d40818102055c61f41278bda13042d54035806a239a08dc15b0fee319a08bc221183100c60008031001216345fb403195d20cbc018905500d10436179832a81eb1f6c38a815e8193336c746847b1d15031612d908a8063025c2ca8030812f000404b40c396c61ff2018c0310b16000410f88e9183d02c60f881ef161900f675b8edf171d00d64ac81f3124900c6018832f225e3b2c12d9055006a04b40788ed2806300f42c68030812f00245fb403d8002002457540358b0600c60189055065e2ba2018c03115d20cbc42a403180622ba4000832f07ca3b2c05585d3062e093c01a8d85053900c60008031065e3b2c89783e5049e097412d8117037202ac05a80b9012e046c29e856501ea030a01ac6b3069d00c6062803d0152151c018824f04b615ec7e580df050e097400080b106a613ec5dd85870012007c0fd80351d0102c605480ad069a02c42b881a9159502c60118fbd0ece069c05840c58062093c12d857b0046114c0628ad1209216f48ca40c5800200c412e824f04b6043406486b301890326018834d00020974127825b021a114c09380c58b0e087c06281fb0191049e2d886a2818b00244b7403186a20cc4865892b06ae04a4018803d1f960cc464e80ab05021fe2018c3510662432c495801f06ae0d4414f86a10aca0cc434f8129018a049c01840c58a6a13ac06291e6824f15940ba411f815600a208dc1992001044607b8f87075d04362bd802301ee3ebc0d48ad081bb1bf449040b182a2177443e403185de1fe2000c001026200442c980010d5e00041c987790162095412782b30062096c12e8fdf01ba009c40c85590a9a1f5c6588ee5003a116c56740dd80020e4c3bc83cd0162095412782b300620044011845f0a96054445c8580800300042c9801080af07546df40018002162c0084001872600048978ae880030004058839301ba04341de888900ae0a0c1bf40dd8002037438f810d8726000406e86b70d8a04040868aeb1dbe2b1a086c03f15d500061c980011c36409c0ee8325002202c412a834d04b6093c3a3810d00d2170c28b85790e1a211424a8694821b087434186df00e604fa000c0b104aa123400040f58942197a02bc7ed0801000607a80b104b6000406e812d01e2015c1c98867049e00441858073043a100a07ac0010726182206ec585002100060588255000201a4058800109620c8c18a8ad1019721dc28985d6819333446f681591b3d000605880c90a2a03c418a83230002004423180bb00ae119c12e8591019603741a58aea81bb097c57540cb8162097456e824120b21f4c35d8aea80af0f0427f40018162032428a80f101ea0e4c12a825d0f16093c12d857b05060c5414781010022164406580dd0ae2015c20f8491202e2b4427f83f7021a2fc4000410d8002046c44791c680af02c418a82830726095412e80c90a2a1e2c07a80cb049e096c2bd80f10e6a0c8c1478301020200441f4849709fa39b456884ff07ee0f04387872f048604345f880570e4e258c49b842b1281043608688d50236257446b87f1238d) (ReplayFast.packedGroup 6 0x29744c98a53010e242a125c24b01e5041e4b089e3213e29e2041c0330cae41e413580830cce162c000810684d70c940008c0104e241e4083c583020d020e32b808304d619b42e38fb10dae1b0c80842718d2a14cc29086d70da617c41ff426b9e2a020a083c02d025e23ac08384471a9e35940c1824702fe295200ec01d136109a608a84ba84cb0004317425f85ae133a12ec0011f25096e19e883084ab0fa437e4083805a020c1ce88c117be1aec3e987b304a9020e0168bdf013a1aec3e987530002096c0418c1084b723fc4c2909f13f1095612a86bb0fa60004041809d1a4909565158a09233e28320afc15f171d020e9088082849f0bf466a42178d5e3a3a0fec679234e13d427c9014836333cc36641ab977a2f548fe8b64825316fc09441899e96060e50688351425041e5c7896513ca21d435d81070fa505fe213801e8107265c0418a5482bf27940428a7a82b3475c3b3410d84de05fc135402d8cb60564016810d0bee07f4841410d82b200b42fb886f021a056401686b50ca617dc10b803304fa420c210836d0c720abc65b82f51d4a06c2086c159005a1ad432985f7042e057c841827d0ed618e47e5848b021a0a620afc159005a194c10b827d21061dac1c58fcb08920434119402d8cb606ac0c4802d02be01a4565806d0c3100b60c4815f00d22b2c0ac815f030600b20d5c189091a057a016c65b02be09540c480690ca6085c0ac824f0d6200cc360825b005a06ac35885430861096e03486b1159610cc222851d05921bdc3aa42558312057c000824f02b201a45658a3f21c20c0a127c18902be196c24642438d9a3f542fa4189831205641218edd0ed23c5427a8fd31595090e0ac8189056a057a0c4cae917da057e0ac8243049e057c5ad82430b0a194c12182170b0616240c4415f82be17447528ef921e6312a0c4c01f043e14d481a8c250a0e0622127c2430b0a2de412a82170066090c2c486c10fb61eb400f88e9049d09562c18242849f43045e741fd888a07f2125cf590c75090e121800102b2092c2e88499197a4204852424b854a299c4698b7e848700040198a87173602144f7423d866a45ba016c69d005a159a0c1c43d085a14740c14239802a0494003422b9166083a112c21121a104d609a9048844312bc01386a108d6160210bc159042e2b2c0ac821703662ba210bc65b0971083e1088265226107f621983408313232c5e541598cb607f40c4815900d22b2a0fec15903fa0624034858901fe2ba20fec033000206240ac806900121af43e98753147e30dc1ce87368313196c10b803302b21aec10781fd0fa61d4c750800903122b2a10bc00103fa299a057c5c7064202bc4134189842206f41e1910f03121bac2e581770db907f61078159001200cc35d87d3000207f40808753109507f61089149227e07f4752420f8b062ee4000815900122ba40348211059206442cf81bf17c2418c4518f3a83f317443cc41359a1e04d20acc65b02b200240008033093218ec61b839d1eb10566329815917ea160c0ac8b79000200cc36089ef0fa62ee43c28753150e28c45e783450a1204041ad84bc82b3056400481f9176905660ac800903f22d6a102c5b50fcd05660ac81f90011056601986c1139a1f6c3d687d90dc61f4c3a985830012000401982050872186434e869f0d2e159c0ac826d02020d1451d42058a6a12645d0914f1e420e744a44203893226e484f893283f33ce42e887e683eb2744536914f129d07ae478810513e10756527914f125906be38083130d29060e87385f90bdd041e083871d035e060c69a8bac838b18b40dcc26f092e007a0dbc411022506562f6817307b21b420c3c6b108860e020bbc4ef09da1b4a0abd0bd1041048e0738616822708c47e040ff8d5e3a942e8820281d708ec0d640c58796457204bc1f31919019e4d989bd0e1608ac8fe402f956a2b1455f802f1aad017e48a8ab7133a2144566405d82fa4522018c3cd032d001640d83fe8003000400280971fbe081404b845b012e017400e832f0a92174400086ad01ee0654018805f04962d2a02fc6ad1e2a171c075405d80021ab400e832f07320fac0339057018a44bc01285fd0cd6055a018c01d23e2096c12780010cd617f407f401d8002017c0ea4005865a0e1413e8dc71ef60172000c005012e3f8c00040059fbe00060ea8001003a2fdc1c288688003001432a80050cba00040bb809703aa0cbc0fc806906a6202409181128003001432e80970d5e075419780010732019c1a990990ece3a940ac400182ee025c0ea81870d5e0cbc00081e70bca00c41278515111607aa018c32f23e21fac388803103e9068e2a48cb0830f025c357817703aa0cbc2c285411962079c35580f7034605640cc91f1049e04c20bbc6590009044e35788270b161da4190801f1f42158c0b8826e822339ec73a861304d500c62a4860119610016002811100620cbc82a8c4f003a2fdc0888005006244bc0898ecb04b6093c197905720aa154c337897302a21abc3a38fbd00d2171c2c041698a0e189a088c005003a00c41978ecb225e415412d81111da605a4429859517ed05a6088801d10e5044600280311d96096c12781110f620974897832f02ee32c435785d1030e05a43004177822200140188ecb04b6093c197857b0d5e222a088c00500623b2c127912f065e)))) (q (q (q (ReplayFast.packedGroup 6 0xae4029916880af024c02b8d74812707340e88d9c8113175433890ea800b01d404983cd001e015430180050dd60224066810309a21ca42b18593021a007a081c3c3079a070c0df810f060e067a044c3cd0dd60f0c04484c902be02367528813102241c40f3408987860f341e581c3037e03c489b8103033d001603a809307860f3400780550112001404684c90dae0464007860302aa057e2cf8f9102690556301912d20e204d640981e6823302341e585d6800b0f0c04483cd0796070c0df80f1135a44dc0cf8103000a130475241038baa127c26985ab0d3222fa049c075015e003c02a83ff07fa0e741928315052601a408c809309a21ca408184970d5e119c41c411987fa0ffc1ce81c3037e03c489b91b10dd6067c0bb849f09a5033608c86d8815f015403a865d001e047405785c10b961734375820f1e9a023436b40af84221b7487a82270a321ef203ac0550cba0624007405580aa003c03a80af019a2aea044c39d011102be03a849900aa057c00780af019b0c6c88781ff07861e1c0da87990b721bd464a8eb6815f003c36087d30fb21b8c3e8875d1c8a02bc90887db0f5a1e141f481a1151a0d8c5728ad50e1645d48fe8d571fee04d2057c31b001e08448878583015e2b1203ac15f0c06197a02acb7902be059c36087db0f5a1f443ae87d90dc61f4c3c28075056e0fa45fa8bcf0e16355c8ba8ff723fa139c0e582e3019a0c24782874b00a60154426876107720d7209ac55b09ce05540c14075826a059c007806900ea290a0c4c11d15d1059e2c58583003e1b043e990d5173503060b380c10379029635985810d3a02920bfc2250456067a0afc00f02be0c943f4918701fe2b2a0afc00f02be3d54574415f8b06195c09ac18904d502761208f28801f00cc000809d0cba003c083c4991e9618ec080912306b62862007c4991e96003c31d40c59e9627f2051c023033102760198083a36a002e000800b005a020c01984990c760274082858912bd0276005802d13c1020e005802d00bf181424c400b8002020c02f800b093200fc891863b083e04048248b5a8107000402f84991372429c5ab405f8002002c01f9123084e007c2c28499001600fc31d912300be05fa03ad123083e18ec08090491e96287a033d0491595017e2c98f58805f00fc41a400b8012002c019827a801700b4005808300ea00bc02f80010512428c3ad810700ce1afc33187db0b6a1eb43858b6680bf1d7c1e18ad8805f00b40058075005e0e7404e86b10eee017a04ec6b9005a00bc0e3800b073a0004051827b23962da446a81fb013a4294605810b0b3a229a051c02d00ea00bc005872c80bf06cc564402f805a020c03a800b0002017c144802f239623548a789c6805f019c1e186bf0fb21b8c851875b020e0754051802f02bd028e4db914f1261019e51e8917229e267a02fc001064a00cc35d8ad90fa60f0c3a983ff09320a3c0f687830c7616d44829205174d00be7fa9174801700cc005831b00ea00bc062805f0002019c36087d30ea6080a033c1f500ea002c017865700ce0c6c41186ad0ea61aec05187d90fb61b8c3d6826d15c9017e1ce852b107e100c1e68813049500be0058001038e1b043e987530406019c41a8075001608140e381f50636000404187b30ea6181c35d841f0fb61eb4051802f026a017a051c3c307fe028c0f6815e80cf002c18d8075010607ac03389b5229e25541ce91b71571019e03a800b04e2195c0f5831b0106019c3f7828080cf255436087d31c8a1b043ed87ad0fb21b8c8a790ef214a276403385b7139509c6005808303d609c40e3c39d038d09c68528955020a275a102c657001507ae00580830002195c0798a72801700cc13d800a8243091c3dd886a801701d400081f50016081414a81211d6e091c4bc81eb0c75048641a8eb7048e04848a788fd0a121ffc47641219d6e091c4bd863b0d7e09c40808120852b0c94333875f0d2a0f0c2668394801707d414a800b1d6e42a412388f0852b20d4005ceb7048e0a548a788f311f218ec0058101083e412447a429592f6260431d800b0202107c824897c840b07d40418eb7048e25fc8a788f683ab1aec3ec87db0dc61eb414a89031312075451b82051dfd0a5614a8297121624048fe870b078642c214bceff03e216d46ab8a410fce29a214ac9931316261c102870a80eb00cc03a428f92a2427c4e94075805a01d44f2802d000229ec8a7827b12c90a264a889d3229e29ba0fac0010931071e18d829f052e0fec0e382d91d560ef411a418385c63c4203ac03316f2021c03a818300021b0485290ef0202107c82481f484f70e7461b41838d761f4c343859d003d057e29f8d56810f00045434075805a057c043827b073a060c144864d003e01d414f831b0c92370c5194289830626ec41a8b9a850305fc8914183810e000414086491511021e016808702bf00cc000815e810f00cc0438eb7048e195c0c14281800209aa13dc03304f60004475863a84f700cc043c001005a09ac53d40838b1e160c0418c9701060e248b5812f11d63052041c0010b06163c13d8083005a021c144828110da2582144ca790503193c438427b810e193443840878b06021a138c97d229e23d2043c58f010d092e280883a810f021c000824a84d7298441a8a54810f00b40418001010e0fbc31d408794f2) (ReplayFast.packedGroup 6 0x2ac41c40d7887a10b428e84670bee035c2574157887a10b428e83d302ae1eac13a865b1e15055e1e98591086e18540168ae68293142c46340218042005477286f2828f132c29a414589ca1e7a099c641003d04b60ea8f4082531e9c810412783aa256a076c0ed11b223bc0f988f681db0524076897682233e74252410f80020e8a086c03f0d7903f60e8818a81d3103c08740e583ba0432071c0e304d9035e2ff827e81ab078c0f540b78d660882050c4bf2331024e2388110803b18c400e408f852204b2044c7df04a1010e02180d705310176101800a80b30f4c19a8c0f1f9a0d2202bc5f30341013e40b80318eb21e6c73840118a9200c41aa85c11ca6481c33980112316078c0b991490176036c2d5804f032613140e240119f8600c490385c105ee394c356804f056200440f18deb20d6023c0c985a8809f013c01883550ce6170472992070d5a00440c787410402209402b86a10b56462c67d880b02e60dc465b8ce080af013c01886ad240e08044128741002217047e180570126130c0dd40579f8600c43a086ad038d013e2e08e6d000200c41aa804f0b1e08ac02c805d032604ac097803b0a86015c0e2405d809e004415640598b1e013c2e08e6d000200c43568011203616bc09781911015015e000803106aa19cc2e08e530d5a00448c581e31bd605cc6d28058809f00c41aa86730b82061465e804f02e6160c2c7800118c633547e1404f800217040188e53240e0d548a4874111321cfc0d4812e8063163c027803122920614358828908aa170465e805d00ae1fcc173405d8b8213a427782c680af00c48a485c100ae369c28c805d0d32049a02ec2890cf2028202bc0570062452404480a109de017417b4089a292170434c85ab0002016602c8cd480bb00c42e086d1051202840f181450cf10166687859b0265015e018914914fa00442e080570d321b242d58cfb000213a409384a500b2022478f805d0ca614e2044c0312292170434c85ab09d233ec36384e10faa07f202ec001002217043698f1f01d20bc417d91ed04ce0a6202cc5970b42318a02bc0312292170414480a109de152467d8145048500c601882530d62015c10084f51f85015e01885c1197a069c32a82b080633ec40188215009f1704027403183ba00442e08f150e1a0bfc3bd84f509ee0f74162821b0b4201740bd83a4802300c400882190efd00460089149006201642e08057015243d407e82f680af00c44664011a29217040088f4d0da21b4c17980e50251004678a8fc3079600c42e083cd0fe6452436b80e51e7605e4297801121ea023c86f80590d8e015c113875480af45246318cd4806300c42e090df00b202e405680b700ae4524274851902ee13bc0bf827280af02dc2e080590422488c13940318b82437c02c865b0362015c018865d0b56051c05b84e9011213d427884a31f3a065c8a486d3004200541fa80d507ee44a490e91af02ae09ec0198be8828f015c32e814680af1abc02b418b9bfa37e423b8c9280af17042a485ab0dba06c40c5824f0796016486f805708aa00440b9808f1019089e8eb84a480af015c45f41478b8201640d880310b56129401181971ee602a40a382270f7900c634c855100621b420d8c5c1231616bc0d8854f0cba0a8627a84a4849f3d340bb831081fb093c07e402b9cc6399c6aa802b19850a6e2b98fc6852f173c80c41cd836a05420bfd23902fe04a634c8128819303240e68e8908fa3362102c65904090a563b183ba851f07cc80586c1076a45543ed41e782a203e40f34267804a0064133420184020a262e080a105fe1b42140c2e51f1109ee615861d089d09c61d4912884db17c485c426b8d4a35c47d486ce84ab083c794424d8002295a102c2590059037610280dc849705f410f4239820a07c43c6422b8aca44da112c1d5043e01a41ee42178b22007a087c55f08990206040803d821e00f2109c2111f0507be0f788ae841f09040aa420582a6275412a81f1161105b601980750d6a01d413e82050c6a05b42a08567024a1bec65c866715d1080e1208202840b1a743be816d0acd080e01f8eb683a3074423a8483191500ae0158fe483d70e9c83841d583ba077c3f041d19be611f464441cd890a11e466b41cb8c820af2069c69101a5071e3b38cd4837b3fbc3f141678386059c0e041b5802a20720d0cfef183106560558faa8313008400a82668307152c886858109e6177208cc11907f9059e0ec922082bf1e5c16c41558cb200b209ac9ed02162e6208cc6ff07f5043e6028bf9057e354a086c14f03be4512083c1250dde159a057c0af0c0d040e6b5860c81c3396c3258c3c815f02bc3dc40c381862f442b08b54819b011c133406f84fa0e2c3fc851d00de1e5a057c79b1cb5024e0c286b103290236048823880df05346e3404d8122095c037843b024a013203ec24d04ae22443cb40758012001600080330009015e34c85be80ab1abc2a08212800b015432e810700aa19740024053878619bc25b8c090a4a1b3a002c0550caa02bc007805500ea382c00286af11721b42002c055001e02bc7058005041a07fc03a86030dae014c10b84f50119014e03a800f000a083436b8055015e382c78580e107ea0f2c10481ff07d2180c35782cf117e015c0298eb680af054407c813480a7015c7258e5700fa3a046cf8e8305ba)) (q (ReplayFast.packedGroup 6 0xde01b85890d5e1614003831b005608340ff828100ee0fe401c8298806f196c32e86af0b0a1504118823b1f32159c18d80990055008600380210b122edc32e80fe805716241ff84030182197432d86af000216140038541221e0ffc04688010ace045401b8cf70dae00a605c8054804316242c185850cba01bc00385410d5e00a40158021002e000400a833f01d600ec2a08041008a159a020c54106363a4416c403b99621abc0758019002e012402380410076196c16c8601063e0714140402b80420054014865d07d2160c3578585000e0adc3bb8799078605942e885db20d2176418d84b30176066432b910f017a036c29a80c304ee007c2b7802b009206e2010c0290cba0fa42c186af0b0a001c2a082b70636012c88787990786038c66f8683043a46cc2e890690b7202f432d801f00c200847678511067a029c0a880670816195c06182770057186c064802b05c20c243a587610772073c0e98d78805700ac73440678ade179a010c6af03320eac011802123260712030c6db01460ec2025c0070b0a0004357865d00961504075865b1002160c04786570ace14d48cd853b0371012e014865d0b061abc0008585000e15043bb8f3902b6195c29a804b132a46cc32d801f1002159c8cd853b0a61012e06185350806473c6de80610096348a014c583000e00a2030c535018637a201bd139101d00a610f810f006a307a006c009176d001e2c28589001a196c2c380070d6e15040148037022606dc7de85670712098432b8066806f00a4006865b000e1adc2a081b700c21adc003800d006e01f41488fbd0e7219742c1806f8cae14d201bc0290b12003432d80070d6e15048748113036e105c2c185670cba00dc0b88fef016100de030800d0cb6150435b80070b1208c401481b721d233bc2b38113082e22ec2c3806f006e195c0fd406f87be440c11f828714fa02a405681bf06f20a6c89683d3035e019e06b8b5280c300a42c4800d0cb6001c35b854121d206dc000920d0acd00de6f68cd11cf639fc0378e748053003412b865d0a82001c69d86b7001a196c22585670f5215040038d3b01e204ec38d8bb8801b16242c28541001a159c01b802904fa0e243fd40378052196c2c38007001a160c2a0865d0cae34ec2b381470896011413e823302ce087c005803501863092014c65d001a196c00386b70a8243a40ba8566801b196c2c380070d6e150432e865721d202240068237005207ec30084110b0614d400f8093051609ba014c27d001b197432b865b0a82001c0068d3b0b0614d476c8089005218dc7e5915f0e7100a632e86570cb615040038d3b0b0614d476c80890d6e47240dc803b00ee440c415831d00520f4c12d400d8cba195c00685830a6a196c00f800721d21adc0448001241a04942a087f904be250c0c3826f07a60f641498028801b196c00390e90d6e161c32e865701120004906812503f604041ac8541006e019c12f829905b20184791807701be160c11d81bf19de09c45a98bf7001a0e043608505026e03d2033c65b000e43a432e86570112000490681250ff20a4c2c1894300cd0226003865d21d214ec3c48bb880df031c20440678a6a06e2003c65b0b0e1614003404b834a27b2003c5890cae02240338125000e02ac03b80b90096160c19a853d0cba2b2c3c48738800f001c0448067024a0cdc19c8027013603540258583066a197406580a9011606fc0cf86570f1214d4073829100de007c06bc1fb0125032e0448067024a0cd419b8339004e032c56540d5866a0a3414182d1061e0c740df80cb01aa07841bb409b80ce022409283370672009c35b854101ae0c3c18e80cb0135035e19a80d72206047c03b40d785320d9c14f408980ce0cd45b9865d0111019e025833500cd012e19c804b066e16f419a809b1d4a2ba2025c007066a1974024804b008a161c0e1808980162b9a003c337066a1adc00385830b12035c044804b008a06b44ca82d90f3e0fdc9104089800e161c2c485850b060224020849a8113035c19a80070b12160c35b854118ca011c092821f0d06178401440078b060cdc04485890d6e2234003836506ce195c19c8027071620e406bc33515d1001e04486570b123fbc19a8541000e2ba419c83370d3e1adc36686d10cf20dd405b4007866e02242c4821f0cba3fbc19c83350d3e077c27180d70ba2129c003856f04d1035e19b8335011216247f781df12b6161432b865d215a0ce401385dd01ae1cfc0b0876508261e4206bc3370672009c20a83a481130e248dc83370672009c19a832d0a82162406b850d033a04ac7668089082a03947848ce081af0c6c19b8589041a16140ff838923720ce401383350d3e1adc2a083fb06ea0dbc1e280cb017644e423481830aca097c0e040b18fc606e2044c14f06e20da408c4035816200d2036c0d7011216440aa86590c3201b45db4089800216442c280890792164c0a540898b0a02242c8800104c2052e120865b0932052c034821f025e053448690351825053601f8f5b0c75052e6d78ae68113022434f86b102960dea044c0d70112117c88686b10cb210fc36840d782e6055c06b843d085a14743588503029a15341c0822f04f20b3a06bc0d70cb61ac421e842d0a3a17ec351815704ea08d40c686d481af035c0ab865305ea1ac4155883882e7035c0ab86530d62) (ReplayFast.packedGroup 6 0x10457e8499174601345cf8595128a07bc182865b14290136026800c808327340068041000229a40588a47000601342858a630cb602844fa4041939a00340018077010a16544a4400d8162010400640518a16220a020c0411fc62eda020cbb900be001c5dc86b107a602c401f804116062e8c14789ce8083000c08687db0f5a02c40208a01142a025c4be404180061ac408687db0f5a1f64371803f00a2010457e4051800604343ee876f0fb21b8c01f83591d5a3e9c1db8e951eba136c28782eb03920eec44b8050816302bc6d98bb6815f00145dc40299772017c00483d321f23be40148ee105e902a61ac80088147058c030871281330594837405b815e028c0548939013226fc058805b16f902c602f8b8d0d5e0e7c3bb8ac081332e1402f8b8d0002295c357909f0ea619143f28098815f017c2c68b8c8153017c5c6839115820f4c19a8cbd0ae640ea051c05f0b2a2e32042d09f222e0522022c01b010a0114322801f0852000424c805f13da04d42ae879d0eb628a2022c01b0146011402f86af073a1ddc57340458002126402f80a3026a27b45e68471010a006c4b7806103e21c4c0ae816317ae091c1228249145e2a14550823902721f3c05f84230089028e322801a810b006c0008085025e3d6c02f8b99073e305200dc0010932006c57c8b850d5e02147ad80131279021602f85951731006e00d80010932017c4f68085014602a43e7842b0caa2dda054c6030b26326a051c05f13da2f3459081f30002126409a841880371abc05180010932275c4d4801b2052238a051c0010932042c051801f08521f3a051d10b049600042d19035025e304a042c0010932017c0428bcd164227b40f9868904c62eda042c0010932028c3ac879b010a155a051c001093201bc00f80a30b463d62051c001109502162ca8f5880bf000401980a9010a0244054805f0076028c08687d30f6600cc85789830cba26e2054c0911386001405480a3021a1f743b78af9170a07cc1f683b510822dfa02fc0910002017c051810d0fba1dbc04880a9000a194c0578b8515f22e5c4e181f3076e081450840af8ca6024405889eb0002024405880f32152238c051838f021a1f4c3a980910002101c05740b180660004042c085093102be51f90810689024605180af040a0242057c091015e22540588ba716fe00fc31240b18cba0242020c50b008102be32e803f0c7e2b62048c0a900d20244055c9ff00762b62048c0a900d202440008a3e8123196404840a98152004456540a99dba028e002800881430c1409e409d8052011a033c645000a0f0c4208bb6800b001432d80670cb20012033c067013a2b2a033c005005a019c03486af07861b3c604809d0141019e35783c30d9e302404e80670143028444f400584c200145d3809d8ba207e404e90df000a2b6204ec1b303f2473475286590d5e00040ac82a0813721040d183a706c1022e06884d90115026657d910b01320e4402d8af4813302642c68b848133177c0008595123a2e144d18a4502a6483c0f8841881273d8c5434091807e0274016408f8392136c06783bb00a31d8c04540478d5e1e6444f83c303f201a425985db033232fc0234045808a0142046c0450e09022e0228702811332140c0896e80db285c532405580da161c2c680548107480487640558b2a015203ec1e303ca1f8203cc5372172236a02acbb90d4a015203bc58d177200042ca894b14d21a945d1806d1606006c2c38b8080db19145dc404d80da0132037c429015d01b62c38b7f000610a4070404d8b2a000453480030b0e2e04214807f1295000e5dc8003009a01ba02ac00109322e845808b7f00362522026c055009a194c1308005174d015602a804c80cf0f0c109405584c200145d4865900cd013656580550cba013202ac04d000201dc32a8ba900aa01b203bc653176901360268079005a00241e9807721f1019e01682410002019a03cc009174e0004533803f0c6501b65348a1b1e962ea2026c01f009a002401f865717522d7441a802917010136004804d00d9019e0198f2914d1000e033806f040a000a026cedd0011000e5dc806700de2e9c00f81f5159601d4324865d00f218ec8918101083e000c3248b5b106a2dfa001c2f50552013400140798c92020a033c06700df085c5db40679772019c56581f514321164037866100f22bfc1828009007e421a03cc155001201de17a82f91ff901be00483d321f1019e0fa8217003e01bc0338bb680df2ee40378bab177201dc03c8947073a1ddc5644079a15216145be40778d5e2ee2037c06f000a2eda037c3890d621ddc56786490189019e1078dae80c304245fd4055807e01d2029c16f1e8a03e42b6404b8906007a024c16f01ed011e0cd8199002a0182022c00100f1010634287c10bc500ee00080b2806f161c01b802917ed00de01480070cb6002401ac00517bd00ae087821f1bda00d400783da8053161c010c6af000e0084004865d005200ac2e88c091e7100ae010865d0052002c12c8007004201d45d34029800e0084004865d0d5e15042c480ff005200dc18d80150032041c048808d02be0eac0294029800e0084004865b0cae19742c480ff0b0a0b4c0158589001207b410681ff00ea160c01986c10fb21b8c00f80090d5e0a0433083f90356079c01486e90b6a3bec5e081690d09))) (q (q (ReplayFast.packedGroup 6 0x465b917d082a00bc00d4005806600141768009001e01a400086531da204c41d680351f761dd434a86cb06523a92002c653004a005c2948039001e00cc0348009007e1a5432a866d013e00f4015807100e6036c00f8f9908de443c00286c505220152002c005001500ae073813f00ce092a002c00500e201cc06d801f221e1904015403d807a38ec30b403f8a520c9c167803d8d9a1b441eb86168073003c03486b107a632f487c83d100b100ce004800f0cae00cc358865307a60cd465e83af00d20f4442080348067195c01980091d561abc01c80110676194c007806900121a3401b83b30d9a169c01a40338dca00ca01bc3d7016a3bac0f28708806700cc35785288067195c019851b001e147c00380d300f202b432986a50d8a00040048003006e0a640c485951fc6026201bc46f08a2105c04d403583323ac407d8ee88067003c28d851f01be185c85c8f88803712d400d402f807a0af44708641120900861ed80dd039603b2006c00d0005006e01e82cd1415004611b8038801b001c32a8ea50d4a00040ac81108013001c00486ad21a50026329865700221d7c041866700121c8417d8806801315f433380110d2a1954876800f2172036405e875f0036038c0ca800d01061a041b5828502820f740348007074215cc2b78009187e03b463e8c8304523202004c6550cce004434a90ed001e42e406c80bd01c6007c0008681001203b407e8829004211f408d88fa8043378c6e782291bc1002600f861b0d020af423e8021005e187c040806309321bc412387a1001100be7048d0d05763832010c587025d003633380110d2a19543af808321da003c00090b70042038c00d829f053a08b406685730019008634a872105f645dc848401b832a1372008c08314ee1dd2007c58d000d00160028bdc801b0014044400b800a2fa2004c0050ca1001e0028bf7000a0024590800b15ce011c32d8006801700140054007800a002c0028bdd00122c840038045013a2b9a004c00500122f34005c011176d0026002800713da000424c8009173228a43ac8723026a0fa40f9800b145e35345bb865500a1002e002800700120fa42ef801b0cb62f72004c0050b062f3401080050002126400389ed145e00240028a2f000e27b40f9800109320fa43298bf300a20edc082876d0cb225bc3d6809116ed00260028bdd048e357c5db87570eb2150c3d287230f5a183420f904902020dca003c00515ce3184002c007005e002c32c80050b120022002c007000a00dc10f800f07b6003401f8c26805f00cc329802f001900ce0208005001e000c01a8b13001e00cc5ed4035801e00d45124033801200342c2801f001e1ed401988a9002222f2017c10d0fa61d4c120803500120004007800306861b843588a7a805b174400140078082000c006800f000e225456c4007808200b2002c005000e05541208001005d001e0068007000a0004006803f012500de2c18008806b0034003c007001100b60078bde8013002432c802c80670d6401f810d0fb21f74371876f1f4e3ab41db8e9505d6023a016c009005a09046d780328013017c0078b8f212e00cc084805f009a003c080803700120174412803480bb003c02f8bac809b003c4b2403780be0004007804c8067017c043402f80663ca4543400f805e00dc007402f80ea017c02e808b005e2de202ec08b00ba023419a80030836439a046c05f158d017602e808b8cba003a037c5ab0005003e00786030155003e08e800e809b3ecc53d40098b120024007805f000229ec004805f001e3eca004c209001201bc045804d052e000a026c207009a022e1058ad480df07b410585890412022c08687dd0ede1f6c3d6803f00be17ac3c184d900de22f458b83f107da034417081d7011a1e8c2dd406f807e164c037801e81172be45c2803f0f0604343ed87ad0bd61f743b7835900be0fb41f882e103ae224c14a808a80ab01540768084812316742bf801e80db116c00140558122015423f84731a5e387415f8e6480ab015403684791a560afc70b40918122025c23a8e5f1c2a0afc69440979cd2387c15f8d30812334b473182bf1c3102160428dfb1bfe11d46fa4085810a37e423c8df2810b11fc2398dfc80ef08cc14c80e904b901b670982bf1a4d015673084791cb9014624c8bf3145e10d4590404d83d208f2006c00d008300040198255093100ee0088002801b0034004403580be2b72006c0050069000e02a80410ca62e9c0018bb7001a191c02080010d7a1f4c3d9919f00761954527403b801a000c5db86470082195c319400d801a01045dc8bb70122195c0008003009a00ec0208bb90ca62a5c5d2875f07a62b22026c64d02da01b47948a6480772edc01d80a8808301345db800d00822ee2026cbb503ea013450c8bb708b22e9a026cbb5009a2edc01d8009021a1f743b787d30e862c0450c8acb1d2a3aa419a9066809b083c5db4041806e024201dc0af176d0036006803b176d00a6214801e801b00a42c1800c80771634006c055001900a602f8bb8801b2edc058804d001a00a4020899d1592429c01d8abd000e27f2006c653001901360008a66808302c4054800f152d00360068acd001a02c455280010082003451c4041808200344ce81f30006142c0288acf0bd61e9c3a98595213e2522020cad5001b02c400089cd001a) (ReplayFast.packedGroup 5 0x382c01591dd067e017c32e8fa100160764377400b808a3b1401b800d088e06d4000802b23ba0cfc02f8fa1001605f4031808100a201c432a80771f9603bc67e80a48017017c2b486a3002a2ba2001c045008205f4001806f03be15bc035873880070114020817d0006020c32a808a80070114020817d0016005c0ec806b008a1ce42b5802b00be000c0388ae8802f019c00b400b808a00ac0128023003205ac0054017a11a00d200ac0450d3e1a740be8067011200ac02f8087010a05140e286290465003602080450cb600ac329817d00ae005401d801700ca00e40068069200a196401b856f0ad20fcc39c8ed504c90056007804502fa00e40448067008a00dc32d85f70ca6017c0348fad0cf615ac2358635050a00748418015110d004e00989c880c7076c01b81cc808b018c022408d805201fa03ec013138100e601c824a800f01f4003408b807206f2044c0391119021e01c812d000d005e01c8017000d015e01c8056810b00e41358006810700e40d0400d8072003400340818072488203cc039012901d601c83da80e700e44844071807237aa032c065000d01be01c854480d700e44ad406780723fba031c6a9000d017e353800680bb1a94003405b80722c4a02cc03915f1015601c897680a300e4111404d8072087a023c039123501163628006808700e458b40418b22001a01fc9bf0027004c49e803d8b2a001a009c0130022004c01e800f0072001c5c28af900021644017813d20420c143d38753213e196c4f9403d8072001c57c803d007e427c00887530ca61aa45ce858d0fca2e1201fc007007e194c2ca8938807f001c2ca893e807b0934329800114b9004e009800f170900ae1c88006802700e4003801315f207cc2c88039007a177c10f802b184d00f600380390d02177c1d085a3005e307c08b8c348027000401c80070d522be401e8b9d14ba16541f78013127d00f600380390d522be40f985df000a1b142ca824b025e23ac609401f803e008200dc01b0d4500e66d98006806700cc09440218212028a001c021000500de2c38006806b006c037401f8902007a019c485003d00be285801e8057192c00f40038b5a000a013c5b3000500860c880028037152400140178b1a049a008c05b171d003644682248017050c05b4005800a0034004cfe3000d001632b86af0066001419d82ed001200e43508011001e01a432a8067006e001c362824b0016010c00b868f0d9a1dd42ea8002802f048c34a400b8066001c36286f905220a4c00780690e66001419d82ed006e0cf4033824b0b2a195432980090c2e01ac0398027014e007c010800b010a161c249400b803e)) (q (ReplayFast.packedGroup 4 0xdc005807d093223843e54011801e001400980090006126401480110f9e00dc4eb803d1eb20064471401189321f3c01b849913ae00f40398f59025e3522004c05b0012126401b803d00f20042004c00d000a002402d834715d1004601b8059002a1f2a004c041001e003401b805b00b200a4004803700b2126401e807f008d002601b805b00b200a424c86570012338c081824700a90026004848c8017002c0208499002200dc0998d47001a001432b8a128023002c0208133093200a4090800d000a00f4008865711fd00460058041011a1262005c041001600340028017007a2592005c037002e004424c800d000a005c0848043001e2f3c3e580610f4e002a00cc1f70aba1c5c3ca8032802f194c006c03d0019004e01b8012801b00244b88001093200dc006810900122e6a006c001093200dc006909b00b1003601b8009001a0d143ac87ad173a003c5c29021008200ba006c0310689002e0fb801f20410026020800780da001c004805d001a002c34e853b005a1602005c05d0035001e350869f000e00b402e900500161602003c6a10ade001c013856f0ac6104c2554007a00a002402e83a7000e01c200ac037008200a402c400d80920112005c0530089000e022817d0006003c0264003801e011401b8041001a000c0da8001088e) (ReplayFast.packedGroup 2 0x10400080170932001c0068005000600f40278964800700340018005084a2ba2003c007006e2e6a001c03d006e004c008800f13a6002c4ef80030012126401f890511be04bc03a80211a92012c00c4013806e004401f807b0931004600680370016004403e8029007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28902 : (runProg 6 (evenMask 217) (s28902,get4 s28902 0) p28902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h69 h84 h107 h108 h116 h117 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s28902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4018 u45 45),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,(R Z5239 u45 45),Z788,Z788⟩,⟨(R Z1657 u128 128),(R u61 Z6011 61),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2556 u117 117),(R Z7486 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z247,(R (R Z4539 u53 53) u117 117),Z247,Z247⟩,⟨Z969,(R Z5411 u63 63),Z969,Z969⟩,⟨Z1831,Z6781,Z1831,Z1831⟩,⟨Z2878,(R (R Z7761 u28 28) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z440,(R Z4785 u29 29),Z440,Z440⟩,⟨Z1182,(R (R (R Z5628 u45 45) u53 53) u117 117),Z1182,Z1182⟩,⟨Z2036,Z6903,Z2036,Z2036⟩,Z3386⟩,⟨⟨Z593,Z4932,Z593,Z593⟩,⟨Z1393,(R Z5765 u45 45),Z1393,Z1393⟩,⟨(R u107 Z2241 107),Z7199,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,(R (R Z5294 u53 53) u117 117),Z808,Z808⟩,⟨Z1717,(R u61 Z6319 61),Z1717,Z1717⟩,⟨Z2632,Z7577,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4634 u45 45) u53 53) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,(R (R Z5504 u53 53) u117 117),Z1023,Z1023⟩,⟨Z1902,Z6807,Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z7830 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z482,Z4833,Z482,Z482⟩,⟨Z1224,(R (R Z5648 u53 53) u117 117),Z1224,Z1224⟩,⟨Z2064,(R Z6993 u28 28),Z2064,Z2064⟩,Z3455⟩,⟨⟨Z652,(R (R (R Z4975 u29 29) u53 53) u117 117),Z652,Z652⟩,⟨(R u84 Z1440 84),(R (R (R Z5819 u45 45) u53 53) u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2286 108),(R Z7256 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4342,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,(R Z5337 u29 29),Z864,Z864⟩,⟨Z1756,Z6718,Z1756,Z1756⟩,⟨Z2669,Z7624,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z336 7),(R Z4691 u63 63),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5545 u29 29),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u118 Z1953 118),Z6833,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z518 u43 43),Z4866,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1288,Z5695,Z1288,Z1288⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7072 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3521⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5016,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1582,Z5840,Z1582,Z1582⟩,⟨Z2430,(R (R Z7360 u28 28) u116 116),Z2430,Z2430⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R (R Z4455 u53 53) u117 117),Z141,Z141⟩,⟨Z907,(R Z5381 u63 63),Z907,Z907⟩,⟨Z1794,Z6742,Z1794,Z1794⟩,⟨Z2825,(R Z7710 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4746,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R Z5578 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z6858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3333⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4891,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5734 u53 53) u117 117),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u108 Z2166 108),Z7146,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3606⟩,⟨⟨(R u71 Z742 71),(R (R Z5043 u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1602,Z5860,Z1602,Z1602⟩,⟨Z2463,Z7427,Z2463,Z2463⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4034 u53 53) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z796,(R Z5257 u63 63),Z796,Z796⟩,⟨(R u1 Z1672 1),(R u61 Z6047 61),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z7505,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z270,Z4566,Z270,Z270⟩,⟨(R u84 Z1001 84),(R Z5416 u63 63),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z1846 108),Z6785,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7777,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4795 u53 53) u117 117),Z456,Z456⟩,⟨(R Z1203 u20 20),Z5633,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2044,(R Z6915 u116 116),Z2044,Z2044⟩,Z3424⟩,⟨⟨Z628,Z4941,Z628,Z628⟩,⟨(R u84 Z1425 84),(R (R Z5775 u53 53) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7205 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4274,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R (R Z5303 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,(R u61 (R Z6363 u28 28) 61),Z1726,Z1726⟩,⟨Z2652,(R Z7589 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),Z4649,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1054,(R Z5516 u29 29),Z1054,Z1054⟩,⟨(R (R Z1922 u69 69) u117 117),Z6811,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z486,(R (R Z4845 u53 53) u117 117),Z486,Z486⟩,⟨Z1228,(R (R Z5659 u53 53) u117 117),Z1228,Z1228⟩,⟨Z2071,Z7011,Z2071,Z2071⟩,Z3470⟩,⟨⟨Z663,(R (R Z4987 u53 53) u117 117),Z663,Z663⟩,⟨Z1487,(R Z5825 u45 45),Z1487,Z1487⟩,⟨Z2339,(R Z7270 u116 116),Z2339,Z2339⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4358,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z884,Z5347,Z884,Z884⟩,⟨Z1760,Z6723,Z1760,Z1760⟩,⟨Z2677,(R Z7643 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4709 u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u118 Z1106 118),(R (R Z5560 u29 29) u45 45),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u118 Z1960 118),(R Z6840 u28 28),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3256⟩,⟨⟨(R u107 Z526 107),(R (R (R Z4879 u45 45) u53 53) u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5699,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7080 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3534⟩,⟨⟨(R u7 Z713 7),(R Z5020 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1586,(R Z5846 u63 63),Z1586,Z1586⟩,⟨(R u107 Z2434 107),(R Z7381 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3829⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4482 u45 45),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z917,(R Z5394 u45 45),Z917,Z917⟩,⟨(R u107 Z1802 107),Z6749,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2857,(R Z7725 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z389 1),(R Z4750 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6864,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3351⟩,⟨⟨(R u108 Z576 108),Z4895,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1370,Z5740,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7155,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3615⟩,⟨⟨(R u71 Z749 71),Z5048,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R (R Z5864 u53 53) u117 117),Z1606,Z1606⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7448 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4046 u63 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z800,(R (R Z5273 u53 53) u117 117),Z800,Z800⟩,⟨(R u65 Z1695 65),(R (R u61 Z6095 61) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u118 Z2592 118),(R Z7522 u28 28),(R u118 Z2592 118),(R u118 Z2592 118)⟩⟩,⟨⟨Z290,Z4582,Z290,Z290⟩,⟨(R u84 Z1010 84),(R (R Z5450 u53 53) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z1855 108),Z6790,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2914,Z7800,Z2914,Z2914⟩⟩,⟨⟨Z469,(R (R Z4809 u53 53) u117 117),Z469,Z469⟩,⟨Z1210,Z5638,Z1210,Z1210⟩,⟨Z2052,Z6960,Z2052,Z2052⟩,Z3430⟩,⟨⟨Z635,(R (R Z4948 u53 53) u117 117),Z635,Z635⟩,⟨(R u84 Z1429 84),(R (R Z5779 u53 53) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z7227,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4293,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5309 u53 53) u63 63) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R u61 Z6515 61),Z1744,Z1744⟩,⟨Z2659,(R (R Z7595 u28 28) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),Z4666,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5529 u29 29),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1928,(R Z6816 u116 116),Z1928,Z1928⟩,(R u121 Z3057 121)⟩,⟨⟨Z490,Z4853,Z490,Z490⟩,⟨(R u121 Z1270 121),(R (R (R Z5683 u45 45) u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2075,(R Z7029 u116 116),Z2075,Z2075⟩,Z3489⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5001 u63 63),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5829 u45 45),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7285 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4402 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z5369 u53 53) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1764,Z6728,Z1764,Z1764⟩,⟨(R Z2688 u20 20),(R Z7690 u28 28),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4718 u53 53) u63 63) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,(R (R (R Z5565 u29 29) u45 45) u63 63),Z1114,Z1114⟩,⟨(R u118 Z1969 118),(R (R Z6846 u28 28) u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z540,Z4883,Z540,Z540⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5703 u53 53) u117 117),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u121 Z2128 121),(R Z7097 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3550⟩,⟨⟨(R u7 Z720 7),(R (R Z5035 u45 45) u63 63),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,Z5850,Z1591,Z1591⟩,⟨(R u107 Z2439 107),Z7406,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3858⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4498 u53 53) u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z940 u20 20),(R (R Z5399 u53 53) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1818,Z6757,Z1818,Z1818⟩,⟨Z2868,(R Z7741 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z418 65),Z4773,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R Z5597 u63 63),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6869,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3357⟩,⟨⟨Z583,(R (R (R Z4900 u53 53) u63 63) u117 117),Z583,Z583⟩,⟨Z1379,Z5744,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7170 u116 116),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3620⟩,⟨⟨Z771,Z5197,Z771,Z771⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5868 u63 63),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z7459 u116 116),Z2489,Z2489⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,(R (R (R Z5288 u45 45) u53 53) u117 117),Z804,Z804⟩,⟨(R u65 Z1703 65),(R u61 Z6215 61),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7547,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4622 u45 45),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5484 u45 45) u53 53) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1871,(R Z6796 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R Z7815 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z477,(R (R (R Z4822 u29 29) u53 53) u117 117),Z477,Z477⟩,⟨Z1217,(R (R Z5643 u53 53) u117 117),Z1217,Z1217⟩,⟨Z2058,(R Z6980 u116 116),Z2058,Z2058⟩,Z3441⟩,⟨⟨(R Z647 u69 69),(R (R Z4962 u53 53) u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z1434 84),(R (R Z5784 u53 53) u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2280 108),(R Z7250 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4306,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R (R Z5332 u29 29) u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,(R u61 Z6611 61),Z1752,Z1752⟩,⟨(R Z2663 u116 116),Z7609,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4679 u53 53) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1077,(R Z5535 u29 29),Z1077,Z1077⟩,⟨(R (R Z1948 u46 46) u54 54),Z6823,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3071⟩,⟨⟨Z496,Z4862,Z496,Z496⟩,⟨(R u121 Z1277 121),Z5691,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2079,Z7048,Z2079,Z2079⟩,Z3505⟩,⟨⟨Z689,(R (R Z5008 u53 53) u117 117),Z689,Z689⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7322 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4430,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),Z5377,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1790 u43 43),(R Z6738 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u118 Z2815 118) 126),(R Z7696 u28 28),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4734,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5573 u29 29) u53 53) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z6851,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3319⟩,⟨⟨Z551,Z4887,Z551,Z551⟩,⟨Z1341,(R Z5716 u63 63),Z1341,Z1341⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),(R Z7129 u28 28),(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,Z3569⟩,⟨⟨(R u71 Z733 71),Z5039,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1597,(R Z5856 u63 63),Z1597,Z1597⟩,⟨(R u107 Z2444 107),Z7416,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4510 u63 63),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),Z5405,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1824,Z6773,Z1824,Z1824⟩,⟨(R Z2874 u117 117),(R Z7751 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4779,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R (R Z5613 u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z6881 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375⟩,⟨⟨(R u108 Z588 108),Z4926,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1389,(R (R (R Z5749 u53 53) u63 63) u117 117),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7183,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3647⟩,⟨⟨Z779,(R Z5207 u63 63),Z779,Z779⟩,⟨Z1649,(R Z5872 u63 63),Z1649,Z1649⟩,⟨(R u121 Z2541 121),(R Z7466 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4022,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z790,Z5240,Z790,Z790⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R u61 Z6023 61) u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2560,(R Z7488 u116 116),Z2560,Z2560⟩⟩,⟨⟨Z267,Z4542,Z267,Z267⟩,⟨(R u84 Z997 84),(R (R Z5412 u53 53) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1834,Z6782,Z1834,Z1834⟩,⟨Z2888,(R (R Z7766 u28 28) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z450,Z4788,Z450,Z450⟩,⟨Z1191,(R Z5629 u45 45),Z1191,Z1191⟩,⟨Z2038,Z6905,Z2038,Z2038⟩,Z3388⟩,⟨⟨Z599,(R (R Z4933 u53 53) u117 117),Z599,Z599⟩,⟨Z1421,Z5768,Z1421,Z1421⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7200 u116 116),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4239 u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,Z5298,Z809,Z809⟩,⟨Z1720,(R u61 Z6323 61),Z1720,Z1720⟩,⟨(R (R Z2634 u49 49) u59 59),Z7581,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4635 u45 45) u53 53) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1044 u29 29),(R (R (R Z5505 u53 53) u63 63) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1908,(R Z6808 u28 28),Z1908,Z1908⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7835 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z483,(R (R Z4834 u53 53) u117 117),Z483,Z483⟩,⟨(R u84 Z1225 84),(R (R (R Z5649 u53 53) u63 63) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2067,(R Z6996 u28 28),Z2067,Z2067⟩,Z3456⟩,⟨⟨Z653,Z4981,Z653,Z653⟩,⟨Z1443,(R Z5820 u45 45),Z1443,Z1443⟩,⟨(R u108 Z2288 108),Z7265,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4346,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z869,(R (R Z5339 u29 29) u63 63),Z869,Z869⟩,⟨Z1757,Z6719,Z1757,Z1757⟩,⟨Z2671,(R Z7625 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4695 u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5547 u29 29) u53 53) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1954,Z6834,Z1954,Z1954⟩,(R u108 Z3107 108)⟩,⟨⟨(R Z519 u43 43),(R Z4867 u63 63),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5696,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z7075,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3528⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5017 u53 53) u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1583,(R Z5842 u63 63),Z1583,Z1583⟩,⟨Z2431,Z7370,Z2431,Z2431⟩,Z3825⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4466 u63 63),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z908,(R Z5391 u45 45),Z908,Z908⟩,⟨(R u107 Z1796 107),Z6743,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2832,Z7713,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4747 u53 53) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),(R (R Z5580 u29 29) u63 63),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z6860,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3335⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4892,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5736,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2171,Z7147,Z2171,Z2171⟩,Z3609⟩,⟨⟨(R u71 Z745 71),Z5044,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1603,(R Z5861 u63 63),Z1603,Z1603⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7437,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4035 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z797,(R (R Z5264 u53 53) u117 117),Z797,Z797⟩,⟨(R u65 Z1689 65),(R u61 (R Z6063 u28 28) 61),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2584 u49 49) u58 58),(R Z7510 u116 116),(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩⟩,⟨⟨Z287,Z4570,Z287,Z287⟩,⟨(R u84 Z1004 84),(R Z5417 u63 63),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1848,Z6786,Z1848,Z1848⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7780 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z459,Z4796,Z459,Z459⟩,⟨(R Z1205 u20 20),(R (R Z5634 u53 53) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2047,Z6941,Z2047,Z2047⟩,Z3425⟩,⟨⟨Z629,(R Z4944 u45 45),Z629,Z629⟩,⟨Z1426,Z5776,Z1426,Z1426⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7217 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4282 u45 45),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z5306 u63 63),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R u61 (R Z6411 u28 28) 61),Z1729,Z1729⟩,⟨Z2655,(R Z7590 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),Z4650,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,(R (R (R Z5517 u29 29) u53 53) u117 117),Z1060,Z1060⟩,⟨(R (R Z1923 u69 69) u117 117),Z6812,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z3048 121)⟩,⟨⟨Z487,(R Z4848 u63 63),Z487,Z487⟩,⟨Z1232,Z5661,Z1232,Z1232⟩,⟨Z2072,(R Z7014 u116 116),Z2072,Z2072⟩,Z3471⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4989,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1490,(R Z5826 u45 45),Z1490,Z1490⟩,⟨(R (R Z2342 u110 110) u125 125),Z7273,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z888 u20 20),(R (R Z5348 u53 53) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1761,Z6724,Z1761,Z1761⟩,⟨Z2678,(R (R Z7650 u28 28) u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4710 u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),Z1108,Z1108⟩,⟨(R u118 Z1962 118),(R Z6841 u28 28),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3257⟩,⟨⟨(R u107 Z529 107),(R Z4880 u45 45),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1317,Z5700,Z1317,Z1317⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7083,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3545⟩,⟨⟨(R u7 Z714 7),(R Z5029 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1588,(R (R Z5847 u53 53) u117 117),Z1588,Z1588⟩,⟨Z2435,Z7398,Z2435,Z2435⟩,Z3830⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4486,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z928,(R Z5395 u45 45),Z928,Z928⟩,⟨(R u107 Z1805 107),Z6751,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2858,(R Z7733 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z392 1),Z4768,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R (R Z5586 u29 29) u63 63),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z6866,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3352⟩,⟨⟨Z578,(R Z4897 u63 63),Z578,Z578⟩,⟨Z1372,Z5741,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7156 u116 116),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3616⟩,⟨⟨(R u71 Z751 71),(R (R Z5051 u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5865 u53 53) u63 63) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7450 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z801,(R Z5276 u63 63),Z801,Z801⟩,⟨(R u65 Z1698 65),(R u61 Z6111 61),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u118 Z2593 118),Z7539,(R u118 Z2593 118),(R u118 Z2593 118)⟩⟩,⟨⟨Z291,(R Z4585 u63 63),Z291,Z291⟩,⟨(R u84 Z1013 84),(R (R Z5460 u53 53) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1859 108),(R Z6791 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u118 Z2920 118),(R Z7801 u116 116),(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨Z472,(R Z4816 u29 29),Z472,Z472⟩,⟨Z1212,(R (R Z5639 u53 53) u117 117),Z1212,Z1212⟩,⟨Z2053,(R Z6961 u28 28),Z2053,Z2053⟩,Z3433⟩,⟨⟨Z641,Z4949,Z641,Z641⟩,⟨(R u84 Z1431 84),Z5780,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z7228 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4294,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z5311 u63 63),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R u61 (R Z6539 u28 28) 61),Z1746,Z1746⟩,⟨(R Z2660 u116 116),(R Z7596 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4670 u63 63),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5530 u29 29),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1931,Z6818,Z1931,Z1931⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z491,(R (R Z4855 u53 53) u117 117),Z491,Z491⟩,⟨(R u121 Z1271 121),(R Z5684 u45 45),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2076,Z7040,Z2076,Z2076⟩,Z3498⟩,⟨⟨Z679,Z5002,Z679,Z679⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5831 u45 45) u63 63),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R Z7290 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4407 u29 29) u53 53) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z5370,Z899,Z899⟩,⟨(R Z1787 u43 43),(R Z6729 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 (R u118 Z2809 118) 126),(R Z7692 u28 28),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4719 u53 53) u63 63) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u118 Z1115 118),(R Z5566 u29 29),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R Z1972 u110 110),(R Z6847 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z546,Z4884,Z546,Z546⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R (R Z5704 u53 53) u63 63) u117 117),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2136,Z7107,Z2136,Z2136⟩,Z3564⟩,⟨⟨(R u7 Z722 7),Z5036,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1592,(R (R Z5853 u53 53) u117 117),Z1592,Z1592⟩,⟨(R u107 Z2440 107),(R Z7409 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3859⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4499 u53 53) u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z942 u20 20),Z5400,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1819,Z6759,Z1819,Z1819⟩,⟨Z2869,(R Z7743 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z421 65),Z4774,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R (R Z5604 u53 53) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z6872 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3359⟩,⟨⟨Z584,(R Z4903 u63 63),Z584,Z584⟩,⟨Z1384,Z5745,Z1384,Z1384⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7175,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3642⟩,⟨⟨Z774,Z5198,Z774,Z774⟩,⟨Z1637,(R (R Z5869 u53 53) u117 117),Z1637,Z1637⟩,⟨(R u108 Z2498 108),Z7461,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z805,(R Z5289 u45 45),Z805,Z805⟩,⟨(R u65 Z1704 65),(R u61 Z6247 61),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z7549,Z2613,Z2613⟩⟩,⟨⟨(R Z296 u69 69),(R Z4626 u45 45),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5490 u53 53) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1893 u45 45),Z6799,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2957 121),(R Z7817 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z478,Z4827,Z478,Z478⟩,⟨(R u84 Z1219 84),Z5644,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2059,(R Z6982 u28 28),Z2059,Z2059⟩,Z3443⟩,⟨⟨(R Z649 u69 69),(R Z4969 u29 29),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u84 Z1435 84),(R (R (R Z5785 u53 53) u63 63) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2281 108),(R Z7252 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4310 u63 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R Z5333 u29 29),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,(R (R u61 Z6623 61) u116 116),Z1753,Z1753⟩,⟨(R Z2664 u116 116),(R Z7610 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4682,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1079,(R (R (R Z5538 u29 29) u53 53) u117 117),Z1079,Z1079⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6829 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z499,Z4863,Z499,Z499⟩,⟨(R u121 Z1279 121),(R Z5692 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2080,Z7050,Z2080,Z2080⟩,Z3506⟩,⟨⟨(R Z700 u110 110),(R Z5011 u63 63),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5837 u45 45) u63 63),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),(R Z7341 u116 116),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4438 u45 45),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5378 u53 53) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1791 u43 43),Z6739,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u118 Z2816 118) 126),Z7698,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4738,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,(R Z5574 u29 29),Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R Z6854 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3321⟩,⟨⟨Z557,(R Z4888 u63 63),Z557,Z557⟩,⟨Z1358,(R (R (R Z5728 u45 45) u53 53) u117 117),Z1358,Z1358⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z7132 u28 28),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3570⟩,⟨⟨(R u71 Z736 71),Z5040,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1598,(R (R Z5857 u53 53) u117 117),Z1598,Z1598⟩,⟨(R u107 Z2446 107),Z7418,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4514,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R Z5407 u63 63),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1825,(R Z6777 u116 116),Z1825,Z1825⟩,⟨(R Z2875 u117 117),(R (R Z7752 u28 28) u116 116),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4780 u53 53) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R Z5616 u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2024,Z6893,Z2024,Z2024⟩,Z3382⟩,⟨⟨(R u108 Z590 108),Z4927,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1390,Z5750,Z1390,Z1390⟩,⟨(R u107 Z2228 107),Z7189,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3649⟩,⟨⟨Z780,(R (R Z5218 u53 53) u117 117),Z780,Z780⟩,⟨(R (R Z1654 u94 94) u128 128),(R u61 Z5959 61),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z7469,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4026,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z794,(R (R Z5243 u53 53) u117 117),Z794,Z794⟩,⟨Z1659,(R u61 Z6031 61),Z1659,Z1659⟩,⟨Z2576,(R Z7491 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z268,(R Z4558 u45 45),Z268,Z268⟩,⟨(R u84 Z998 84),(R (R Z5413 u53 53) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1837,(R Z6783 u28 28),Z1837,Z1837⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7768 u28 28) u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z452,Z4793,Z452,Z452⟩,⟨Z1197,(R Z5630 u45 45),Z1197,Z1197⟩,⟨Z2041,Z6906,Z2041,Z2041⟩,Z3390⟩,⟨⟨(R Z621 u45 45),(R Z4936 u63 63),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1422 84),(R (R Z5770 u53 53) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7203,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4262,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z810,(R (R Z5299 u53 53) u117 117),Z810,Z810⟩,⟨Z1723,(R u61 Z6331 61),Z1723,Z1723⟩,⟨(R (R Z2637 u49 49) u59 59),Z7583,(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4642 u45 45),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1046 u53 53),(R (R Z5513 u29 29) u45 45),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6809,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z3045 121),Z7836,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z484,Z4836,Z484,Z484⟩,⟨(R u84 Z1226 84),(R Z5652 u63 63),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2069,(R (R Z6999 u28 28) u116 116),Z2069,Z2069⟩,Z3458⟩,⟨⟨Z654,Z4985,Z654,Z654⟩,⟨Z1484,(R Z5823 u45 45),Z1484,Z1484⟩,⟨(R u108 Z2294 108),Z7267,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z873,Z5342,Z873,Z873⟩,⟨Z1758,Z6720,Z1758,Z1758⟩,⟨Z2672,Z7636,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z338 7),Z4698,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5548 u29 29),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u118 Z1956 118),(R Z6837 u116 116),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z522,(R Z4876 u45 45),Z522,Z522⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5697 u63 63),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z7077,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3530⟩,⟨⟨(R u7 Z707 7),Z5018,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,(R (R Z5843 u53 53) u117 117),Z1584,Z1584⟩,⟨(R u107 Z2432 107),(R Z7375 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3827⟩⟩,⟨⟨⟨Z163,Z4470,Z163,Z163⟩,⟨Z910,(R Z5392 u45 45),Z910,Z910⟩,⟨Z1797,Z6745,Z1797,Z1797⟩,⟨(R Z2848 u53 53),(R Z7716 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z370 71),Z4748,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5581 u29 29) u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z6861 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3337⟩,⟨⟨Z573,(R Z4893 u63 63),Z573,Z573⟩,⟨Z1368,Z5738,Z1368,Z1368⟩,⟨(R u108 Z2177 108),(R Z7150 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3611⟩,⟨⟨(R u71 Z746 71),(R Z5046 u63 63),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1604,(R Z5862 u63 63),Z1604,Z1604⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7445 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4038,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z798,(R Z5267 u63 63),Z798,Z798⟩,⟨(R u65 Z1692 65),(R u61 Z6079 61),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7515,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z288,(R (R Z4575 u53 53) u117 117),Z288,Z288⟩,⟨(R u84 Z1007 84),(R (R (R Z5427 u29 29) u53 53) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1849 108),Z6787,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u118 Z2907 118),(R Z7789 u116 116),(R u118 Z2907 118),(R u118 Z2907 118)⟩⟩,⟨⟨Z460,Z4797,Z460,Z460⟩,⟨(R Z1207 u20 20),Z5636,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2048,Z6952,Z2048,Z2048⟩,Z3427⟩,⟨⟨Z631,Z4946,Z631,Z631⟩,⟨Z1427,Z5777,Z1427,Z1427⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7219,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4286,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R (R Z5307 u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R u61 (R Z6455 u28 28) 61),Z1741,Z1741⟩,⟨Z2656,(R Z7591 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),Z4654,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1070 u69 69),(R Z5526 u29 29),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1924,Z6813,Z1924,Z1924⟩,(R u121 Z3055 121)⟩,⟨⟨Z488,(R Z4851 u45 45),Z488,Z488⟩,⟨(R u121 Z1265 121),(R (R Z5668 u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2073,Z7017,Z2073,Z2073⟩,Z3472⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4990 u63 63),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5827 u45 45) u63 63),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7275,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3762⟩⟩,⟨⟨⟨Z87,(R Z4365 u63 63),Z87,Z87⟩,⟨(R u84 Z891 84),(R (R Z5359 u53 53) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1762,Z6725,Z1762,Z1762⟩,⟨Z2680,Z7668,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4711 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u118 Z1109 118),(R (R Z5563 u29 29) u45 45),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z1963,(R Z6843 u28 28),Z1963,Z1963⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u107 Z535 107),(R Z4881 u45 45),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1322,(R Z5701 u63 63),Z1322,Z1322⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7084,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3546⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5032 u45 45) u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1589,(R (R Z5848 u53 53) u117 117),Z1589,Z1589⟩,⟨Z2437,(R Z7401 u28 28),Z2437,Z2437⟩,Z3831⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4490,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z935,(R (R Z5396 u45 45) u63 63),Z935,Z935⟩,⟨(R u107 Z1808 107),(R Z6754 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2859,(R Z7734 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),(R Z4770 u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5592,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z6867 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3353⟩,⟨⟨(R u108 Z579 108),(R (R Z4898 u53 53) u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1373,(R Z5742 u63 63),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7158,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3618⟩,⟨⟨Z758,(R (R Z5052 u53 53) u117 117),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5866,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),(R (R Z7451 u28 28) u116 116),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4062,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z802,(R Z5285 u45 45),Z802,Z802⟩,⟨(R u65 Z1700 65),(R u61 (R Z6131 u28 28) 61),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z7541,Z2596,Z2596⟩⟩,⟨⟨Z293,(R Z4586 u63 63),Z293,Z293⟩,⟨(R u84 Z1017 84),(R (R Z5469 u53 53) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1862 108),Z6794,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7809,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4818 u29 29) u45 45),Z473,Z473⟩,⟨(R u84 Z1213 84),Z5640,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2055,Z6963,Z2055,Z2055⟩,Z3437⟩,⟨⟨Z644,Z4950,Z644,Z644⟩,⟨Z1432,(R Z5782 u63 63),Z1432,Z1432⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7248 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4298 u53 53) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R Z5312 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1749,(R u61 (R Z6551 u28 28) 61),Z1749,Z1749⟩,⟨(R Z2661 u116 116),Z7605,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4674,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5532 u29 29),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1937,(R Z6819 u28 28),Z1937,Z1937⟩,(R u121 Z3059 121)⟩,⟨⟨Z492,Z4856,Z492,Z492⟩,⟨(R u121 Z1274 121),Z5687,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2077,(R Z7043 u28 28),Z2077,Z2077⟩,Z3500⟩,⟨⟨Z680,Z5005,Z680,Z680⟩,⟨Z1553,(R (R (R Z5832 u45 45) u53 53) u117 117),Z1553,Z1553⟩,⟨Z2401,Z7302,Z2401,Z2401⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4414 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R Z5372 u63 63),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1788,Z6731,Z1788,Z1788⟩,⟨(R u126 (R u118 Z2812 118) 126),(R Z7694 u28 28),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4722,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u118 Z1118 118),(R (R (R Z5568 u29 29) u53 53) u117 117),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u7 Z1981 7),Z6848,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3263 u125 125)⟩,⟨⟨Z547,(R (R Z4885 u53 53) u117 117),Z547,Z547⟩,⟨(R (R Z1339 u94 94) u122 122),Z5705,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z7123,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,Z3566⟩,⟨⟨(R u7 Z723 7),Z5037,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1594,Z5854,Z1594,Z1594⟩,⟨Z2441,(R Z7413 u28 28),Z2441,Z2441⟩,Z3860⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4502,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z945 84),Z5403,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1821,(R Z6762 u116 116),Z1821,Z1821⟩,⟨(R Z2872 u117 117),(R (R Z7746 u28 28) u116 116),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4776 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R Z5609 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6875,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3372⟩,⟨⟨(R u108 Z585 108),Z4921,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1386,(R (R Z5747 u53 53) u117 117),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7178 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3644⟩,⟨⟨Z776,(R Z5200 u45 45),Z776,Z776⟩,⟨Z1638,(R (R (R Z5870 u53 53) u63 63) u117 117),Z1638,Z1638⟩,⟨(R (R Z2504 u110 110) u128 128),Z7463,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4107 u53 53) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z806,(R Z5290 u45 45),Z806,Z806⟩,⟨Z1706,(R u61 Z6275 61),Z1706,Z1706⟩,⟨Z2620,(R Z7550 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R Z297 u69 69),(R Z4630 u45 45),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5495 u53 53) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1898,Z6800,Z1898,Z1898⟩,⟨(R u121 Z2961 121),Z7824,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z479,Z4828,Z479,Z479⟩,⟨(R u84 Z1220 84),(R Z5646 u63 63),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2061,Z6987,Z2061,Z2061⟩,Z3452⟩,⟨⟨(R Z650 u69 69),(R (R Z4971 u29 29) u45 45),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u84 Z1437 84),(R Z5787 u63 63),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 Z2283 108),(R Z7254 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R Z5334 u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,Z6716,Z1754,Z1754⟩,⟨Z2667,Z7613,Z2667,Z2667⟩⟩,⟨⟨Z334,(R Z4689 u63 63),Z334,Z334⟩,⟨Z1082,(R (R Z5543 u29 29) u45 45),Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),Z6831,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z514,(R (R Z4864 u53 53) u117 117),Z514,Z514⟩,⟨(R u121 Z1280 121),Z5693,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2081,(R Z7051 u116 116),Z2081,Z2081⟩,Z3517⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5014,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1580,Z5838,Z1580,Z1580⟩,⟨(R u107 Z2428 107),(R Z7357 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4450,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),Z5379,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1792,Z6740,Z1792,Z1792⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7705,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4741,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R (R Z5576 u29 29) u63 63),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z6856,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3322⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4889,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5729 u45 45),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7134 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3572⟩,⟨⟨(R u71 Z739 71),(R Z5041 u63 63),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1600,(R (R Z5858 u53 53) u117 117),Z1600,Z1600⟩,⟨Z2451,(R Z7421 u116 116),Z2451,Z2451⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4530,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5408 u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1828,Z6779,Z1828,Z1828⟩,⟨Z2876,(R Z7753 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z431 65),Z4781,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R Z5625 u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z6895,Z2030,Z2030⟩,Z3384⟩,⟨⟨(R u108 Z591 108),(R Z4929 u45 45),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1391,(R Z5762 u45 45),Z1391,Z1391⟩,⟨(R u107 Z2230 107),(R Z7192 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3651⟩,⟨⟨Z783,(R (R Z5227 u29 29) u45 45),Z783,Z783⟩,⟨(R (R Z1655 u94 94) u128 128),(R u61 Z5971 61),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z7472 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4030,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z795,(R (R Z5254 u53 53) u117 117),Z795,Z795⟩,⟨(R u1 Z1663 1),(R u61 Z6039 61),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z7502 u28 28),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z269,Z4562,Z269,Z269⟩,⟨(R u84 Z999 84),(R (R (R Z5414 u53 53) u63 63) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1844 u44 44),Z6784,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7769,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z453,Z4794,Z453,Z453⟩,⟨Z1198,Z5632,Z1198,Z1198⟩,⟨Z2042,Z6910,Z2042,Z2042⟩,Z3422⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4938 u29 29),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1423,Z5774,Z1423,Z1423⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7204,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3674⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4266,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z814 1),(R Z5302 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R (R u61 Z6343 61) u116 116),Z1724,Z1724⟩,⟨Z2651,(R Z7588 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4646 u45 45) u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1051,(R Z5515 u29 29),Z1051,Z1051⟩,⟨(R (R Z1921 u69 69) u117 117),Z6810,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z3046 121),(R Z7848 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z485,(R Z4837 u63 63),Z485,Z485⟩,⟨(R u84 Z1227 84),(R Z5655 u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2070,Z7009,Z2070,Z2070⟩,Z3469⟩,⟨⟨Z657,Z4986,Z657,Z657⟩,⟨Z1485,(R (R (R Z5824 u45 45) u53 53) u117 117),Z1485,Z1485⟩,⟨Z2334,Z7269,Z2334,Z2334⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4354 u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,(R Z5344 u45 45),Z882,Z882⟩,⟨Z1759,(R Z6721 u28 28),Z1759,Z1759⟩,⟨Z2674,(R Z7641 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z339 7),Z4702,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R (R Z5550 u29 29) u63 63),Z1105,Z1105⟩,⟨Z1957,(R Z6839 u28 28),Z1957,Z1957⟩,Z3255⟩,⟨⟨Z525,(R Z4877 u45 45),Z525,Z525⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5698 u53 53) u117 117),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u121 Z2119 121),Z7079,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3533⟩,⟨⟨(R u7 Z710 7),Z5019,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1585,Z5844,Z1585,Z1585⟩,⟨(R u107 Z2433 107),Z7378,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3828⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4474,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z915,(R (R (R Z5393 u45 45) u53 53) u117 117),Z915,Z915⟩,⟨(R u107 Z1799 107),(R Z6746 u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2856,Z7718,Z2856,Z2856⟩⟩,⟨⟨Z386,Z4749,Z386,Z386⟩,⟨(R u7 Z1146 7),(R (R (R Z5582 u29 29) u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6863,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3339⟩,⟨⟨Z575,(R (R Z4894 u53 53) u117 117),Z575,Z575⟩,⟨Z1369,(R (R Z5739 u53 53) u117 117),Z1369,Z1369⟩,⟨(R (R Z2187 u110 110) u122 122),Z7153,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3613⟩,⟨⟨(R u71 Z748 71),(R (R Z5047 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1605,(R (R Z5863 u53 53) u117 117),Z1605,Z1605⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7446 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4042,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z799,Z5271,Z799,Z799⟩,⟨(R u65 Z1694 65),(R u61 Z6083 61),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7520 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z289,Z4578,Z289,Z289⟩,⟨(R u84 Z1008 84),(R (R Z5439 u53 53) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1851,Z6788,Z1851,Z1851⟩,⟨(R u118 Z2908 118),Z7798,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨Z467,(R Z4798 u63 63),Z467,Z467⟩,⟨(R u84 Z1209 84),(R Z5637 u63 63),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2049,(R Z6957 u116 116),Z2049,Z2049⟩,Z3428⟩,⟨⟨Z632,Z4947,Z632,Z632⟩,⟨(R u84 Z1428 84),(R Z5778 u63 63),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7222,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4290,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R (R Z5308 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R u61 (R Z6495 u28 28) 61),Z1743,Z1743⟩,⟨Z2657,(R Z7592 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4659 u53 53) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5528 u29 29) u53 53) u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1925,Z6815,Z1925,Z1925⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z489,Z4852,Z489,Z489⟩,⟨(R u121 Z1268 121),(R Z5671 u63 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2074,(R Z7020 u116 116),Z2074,Z2074⟩,Z3488⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4998 u53 53) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5828 u45 45) u53 53) u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7276 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R Z4374 u29 29),Z88,Z88⟩,⟨(R u84 Z892 84),(R Z5365 u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1763,Z6726,Z1763,Z1763⟩,⟨Z2683,(R Z7689 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4714 u53 53) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u118 Z1112 118),(R (R Z5564 u29 29) u45 45),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u118 Z1966 118),(R Z6845 u28 28),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u107 Z538 107),(R (R Z4882 u45 45) u63 63),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1328,(R (R Z5702 u53 53) u117 117),Z1328,Z1328⟩,⟨(R u121 Z2126 121),(R Z7093 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3547⟩,⟨⟨(R u7 Z719 7),(R Z5033 u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,(R (R (R Z5849 u53 53) u63 63) u117 117),Z1590,Z1590⟩,⟨(R u107 Z2438 107),Z7404,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3854⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4494,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z938 u20 20),Z5397,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1814,Z6756,Z1814,Z1814⟩,⟨Z2860,(R (R Z7739 u28 28) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z415 65),Z4771,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R (R Z5594 u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6868,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3355⟩,⟨⟨(R u108 Z582 108),(R (R Z4899 u53 53) u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1378,(R (R Z5743 u53 53) u117 117),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7165 u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3619⟩,⟨⟨Z770,(R (R (R Z5053 u53 53) u63 63) u117 117),Z770,Z770⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5867 u63 63),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2487 108),(R Z7452 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,(R (R Z3959 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z803,(R Z5287 u45 45),Z803,Z803⟩,⟨(R u65 Z1701 65),(R u61 Z6143 61),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u118 Z2605 118),(R Z7544 u116 116),(R u118 Z2605 118),(R u118 Z2605 118)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4621 u45 45),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5482 u45 45),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1867 u116 116),Z6795,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2955 121),(R Z7810 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,(R Z4820 u29 29),Z476,Z476⟩,⟨(R u84 Z1215 84),(R Z5642 u63 63),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2057,Z6966,Z2057,Z2057⟩,Z3439⟩,⟨⟨(R Z646 u69 69),(R Z4951 u63 63),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1433,(R (R Z5783 u53 53) u117 117),Z1433,Z1433⟩,⟨(R u108 Z2279 108),(R Z7249 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4299 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R Z5329 u29 29),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z1750,Z1750⟩,⟨(R Z2662 u116 116),Z7607,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4677 u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,(R (R Z5534 u29 29) u45 45),Z1076,Z1076⟩,⟨(R (R Z1945 u46 46) u54 54),Z6822,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z493,Z4857,Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5689 u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2078,Z7046,Z2078,Z2078⟩,Z3501⟩,⟨⟨Z683,Z5006,Z683,Z683⟩,⟨(R Z1574 u29 29),(R (R (R Z5833 u45 45) u53 53) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2423 u43 43) u45 45),(R Z7310 u28 28),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),Z5376,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1789 u43 43),Z6735,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 (R u118 Z2813 118) 126),(R (R Z7695 u28 28) u116 116),(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4730 u63 63),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u118 Z1121 118),(R Z5572 u29 29),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u7 Z1984 7),Z6849,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3318⟩,⟨⟨Z548,Z4886,Z548,Z548⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5713 u53 53) u117 117),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R Z7128 u28 28),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,Z3568⟩,⟨⟨(R u7 Z725 7),(R (R Z5038 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1595,Z5855,Z1595,Z1595⟩,⟨Z2443,Z7415,Z2443,Z2443⟩,Z3861⟩⟩,⟨⟨⟨Z189,Z4506,Z189,Z189⟩,⟨(R u84 Z947 84),(R (R Z5404 u53 53) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1822,(R Z6769 u28 28),Z1822,Z1822⟩,⟨(R Z2873 u117 117),(R Z7749 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4777,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5612,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z6876 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373⟩,⟨⟨(R u108 Z587 108),Z4924,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1388,(R (R Z5748 u53 53) u117 117),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7181,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3645⟩,⟨⟨Z777,(R (R Z5204 u53 53) u117 117),Z777,Z777⟩,⟨Z1640,(R (R (R Z5871 u53 53) u63 63) u117 117),Z1640,Z1640⟩,⟨(R u121 Z2535 121),Z7465,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z3994 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z807,(R (R Z5291 u45 45) u63 63),Z807,Z807⟩,⟨Z1712,(R u61 (R Z6311 u28 28) 61),Z1712,Z1712⟩,⟨Z2623,(R Z7559 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4633 u45 45) u53 53) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5503 u53 53) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1899,Z6806,Z1899,Z1899⟩,⟨(R u121 Z2962 121),(R Z7825 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z480,Z4832,Z480,Z480⟩,⟨Z1222,(R (R Z5647 u53 53) u117 117),Z1222,Z1222⟩,⟨Z2062,(R Z6990 u116 116),Z2062,Z2062⟩,Z3454⟩,⟨⟨(R Z651 u69 69),(R Z4973 u29 29),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1438 84),(R Z5817 u45 45),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2284 108),(R (R Z7255 u28 28) u116 116),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z859,(R (R (R Z5336 u29 29) u53 53) u117 117),Z859,Z859⟩,⟨Z1755,Z6717,Z1755,Z1755⟩,⟨Z2668,(R Z7616 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),(R Z4690 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R Z5544 u29 29),Z1088,Z1088⟩,⟨Z1951,Z6832,Z1951,Z1951⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z515 u43 43),Z4865,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1282,(R (R Z5694 u53 53) u117 117),Z1282,Z1282⟩,⟨Z2082,Z7069,Z2082,Z2082⟩,Z3519⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5015,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1581,(R (R Z5839 u53 53) u117 117),Z1581,Z1581⟩,⟨Z2429,(R Z7359 u28 28),Z2429,Z2429⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4453 u53 53) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),Z5380,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u107 Z1793 107),Z6741,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u118 (R Z2821 u117 117) 118),Z7707,(R u118 (R Z2821 u117 117) 118),(R u118 (R Z2821 u117 117) 118)⟩⟩,⟨⟨(R u71 Z367 71),Z4745,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5577 u29 29) u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z6857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3326⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4890 u53 53) u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5732,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u108 Z2164 108),Z7145,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3579⟩,⟨⟨(R u71 Z740 71),Z5042,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1601,(R (R (R Z5859 u53 53) u63 63) u117 117),Z1601,Z1601⟩,⟨Z2454,(R Z7424 u28 28),Z2454,Z2454⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4537 u53 53) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z5409,Z958,Z958⟩,⟨Z1830,Z6780,Z1830,Z1830⟩,⟨(R Z2877 u117 117),(R (R Z7757 u28 28) u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z436,(R Z4783 u63 63),Z436,Z436⟩,⟨(R u71 Z1175 71),(R Z5626 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2035,Z6896,Z2035,Z2035⟩,Z3385⟩,⟨⟨(R u108 Z592 108),Z4930,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1392,(R (R (R Z5764 u45 45) u53 53) u117 117),Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z7195,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3656⟩,⟨⟨Z787,(R (R (R Z5231 u29 29) u53 53) u117 117),Z787,Z787⟩,⟨(R (R Z1656 u94 94) u128 128),(R u61 Z6003 61),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R Z7481 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28902 ok28902)
