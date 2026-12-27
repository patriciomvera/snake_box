import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s39677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905775325369) (lf 891813892027105312) (lf 57349)) (node (lf 88521223397525) (lf 1116991672963498036) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015642742935) (lf 9372062976718496792620) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 1103492970386636836) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 10268778629) (lf 3244315) (lf 999906881764573252) (lf 10268778629)) (node (lf 11208532131) (lf 16107233392) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 9371909859828724056118) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099727) (lf 6125039683181291503624) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 10805715081) (lf 3244369) (lf 10805715081) (lf 10805715081)) (node (lf 101166882259080) (lf 9371846792941266337816) (lf 101166882259080) (lf 101166882259080)) (node (lf 8486466157489772093574) (lf 9371981927318366765128) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071983720075411622) (lf 87970325725196) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7895918115861830975622) (lf 3383707) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124835161333661712) (lf 9371846795140289593372) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449731147) (lf 9372063014101892137072) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762365821102) (lf 828750302432985110) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 1335431) (lf 140203773386943) (lf 828755800930730020) (lf 1335431)) (node (lf 6375596059) (lf 1053942375476805643) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297241) (lf 9371810779537410097204) (lf 136901614297241) (lf 136901614297241)) (node (lf 48934106505241) (lf 1103496269726875696) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 80999653353768227677749252) (lf 3162411) (lf 130854635290686) (lf 80999653353768227677749252)) (node (lf 55528357404677) (lf 1117010364392734806) (lf 55528357404677) (lf 55528357404677)) (node (lf 5033746499) (lf 109964048269376) (lf 5033746499) (lf 5033746499)) (node (lf 14497218720) (lf 8191102041038283653128) (lf 14497218720) (lf 14497218720))) (node (node (lf 14161191059) (lf 3440987) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131685) (lf 8634103130781108699160) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 128657491050586) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458690218) (lf 107761535320076) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10330573011789929414664) (lf 10200743943) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 132504104607889) (lf 8855473069064303984668) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843385361) (lf 1103464381473275916) (lf 62127843385361) (lf 62127843385361)) (node (lf 974947) (lf 855785094336987158) (lf 974947) (lf 974947)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 108862791794726) (lf 4630618117)) (node (lf 35736342732825) (lf 1116998269764829248) (lf 35736342732825) (lf 35736342732825)) (node (lf 12752142506) (lf 8486484157588052852788) (lf 12752142506) (lf 12752142506)) (node (lf 6376087635) (lf 1103512765085892696) (lf 6376087635) (lf 6376087635))) (node (node (lf 647215) (lf 3424565) (lf 118760544075846) (lf 647215)) (node (lf 125905692565637) (lf 1117019160485757030) (lf 125905692565637) (lf 125905692565637)) (node (lf 1459205866317692932) (lf 8412679173491640680512) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15504007331) (lf 12349145096) (lf 15504007331) (lf 15504007331))) (node (node (lf 10182836931262867980292) (lf 3408231) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1062944631225090188) (lf 8043555121041219354652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12175256455500754599946) (lf 136355548954736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826572574827) (lf 6125039689778361270292) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 119307280490633) (lf 10470088732) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466515) (lf 9150404810258172526636) (lf 1466515) (lf 1466515)) (node (lf 16174948553) (lf 1103478675661520916) (lf 16174948553) (lf 16174948553)) (node (lf 1728691) (lf 107762206408726) (lf 1728691) (lf 1728691)))) (node (node (node (lf 73735) (lf 3260687) (lf 12349472816) (lf 73735)) (node (lf 10805813401) (lf 14362001419) (lf 10805813401) (lf 10805813401)) (node (lf 12953575599) (lf 8043681236124437119030) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451415) (lf 7010429355525432049672) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 7600842271574581133446) (lf 3547567) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8486322024707295297670) (lf 6715425574329711493144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 119860189937736) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808365607) (lf 122054918258696) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 100066027552796) (lf 12819226795) (lf 12819226795)) (node (lf 15906513093) (lf 9372063002007264231514) (lf 15906513093) (lf 15906513093)) (node (lf 132507192090799) (lf 855785094202769428) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14698127515) (lf 1026915279751708683) (lf 14698127515) (lf 14698127515)) (node (lf 1499191) (lf 125355869110316) (lf 1499191) (lf 1499191)) (node (lf 981902380672499858) (lf 1103473178505953306) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114800375) (lf 12349292570) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 548869) (lf 1121531563521802424) (lf 12349341728) (lf 548869)) (node (lf 720662262378037388) (lf 900819990092513334) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9076626847213796245654) (lf 7896026217641687826484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 1103512761596231716) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 13490135177) (lf 3211553) (lf 972886383511928902) (lf 13490135177)) (node (lf 11476983971) (lf 16644104312) (lf 11476983971) (lf 11476983971)) (node (lf 175926222913568) (lf 9150566945342316298294) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612319) (lf 7969714090555602108424) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14027071633) (lf 3342675) (lf 14027071633) (lf 14027071633)) (node (lf 10994736874783047434250) (lf 126454038577176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933166964805) (lf 9150666034429723279432) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 7305658327697637818380) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 12953460911) (lf 126454307012636) (lf 12953460911) (lf 12953460911)) (node (lf 14027448523) (lf 1103469878763061256) (lf 14027448523) (lf 14027448523)) (node (lf 62129856716849) (lf 87970996813846) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1597579) (lf 140203706269886) (lf 7010555471708161441828) (lf 1597579)) (node (lf 10805829787) (lf 1144014369970962486) (lf 10805829787) (lf 10805829787)) (node (lf 12416622745) (lf 9371846808334429126708) (lf 12416622745) (lf 12416622745)) (node (lf 1549287205854838808) (lf 16443228222) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 95118293082253) (lf 3309867) (lf 108864805060676) (lf 95118293082253)) (node (lf 11611185315) (lf 1053962168901124186) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 8855337980866691924032) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 93467615510536) (lf 6778806339) (lf 6778806339))) (node (node (lf 12013756563) (lf 3293533) (lf 12013756563) (lf 12013756563)) (node (lf 1351106279510458404) (lf 9150620972045170425880) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912455614601) (lf 126459138850916) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177963) (lf 130851279847436) (lf 16175177963) (lf 16175177963))) (node (node (lf 84122774184073) (lf 963853892201398296) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187619) (lf 9150666010240467468316) (lf 3557187619) (lf 3557187619)) (node (lf 12396716465226540187664) (lf 1103478675124649996) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 972878684648833046) (lf 811059) (lf 811059)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 828759099868315690) (lf 9463472261)) (node (lf 10625473221738958618640) (lf 13422911560) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 104465551409306) (lf 8855464075059188760628) (lf 104465551409306) (lf 104465551409306)) (node (lf 52232909840411) (lf 5460866824533992112136) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1302673) (lf 3359031) (lf 114362765934666) (lf 1302673)) (node (lf 56628540137507) (lf 1144042956669141003) (lf 56628540137507) (lf 56628540137507)) (node (lf 15369543875) (lf 9150566950839874437184) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 7453367386077380771848) (lf 1876069) (lf 1876069))) (node (node (lf 86321931657349) (lf 3391851) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228259887) (lf 9150359765465805717532) (lf 4228259887) (lf 4228259887)) (node (lf 15772278987) (lf 8634058128869695373398) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574799) (lf 7674566191972782178324) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119309428072601) (lf 1116978478555529244) (lf 119309428072601) (lf 119309428072601)) (node (lf 169328347856916) (lf 7896071249239915102252) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728595) (lf 1103500665894404116) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 114359276273686) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1122439) (lf 3277077) (lf 108863462883376) (lf 1122439)) (node (lf 106113677861009) (lf 15301927012) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117047) (lf 117659958689846) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364418591) (lf 81372987424776) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 3288473613) (lf 3162439) (lf 3288473613) (lf 3288473613)) (node (lf 12416589991) (lf 8412535036313332006936) (lf 12416589991) (lf 12416589991)) (node (lf 113812943986883) (lf 131954818023496) (lf 113812943986883) (lf 113812943986883)) (node (lf 13208400242012121219142) (lf 6051207673089068548108) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 8855256896282189807644) (lf 16040583343) (lf 16040583343)) (node (lf 129756332376260) (lf 8855491123045232099428) (lf 129756332376260) (lf 129756332376260)) (node (lf 140203907735759) (lf 972878684514615316) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14698111123) (lf 1080958476085460999) (lf 14698111123) (lf 14698111123)) (node (lf 65424633159703) (lf 136350985551916) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 1103473178908606496) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783975) (lf 114359544709146) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 7674728328156437577760) (lf 77978150488493595035746308)) (node (lf 87971467526284) (lf 12214951990) (lf 87971467526284) (lf 87971467526284)) (node (lf 12416639157) (lf 8855256909476329340980) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 1103492970520854566) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 221195) (lf 3195173) (lf 972891881070067792) (lf 221195)) (node (lf 15235113123) (lf 17046790270) (lf 15235113123) (lf 15235113123)) (node (lf 106115288670369) (lf 9150611981338590085174) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967054545) (lf 6493992579054663139336) (lf 14967054545) (lf 14967054545))) (node (node (lf 1812111379) (lf 3490135) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 139648178307096) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166964745) (lf 125358687682646) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545428901930) (lf 93467883945996) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 18143619768329) (lf 125353386082315) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879686289) (lf 139648446742556) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 134702523547656) (lf 13893198023) (lf 13893198023)) (node (lf 202317723467824) (lf 90170020102166) (lf 202317723467824) (lf 202317723467824)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 7674728330355460833316) (lf 7158066364012550996100)) (node (lf 10671579287) (lf 12886007872) (lf 10671579287) (lf 10671579287)) (node (lf 16711688377) (lf 126455917625396) (lf 16711688377) (lf 16711688377)) (node (lf 14564384921) (lf 16443277380) (lf 14564384921) (lf 14564384921))) (node (node (lf 10537246853) (lf 3457325) (lf 114362363281476) (lf 10537246853)) (node (lf 125906229436579) (lf 1080989262411497479) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 119859653066816) (lf 14161600707) (lf 14161600707)) (node (lf 7181459523) (lf 96766150443016) (lf 7181459523) (lf 7181459523))) (node (node (lf 15944596496403) (lf 3514795) (lf 15944596496403) (lf 15944596496403)) (node (lf 97318390292645) (lf 9371999915328597213208) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013001) (lf 139653278580836) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175177957) (lf 828744804740546580) (lf 16175177957) (lf 16175177957))) (node (node (lf 101715631349911) (lf 1053925884748972056) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282405043) (lf 98967589650476) (lf 12282405043) (lf 12282405043)) (node (lf 14027448521) (lf 1103492968776024076) (lf 14027448521) (lf 14027448521)) (node (lf 2007267) (lf 7305766419586253045782) (lf 2007267) (lf 2007267)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 891813892698193962) (lf 10000375941)) (node (lf 88521357631641) (lf 1053952273028038728) (lf 88521357631641) (lf 88521357631641)) (node (lf 69823350956087) (lf 9372026952319524274228) (lf 69823350956087) (lf 69823350956087)) (node (lf 122060489244874) (lf 6272523563778688778248) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1433739) (lf 3277119) (lf 122060286967896) (lf 1433739)) (node (lf 10847144912192639614982) (lf 1144050653250650123) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369543813) (lf 9371972915721065496640) (lf 15369543813) (lf 15369543813)) (node (lf 1603336999258325028) (lf 107761266884616) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 6641530511650192507012) (lf 3285391) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 98966515908636) (lf 4228243495) (lf 4228243495)) (node (lf 129207314768067) (lf 9371981935014948159574) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076833839) (lf 6493992585651732906004) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7969822186296669536392) (lf 900814492534374444) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973740181) (lf 109962706092076) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586627) (lf 1103473178237517846) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 8781650060673777647638) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1122313) (lf 3277079) (lf 882809992917844030) (lf 1122313)) (node (lf 7084274890716363292816) (lf 15436144742) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819292319) (lf 128655075131446) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 828744803935240200) (lf 14967070927) (lf 14967070927))) (node (node (lf 5435957257) (lf 3342663) (lf 5435957257) (lf 5435957257)) (node (lf 11879620745) (lf 8412580072309605793816) (lf 11879620745) (lf 11879620745)) (node (lf 127007486189767) (lf 8486484168583169130568) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 7231817308207136849932) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 84023517546408279781031942) (lf 3449251) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446959) (lf 8043645193033766928412) (lf 62126769446959) (lf 62126769446959)) (node (lf 129756332327052) (lf 9372026978707803340900) (lf 129756332327052) (lf 129756332327052)) (node (lf 131407411994799) (lf 104463537258516) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888236557) (lf 12080021511) (lf 18143888236557) (lf 18143888236557)) (node (lf 11437512780695877238806) (lf 8855401020266358947884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 47834326425623) (lf 1103492970118201376) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 7305658338692754096160) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1335429) (lf 1720444884563509310) (lf 8191246169420499304480) (lf 1335429)) (node (lf 4228128799) (lf 981884780365135883) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719513) (lf 105565196386356) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061472918) (lf 1103512761730449446) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1269899) (lf 3227943) (lf 107764890763326) (lf 1269899)) (node (lf 55528357404707) (lf 1026938369496236043) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115221553312) (lf 9371999931821271629878) (lf 106115221553312) (lf 106115221553312)) (node (lf 14899937488) (lf 7231871349203642138632) (lf 14899937488) (lf 14899937488))) (node (node (lf 5570224147) (lf 3227993) (lf 5570224147) (lf 5570224147)) (node (lf 15772016811) (lf 8855401009271242670104) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 136353804124246) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900137643) (lf 96766418878476) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 48930482233365) (lf 774702707851493400) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030833297) (lf 8486484144393913319452) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714439) (lf 1103492968507588616) (lf 16040714439) (lf 16040714439)) (node (lf 132507124990128) (lf 7305676347593705472022) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 93469628776486) (lf 2483101701)) (node (lf 14966579351) (lf 981890281211904064) (lf 14966579351) (lf 14966579351)) (node (lf 12819259563) (lf 139650057355316) (lf 12819259563) (lf 12819259563)) (node (lf 14564270233) (lf 16443293766) (lf 14564270233) (lf 14564270233))) (node (node (lf 139271) (lf 3244337) (lf 111063962566726) (lf 139271)) (node (lf 12148056197) (lf 1117018061242564708) (lf 12148056197) (lf 12148056197)) (node (lf 8338874188302428700867) (lf 131954281152576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 909828288926007304) (lf 15369789635) (lf 15369789635))) (node (node (lf 29139004497941) (lf 3457381) (lf 29139004497941) (lf 29139004497941)) (node (lf 130303739076749) (lf 6715389547731715719196) (lf 130303739076749) (lf 130303739076749)) (node (lf 972888033719779464) (lf 139653412798566) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676909) (lf 82473304375316) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520954912905) (lf 774704900767711243) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499315) (lf 7379517379178834346028) (lf 1499315) (lf 1499315)) (node (lf 16174948553) (lf 1103469879568367636) (lf 16174948553) (lf 16174948553)) (node (lf 2023635) (lf 8781505945485701529622) (lf 2023635) (lf 2023635)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 7674737340853250474026) (lf 13221666949)) (node (lf 10805829785) (lf 1117002667811340360) (lf 10805829785) (lf 10805829785)) (node (lf 69823216672799) (lf 8412580088802280210486) (lf 69823216672799) (lf 69823216672799)) (node (lf 745501) (lf 76974940848136) (lf 745501) (lf 745501))) (node (node (lf 1695879) (lf 3408193) (lf 1695879) (lf 1695879)) (node (lf 12282355879) (lf 8412490000317058220056) (lf 12282355879) (lf 12282355879)) (node (lf 56629748359235) (lf 9150639008433912496192) (lf 56629748359235) (lf 56629748359235)) (node (lf 1099004218327990436) (lf 111059801817096) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 810733704834072708) (lf 3457393) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879702695) (lf 8855247889082935050268) (lf 11879702695) (lf 11879702695)) (node (lf 14027415693) (lf 9150612001129799385178) (lf 14027415693) (lf 14027415693)) (node (lf 69826438291503) (lf 6494019607249497178132) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10404098780955983101962) (lf 11543863340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1098979476296319124) (lf 9150485875051465343020) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430134467) (lf 1103492969447112726) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 7674566195271317061658) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 9740205138888510980100) (lf 3424537) (lf 891820490707484740) (lf 9740205138888510980100)) (node (lf 6644080675) (lf 15704580202) (lf 6644080675) (lf 6644080675)) (node (lf 140200551833775) (lf 8043744286519220420662) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587351) (lf 82472499068936) (lf 17114587351) (lf 17114587351))) (node (node (lf 9731940489) (lf 3195211) (lf 9731940489) (lf 9731940489)) (node (lf 101166882275492) (lf 8412616101106624823320) (lf 101166882275492) (lf 101166882275492)) (node (lf 127008023109831) (lf 9150611991234194735176) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 7231844329804901122060) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446929) (lf 8486403079600620503068) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376005711) (lf 9372063008604333998182) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 118757188632596) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214830101) (lf 963869285364187188) (lf 2214830101) (lf 2214830101)) (node (lf 105015777091735) (lf 8634103141776224976940) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511405016791359471638) (lf 1103478676735262756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161176) (lf 93469226123296) (lf 206716307161176) (lf 206716307161176)))))) (node (node (node (node (node (lf 90117) (lf 136905708437720) (lf 936849888300892192) (lf 90117)) (node (lf 88521223397517) (lf 1144013269854748683) (lf 88521223397517) (lf 88521223397517)) (node (lf 7010591510958326464662) (lf 7084369478396991160372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 1103500666968145956) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 13490004101) (lf 3391773) (lf 13154844740) (lf 13490004101)) (node (lf 11476967587) (lf 16107044875) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028272) (lf 8412697182392592056374) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612375) (lf 828750301493461000) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 11879456905) (lf 3342673) (lf 11879456905) (lf 11879456905)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 8855491107652069310536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108012517094375590) (lf 828752500785184780) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7896026202252887867526) (lf 3408255) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879702701) (lf 117658213859356) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 1103458883646619656) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 7010483406417541988374) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 1597575) (lf 140204243271902) (lf 7010528450110397169700) (lf 1597575)) (node (lf 4228112407) (lf 1080963975187660854) (lf 4228112407) (lf 4228112407)) (node (lf 12953526453) (lf 109963242962996) (lf 12953526453) (lf 12953526453)) (node (lf 66526426882073) (lf 16443113520) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 9887580933094851559428) (lf 3195179) (lf 7674737355146901635140) (lf 9887580933094851559428)) (node (lf 55528894275589) (lf 1144031962157006934) (lf 55528894275589) (lf 55528894275589)) (node (lf 5570617411) (lf 8043681241621995257920) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 91268592222216) (lf 1859683) (lf 1859683))) (node (node (lf 10403111059) (lf 3473755) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131661) (lf 8855464059666025971736) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502125765) (lf 131956025983066) (lf 119310502125765) (lf 119310502125765)) (node (lf 1071986469458493610) (lf 7674737324360576057356) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10330573015638421454856) (lf 10201653272) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 8855301943827497320592) (lf 8855491083462813499420) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1513254010252492816) (lf 1103472078054785036) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974931) (lf 882806692101259286) (lf 974931) (lf 974931)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8191291208715307974694) (lf 2483200005)) (node (lf 35736342732817) (lf 1116998268757737483) (lf 35736342732817) (lf 35736342732817)) (node (lf 12752142490) (lf 8855419039062914973748) (lf 12752142490) (lf 12752142490)) (node (lf 6376087627) (lf 16443490398) (lf 6376087627) (lf 6376087627))) (node (node (lf 81605370723245044590002182) (lf 3473717) (lf 122059079008326) (lf 81605370723245044590002182)) (node (lf 8412526040113556504708) (lf 1144040758250029158) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 9150548936441364922432) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772442819) (lf 1071957875511640072) (lf 15772442819) (lf 15772442819))) (node (node (lf 86321931657363) (lf 3424615) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062946280693858444) (lf 8486276978811053899804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12175328513094792527882) (lf 139654083887216) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856929871) (lf 828750302298767380) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 119309428007061) (lf 10469212171) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 9371765739143089799212) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 134702523645972) (lf 14027399313) (lf 14027399313)) (node (lf 1108019663920054450) (lf 7674737329858134196246) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 188423) (lf 3293455) (lf 7305766433879904206896) (lf 188423)) (node (lf 106113677893777) (lf 14630469639) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575583) (lf 8633977046484216512566) (lf 12953575583) (lf 12953575583)) (node (lf 69825364451407) (lf 7305577260705321746440) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (node (lf 11879637157) (lf 7084360455804573614104) (lf 11879637157) (lf 11879637157)) (node (lf 98530627489893313900199942) (lf 125357748158536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 56631493189671) (lf 130851011411976) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 30238650343447) (lf 3424627) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 8043600157037493141532) (lf 16040452267) (lf 16040452267)) (node (lf 14027366541) (lf 8634112179761805312100) (lf 14027366541) (lf 14027366541)) (node (lf 140203907735783) (lf 882806691967041556) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671579283) (lf 1053936877918584839) (lf 10671579283) (lf 10671579283)) (node (lf 34638307680295) (lf 126455380754476) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 1103490770692259866) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 107762474844186) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 286727) (lf 136905573990584) (lf 1071957877122252832) (lf 286727)) (node (lf 87971467575444) (lf 12214255623) (lf 87971467575444) (lf 87971467575444)) (node (lf 9076653869361651826838) (lf 8043600170231632674868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 1103475378334548006) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 7379382255801213173892) (lf 3244321) (lf 999907981276201030) (lf 7379382255801213173892)) (node (lf 12013854883) (lf 16643981323) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389105) (lf 9371927874227233570870) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699579599) (lf 8191075019440519381000) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 14027202705) (lf 3359063) (lf 14027202705) (lf 14027202705)) (node (lf 11745468587) (lf 128653061865496) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 9372026963314640552008) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 8191102043237306908684) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 18143619768341) (lf 3539327) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686383) (lf 128653330300956) (lf 16174686383) (lf 16174686383)) (node (lf 14027448519) (lf 1103472077786349576) (lf 14027448519) (lf 14027448519)) (node (lf 202317723713616) (lf 6272631657866327261206) (lf 202317723713616) (lf 202317723713616)))) (node (node (node (lf 1335443) (lf 1148553160883421374) (lf 96768029491236) (lf 1335443)) (node (lf 10805829783) (lf 1144014369366392843) (lf 10805829783) (lf 10805829783)) (node (lf 16711622837) (lf 117659824472116) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248486395928) (lf 1103512763341062206) (lf 1549304248486395928) (lf 1549304248486395928))) (node (node (lf 10537279629) (lf 3375405) (lf 111063828348996) (lf 10537279629)) (node (lf 12148056227) (lf 1117012562409111559) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 9150485886046581620800) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7231916385199915925512) (lf 7181492323) (lf 7181492323))) (node (node (lf 14161240211) (lf 3277151) (lf 14161240211) (lf 14161240211)) (node (lf 1351106279510458380) (lf 9371981900930087698456) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119310502125705) (lf 128658162139236) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726117) (lf 5903633724897170210836) (lf 15906726117) (lf 15906726117))) (node (node (lf 101715094462613) (lf 1026904286984699928) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 9372062967922403770396) (lf 3557187603) (lf 3557187603)) (node (lf 1513271052884049936) (lf 134702523580428) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 679987) (lf 999900282413105174) (lf 679987) (lf 679987)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 7010555475006696325162) (lf 10000343173)) (node (lf 10625612834976808796184) (lf 963880280480464968) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 5903588682303826657288) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1433745) (lf 3408183) (lf 118761215164496) (lf 1433745)) (node (lf 56628540203047) (lf 1117024658043895920) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369576645) (lf 8634103152771341254720) (lf 15369576645) (lf 15369576645)) (node (lf 195719848542276) (lf 7674728314962298044424) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 99516339658901) (lf 3441003) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 9371720694350722990108) (lf 7449485359) (lf 7449485359)) (node (lf 14698504387) (lf 9150566962934502342742) (lf 14698504387) (lf 14698504387)) (node (lf 69826572574767) (lf 7969714097152671875092) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119309428007049) (lf 810742494416699403) (lf 119309428007049) (lf 119309428007049)) (node (lf 1387137825643986964) (lf 8412580083304722071596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107619411) (lf 16442884116) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 118757322850326) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1237127) (lf 3162391) (lf 118759067680816) (lf 1237127)) (node (lf 10805780625) (lf 15301640203) (lf 10805780625) (lf 10805780625)) (node (lf 140200686117039) (lf 119858981978166) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913148743045081579550) (lf 8781316786604770230280) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 5435957261) (lf 3211591) (lf 5435957261) (lf 5435957261)) (node (lf 11879637129) (lf 8633895965198249279512) (lf 11879637129) (lf 11879637129)) (node (lf 118210990497987) (lf 136352864600136) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400242012121219110) (lf 6272568601973985820684) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 84022336846697872777953286) (lf 3375481) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 9150404801462079504412) (lf 1450033) (lf 1450033)) (node (lf 114362766885004) (lf 9150639028225121796196) (lf 114362766885004) (lf 114362766885004)) (node (lf 140203907735727) (lf 999900282278887444) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043492070650799079562) (lf 1116987274648551468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437260579116744491030) (lf 139649520484396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106488855) (lf 1103486373048336416) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 6125057710773940551712) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1106053) (lf 69826438225983) (lf 8191237162221244547104) (lf 1106053)) (node (lf 1302559) (lf 963870384875814966) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 9150404814656219037748) (lf 101717107974297) (lf 101717107974297)) (node (lf 8191327264458147414166) (lf 1103496269055787046) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 352267) (lf 3227941) (lf 13960151120) (lf 352267)) (node (lf 8338730055520019054755) (lf 981902375571374166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115624272048) (lf 9371972910223507357750) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967054497) (lf 90169080578056) (lf 14967054497) (lf 14967054497))) (node (node (lf 5570207763) (lf 3539287) (lf 5570207763) (lf 5570207763)) (node (lf 15772000427) (lf 8043744270026546003992) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 126458199326806) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630361895557480490) (lf 828759097855049740) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 48930482233367) (lf 126452897726475) (lf 48930482233367) (lf 48930482233367)) (node (lf 16174686381) (lf 8043744272225569259548) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 1103486371437723656) (lf 14966972619) (lf 14966972619)) (node (lf 132507191877809) (lf 828753600967917590) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1089541) (lf 3260675) (lf 7674737337554715590692) (lf 1089541)) (node (lf 12819095707) (lf 12885426187) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184537) (lf 128654940913716) (lf 136902151184537) (lf 136902151184537)) (node (lf 136903762043081) (lf 1103496271203270726) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 11610988677) (lf 3522861) (lf 118760409858116) (lf 11610988677)) (node (lf 12148121765) (lf 1080989263955099748) (lf 12148121765) (lf 12148121765)) (node (lf 15235342531) (lf 125357211287616) (lf 15235342531) (lf 15235342531)) (node (lf 7181459491) (lf 855785093397463048) (lf 7181459491) (lf 7181459491))) (node (node (lf 29138736029715) (lf 3375461) (lf 29138736029715) (lf 29138736029715)) (node (lf 97318390292621) (lf 9150666008041444212760) (lf 97318390292621) (lf 97318390292621)) (node (lf 972891882211819716) (lf 128658296356966) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1974509) (lf 7305586274501646270484) (lf 1974509) (lf 1974509))) (node (node (lf 101715094462601) (lf 1080947482513244184) (lf 101715094462601) (lf 101715094462601)) (node (lf 1482931) (lf 8043591158634331406380) (lf 1482931) (lf 1482931)) (node (lf 132505178595529) (lf 16442818572) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007251) (lf 7969849206241004863510) (lf 2007251) (lf 2007251)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 12349423658) (lf 11074117765)) (node (lf 106113677910173) (lf 1080973869248479239) (lf 106113677910173) (lf 106113677910173)) (node (lf 69823350956079) (lf 7379562420672666271798) (lf 69823350956079) (lf 69823350956079)) (node (lf 122060489244826) (lf 6493884492663606050824) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1695883) (lf 3309887) (lf 130856380121176) (lf 1695883)) (node (lf 10847144912193109417990) (lf 85772107743256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026930679425286276) (lf 9150620994035402981440) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 195719848296484) (lf 7674737322161552801800) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 702645114753925252) (lf 3375473) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449468967) (lf 8043591149838238384156) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478159274122) (lf 8855491115348650704982) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324303) (lf 828753600833699860) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7969822190145161576584) (lf 11543085063) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 99517816152213) (lf 8412616112101741101100) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586579) (lf 134702523662358) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 130851950936086) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 40133852274697) (lf 3293463) (lf 891817192172601406) (lf 40133852274697)) (node (lf 1335331) (lf 15435874315) (lf 1335331) (lf 1335331)) (node (lf 17114325175) (lf 131953610063926) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 7010438362724686807048) (lf 17114587355) (lf 17114587355))) (node (node (lf 3288604689) (lf 3424585) (lf 3288604689) (lf 3288604689)) (node (lf 12416491657) (lf 8855301930079440338968) (lf 12416491657) (lf 12416491657)) (node (lf 127008023060679) (lf 8486529204579442917448) (lf 127008023060679) (lf 127008023060679)) (node (lf 127008828350631) (lf 7305604284502109274124) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 100615582834835) (lf 3473785) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416605713) (lf 8486367050803601473564) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695823) (lf 9372063007504822370404) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 107762072190996) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944730714125) (lf 12080701492) (lf 15944730714125) (lf 15944730714125)) (node (lf 11437512784544503480342) (lf 9371909854331165917228) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641372183) (lf 16442982432) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 7674593220167616217120) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1597573) (lf 1720444884026638398) (lf 108862389141536) (lf 1597573)) (node (lf 6375612447) (lf 981884783653765174) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 7896071253637961613364) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 1103478677137915946) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1400971) (lf 3260711) (lf 7453376422963449479230) (lf 1400971)) (node (lf 55528894275619) (lf 1035945571099918422) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 9150666024534118629430) (lf 4765294659) (lf 4765294659)) (node (lf 122060287901856) (lf 7305658325498614562824) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 10134659219) (lf 3277145) (lf 10134659219) (lf 10134659219)) (node (lf 15771984035) (lf 9371909843336049639448) (lf 15771984035) (lf 15771984035)) (node (lf 12101460469257547055112) (lf 139652339056726) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407411962027) (lf 891813890684928012) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 48929945329673) (lf 810731504870522904) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953460881) (lf 8634058096983858167836) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 1103500665089097736) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367919390896) (lf 828759098526138390) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 12349390886) (lf 4630585349)) (node (lf 14966841503) (lf 1035933474257108999) (lf 14966841503) (lf 14966841503)) (node (lf 12819259547) (lf 8855401024664405458996) (lf 12819259547) (lf 12819259547)) (node (lf 16711884953) (lf 16443326538) (lf 16711884953) (lf 16711884953))) (node (node (lf 253969) (lf 3309873) (lf 7969930297422576746566) (lf 253969)) (node (lf 15369412773) (lf 1144039658738401380) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 936849886690279432) (lf 15369789603) (lf 15369789603))) (node (node (lf 29138736029701) (lf 3506533) (lf 29138736029701) (lf 29138736029701)) (node (lf 792728653582860428) (lf 7084324429206577840156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 972891882211819656) (lf 131957099724906) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1941677) (lf 7231817312605183361044) (lf 1941677) (lf 1941677))) (node (node (lf 101715631349909) (lf 819740903416971292) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282388643) (lf 100067101294636) (lf 12282388643) (lf 12282388643)) (node (lf 1974481) (lf 1103472078591655956) (lf 1974481) (lf 1974481)) (node (lf 2023603) (lf 7305793441184017317910) (lf 2023603) (lf 2023603)))) (node (node (node (lf 13221798021) (lf 3162383) (lf 108863060230186) (lf 13221798021)) (node (lf 12953329823) (lf 1144024265575612488) (lf 12953329823) (lf 12953329823)) (node (lf 11732417495893667069982) (lf 8633941017687197483062) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 23354621980) (lf 5534689829625983565832) (lf 23354621980) (lf 23354621980))) (node (node (lf 1433759) (lf 3440961) (lf 1433759) (lf 1433759)) (node (lf 15503581351) (lf 8633850929201975492632) (lf 15503581351) (lf 15503581351)) (node (lf 47834058006599) (lf 9150666030031676768320) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074083391570215076) (lf 7969930263337716285448) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 810733705035423876) (lf 3482023) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12819243183) (lf 9371756723147742019612) (lf 12819243183) (lf 12819243183)) (node (lf 15906463941) (lf 8855491117547673960538) (lf 15906463941) (lf 15906463941)) (node (lf 132507192090855) (lf 828755799856988180) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85232590831888008332066826) (lf 963864887317676076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002839869819446395028) (lf 9371846803936382615596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 16442900502) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 87971265249306) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 9740205143286557491204) (lf 3490073) (lf 909834889216999492) (lf 9740205143286557491204)) (node (lf 2886000675) (lf 15704342539) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833759) (lf 8486466144289054965814) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967038111) (lf 828747002958528520) (lf 14967038111) (lf 14967038111))) (node (node (lf 10805715085) (lf 3244363) (lf 10805715085) (lf 10805715085)) (node (lf 96768164659336) (lf 8486403077401597247512) (lf 96768164659336) (lf 96768164659336)) (node (lf 7896134315035445444742) (lf 8634112164368642523208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 7305631306099873546252) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (node (lf 11215908654132681342992) (lf 8633977032190565351452) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747535) (lf 9150666053121420951658) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017742) (lf 122055723565076) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2214830093) (lf 1026919677798285323) (lf 2214830093) (lf 2214830093)) (node (lf 101717107859607) (lf 9150611975841031946284) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 1103486373316771876) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 25233924214) (lf 96767761055776) (lf 25233924214) (lf 25233924214)))))) (node (node (node (node (node (lf 155653) (lf 136905708437688) (lf 972878685319921696) (lf 155653)) (node (lf 86322065875085) (lf 1144013270727770164) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651925158) (lf 7379517383576880857140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653084887) (lf 1103503965503078436) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 10268844169) (lf 3440925) (lf 909835988728627270) (lf 10268844169)) (node (lf 12013838499) (lf 16107266160) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028256) (lf 8486484158687564480566) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610245099679) (lf 7305631303900850290696) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 14026940553) (lf 3195219) (lf 14026940553) (lf 14026940553)) (node (lf 10994466657705893576714) (lf 119856968712216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1646665) (lf 9150639012831959007304) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 7010501415318493364236) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7896026205551489900678) (lf 3441023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751783085) (lf 119857237147676) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 1103463281693196296) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 7305631311597431685142) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1204363) (lf 140204243271870) (lf 93469494558756) (lf 1204363)) (node (lf 6375596055) (lf 1080963973643681803) (lf 6375596055) (lf 6375596055)) (node (lf 106115288703129) (lf 8486403092794760036404) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526426767385) (lf 134704671424600) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 9887652990688889487364) (lf 3244331) (lf 7969885260326791331908) (lf 9887652990688889487364)) (node (lf 10773132750418740527108) (lf 1026940568519524359) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5570650179) (lf 8412616123096857378880) (lf 5570650179) (lf 5570650179)) (node (lf 6913040483) (lf 6494019600652427411464) (lf 6913040483) (lf 6913040483))) (node (node (lf 12013723795) (lf 3178845) (lf 12013723795) (lf 12013723795)) (node (lf 24741897609229) (lf 9150611964845915668504) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 136354072559706) (lf 110514274869385) (lf 110514274869385)) (node (lf 1062978719843958954) (lf 108861046964236) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10330573015638421438472) (lf 10200743947) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1466419) (lf 9150638988642703196188) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540187664) (lf 1103473177566429196) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974899) (lf 891813891356016662) (lf 974899) (lf 974899)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 118758396592166) (lf 4630683653)) (node (lf 35736342700049) (lf 13422362631) (lf 35736342700049) (lf 35736342700049)) (node (lf 12752076954) (lf 9150566944242804670516) (lf 12752076954) (lf 12752076954)) (node (lf 6107586635) (lf 1103512765488545886) (lf 6107586635) (lf 6107586635))) (node (node (lf 1187979) (lf 3506485) (lf 8781650087062056714310) (lf 1187979)) (node (lf 1368103) (lf 1080992560946429959) (lf 1368103) (lf 1368103)) (node (lf 13490495683) (lf 9371909865326282195008) (lf 13490495683) (lf 13490495683)) (node (lf 15772442787) (lf 104462731952136) (lf 15772442787) (lf 15772442787))) (node (node (lf 99516071190675) (lf 3457383) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 8633850931400998748188) (lf 3288719403) (lf 3288719403)) (node (lf 13893198019) (lf 139654620758136) (lf 13893198019) (lf 13893198019)) (node (lf 62129856929839) (lf 7231844334202947633172) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 101715631349897) (lf 10470121500) (lf 101715631349897) (lf 101715631349897)) (node (lf 29140480991253) (lf 7379562415175108132908) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178546321) (lf 1103486372243030036) (lf 132505178546321) (lf 132505178546321)) (node (lf 2040053) (lf 8191246163922941165590) (lf 2040053) (lf 2040053)))) (node (node (node (lf 319495) (lf 3326223) (lf 104465416306736) (lf 319495)) (node (lf 10805813393) (lf 14630838362) (lf 10805813393) (lf 10805813393)) (node (lf 17114341567) (lf 9150485880549023481910) (lf 17114341567) (lf 17114341567)) (node (lf 69825364451359) (lf 7969660047360073564168) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1140957193) (lf 3227973) (lf 1140957193) (lf 1140957193)) (node (lf 12416508069) (lf 98966247473176) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 126457259802696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 7305577262904345001996) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 47830836387863) (lf 3506547) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 8412535038512355262492) (lf 12819226791) (lf 12819226791)) (node (lf 15906513037) (lf 9150621013826612281444) (lf 15906513037) (lf 15906513037)) (node (lf 132507192058063) (lf 891813891221798932) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120407194820755) (lf 1053936877918584843) (lf 120407194820755) (lf 120407194820755)) (node (lf 30239992635415) (lf 128654404042796) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775721043) (lf 16442933274) (lf 52232775721043) (lf 52232775721043)) (node (lf 16712130775) (lf 7674737332057157451802) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 286739) (lf 2007277) (lf 104464342564896) (lf 286739)) (node (lf 87971467575436) (lf 12214919222) (lf 87971467575436) (lf 87971467575436)) (node (lf 9076653868811560468630) (lf 8412535051706494795828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1103486373450989606) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 1138699) (lf 3277089) (lf 13289062470) (lf 1138699)) (node (lf 15235080355) (lf 17046757502) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389089) (lf 8634103147273783115830) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699579551) (lf 87970057289736) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 131951596797976) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852103) (lf 9372062992111659581512) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 828755799320117260) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 13745439023113) (lf 83571943604235) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 131951865233436) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966989007) (lf 1103473177297993736) (lf 14966989007) (lf 14966989007)) (node (lf 202317723713584) (lf 6493992586751244533782) (lf 202317723713584) (lf 202317723713584)))) (node (node (node (lf 1597587) (lf 3162371) (lf 12349374500) (lf 1597587)) (node (lf 12819112095) (lf 1144014370239397942) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280857) (lf 119858847760436) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564384969) (lf 1103490773510832196) (lf 14564384969) (lf 14564384969))) (node (node (lf 11611021453) (lf 3391789) (lf 7969930296323065118788) (lf 11611021453)) (node (lf 15369281699) (lf 1117012563684425818) (lf 15369281699) (lf 15369281699)) (node (lf 15235326147) (lf 9371846814931498893376) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 7453277314084833198088) (lf 6913024067) (lf 6913024067))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1351104630041640972) (lf 8855491081263790243864) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455598217) (lf 131956697071716) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941739) (lf 6051207677487115059220) (lf 1941739) (lf 1941739))) (node (node (lf 119307280507029) (lf 1026904284635267083) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691405347) (lf 6715425585324827770924) (lf 3691405347) (lf 3691405347)) (node (lf 1712335) (lf 1103486371706159116) (lf 1712335) (lf 1712335)) (node (lf 1666396739890462770) (lf 12349259798) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 7305703380186586021930) (lf 11074084997)) (node (lf 10625612834976808763408) (lf 1026930675263766600) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356211759) (lf 8855473082258443518004) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 6051162634893771505672) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1695889) (lf 3424567) (lf 122059750096976) (lf 1695889)) (node (lf 10846928735012479320070) (lf 1144050653250650119) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490495621) (lf 8855464081656258527296) (lf 13490495621) (lf 13490495621)) (node (lf 195719848542244) (lf 7969876220142187741192) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 99516071190661) (lf 3457387) (lf 99516071190661) (lf 99516071190661)) (node (lf 3154468903) (lf 6715425576528734748700) (lf 3154468903) (lf 3154468903)) (node (lf 15772246211) (lf 8855464093750886432854) (lf 15772246211) (lf 15772246211)) (node (lf 69826438324327) (lf 87970862596116) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6789122479188201341064) (lf 819749693805658123) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 169328347742228) (lf 8855301941074556616748) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839151171) (lf 1103512760522489876) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 8781623039076013375510) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1368199) (lf 3211543) (lf 8781623053369664536624) (lf 1368199)) (node (lf 12953329817) (lf 15301959780) (lf 12953329817) (lf 12953329817)) (node (lf 140200686117023) (lf 125356540198966) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913288357382309134366) (lf 5903633718300100444168) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 2214731785) (lf 3227975) (lf 2214731785) (lf 2214731785)) (node (lf 12416508041) (lf 9150404799263056248856) (lf 12416508041) (lf 12416508041)) (node (lf 127007083520195) (lf 139651399532616) (lf 127007083520195) (lf 127007083520195)) (node (lf 13208400238163494748198) (lf 6493929530858903093260) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 84023517438318590189256710) (lf 3408249) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416622125) (lf 9371765730346996776988) (lf 35737416622125) (lf 35737416622125)) (node (lf 129756332376204) (lf 9371999957110039068772) (lf 129756332376204) (lf 129756332376204)) (node (lf 140203773485287) (lf 12349243412) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1286173) (lf 1116987274916986924) (lf 1286173) (lf 1286173)) (node (lf 11437512784544503578662) (lf 8043744281021662281772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641470535) (lf 1103489671583268896) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114783927) (lf 90170691190816) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1138821) (lf 1720444884563640414) (lf 107762877497376) (lf 1138821)) (node (lf 2214846491) (lf 963870381587218443) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297269) (lf 9371765743541136310324) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061571222) (lf 1103503965637296166) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 614411) (lf 3162407) (lf 14497022040) (lf 614411)) (node (lf 1351717) (lf 981902375839809622) (lf 1351717) (lf 1351717)) (node (lf 106115624272032) (lf 9150620988537844842550) (lf 106115624272032) (lf 106115624272032)) (node (lf 14966988961) (lf 6494001586253917896712) (lf 14966988961) (lf 14966988961))) (node (node (lf 1812127763) (lf 3178841) (lf 1812127763) (lf 1812127763)) (node (lf 11745452195) (lf 8412679151501408124952) (lf 11745452195) (lf 11745452195)) (node (lf 44535120437257) (lf 128657222615126) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164155175485482) (lf 7010555458514021908492) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 48929945346057) (lf 128651921014795) (lf 48929945346057) (lf 48929945346057)) (node (lf 106114751766673) (lf 8855401011470265925660) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 1103489669972656136) (lf 16040714443) (lf 16040714443)) (node (lf 132507057660081) (lf 91269531746326) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 872488965) (lf 3293443) (lf 108862657576996) (lf 872488965)) (node (lf 14966579355) (lf 12886040640) (lf 14966579355) (lf 14966579355)) (node (lf 16711622809) (lf 131953475846196) (lf 16711622809) (lf 16711622809)) (node (lf 119311441666201) (lf 1103500669249847366) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 11611119757) (lf 3178801) (lf 122058944790596) (lf 11611119757)) (node (lf 11611185285) (lf 1080989262411497483) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 126456722931776) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 882806691161735176) (lf 15504023779) (lf 15504023779))) (node (node (lf 29139004465171) (lf 3391845) (lf 29139004465171) (lf 29139004465171)) (node (lf 95119232770189) (lf 9372062965723380514840) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 131956831289446) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175177901) (lf 7674521155976508391444) (lf 16175177901) (lf 16175177901))) (node (node (lf 119307280507017) (lf 1116976279532273688) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148170915) (lf 9371756731943835041836) (lf 12148170915) (lf 12148170915)) (node (lf 16174948559) (lf 1103512759985618956) (lf 16174948559) (lf 16174948559)) (node (lf 2007219) (lf 8191210135125922136086) (lf 2007219) (lf 2007219)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 107763548586026) (lf 13221601413)) (node (lf 10805829789) (lf 1080973870792310856) (lf 10805829789) (lf 10805829789)) (node (lf 69823350956063) (lf 105565330604086) (lf 69823350956063) (lf 69823350956063)) (node (lf 122060489179290) (lf 7231754255613330292744) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1302663) (lf 3350935) (lf 130856782774366) (lf 1302663)) (node (lf 12282290339) (lf 7084324427007554584600) (lf 12282290339) (lf 12282290339)) (node (lf 1630279) (lf 9371981922920320254016) (lf 1630279) (lf 1630279)) (node (lf 1099008066820260036) (lf 7969885227341442498568) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 810733705035423890) (lf 3408241) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449600047) (lf 8412526031313100505116) (lf 7449600047) (lf 7449600047)) (node (lf 14027415749) (lf 8486529214475047567450) (lf 14027415749) (lf 14027415749)) (node (lf 69826438324271) (lf 7305658332095684329492) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7969822190145161560200) (lf 11543830572) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101716973625493) (lf 8486403088396713525292) (lf 101716973625493) (lf 101716973625493)) (node (lf 12470404365078690807826) (lf 1103486372377247766) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8523800679) (lf 7231844337501482516506) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 9739988966106397196292) (lf 3326231) (lf 936853188446388286) (lf 9739988966106397196292)) (node (lf 2617548835) (lf 15436177510) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 136351656640566) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 7305586267904576503816) (lf 14967070879) (lf 14967070879))) (node (node (lf 5436088337) (lf 3539273) (lf 5436088337) (lf 5436088337)) (node (lf 12416589961) (lf 9150449835259330035736) (lf 12416589961) (lf 12416589961)) (node (lf 127007486173379) (lf 8634103157169387765832) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 7674539165976971395084) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 118207768879251) (lf 3506553) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446957) (lf 9371810766343270563868) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465227) (lf 9150639029324633423974) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485231) (lf 108861583835156) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1946378261) (lf 12080021515) (lf 1946378261) (lf 1946378261)) (node (lf 101717107957911) (lf 8855419034664868462636) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 1103473179177041956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372063017957162926262) (lf 8191102054232423186464) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1138823) (lf 140204310388927) (lf 118757993938976) (lf 1138823)) (node (lf 2080595991) (lf 1026920777309929483) (lf 2080595991) (lf 2080595991)) (node (lf 12416639129) (lf 8486367063997741006900) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 16443064362) (lf 1777753) (lf 1777753))) (node (node (lf 1663115) (lf 3309863) (lf 7674737351848366751806) (lf 1663115)) (node (lf 29140078338053) (lf 1053959969609433174) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033730115) (lf 9372026953419035902006) (lf 5033730115) (lf 5033730115)) (node (lf 14899937440) (lf 7453232278088559411208) (lf 14899937440) (lf 14899937440))) (node (node (lf 10403094675) (lf 3359067) (lf 10403094675) (lf 10403094675)) (node (lf 8633859947400709554314) (lf 8412697165899917639704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460473106039095304) (lf 125358956118106) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 131407411765419) (lf 972878683977744396) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 48930482233353) (lf 819738704125280280) (lf 48930482233353) (lf 48930482233353)) (node (lf 16174817457) (lf 8855419025868775440412) (lf 16174817457) (lf 16174817457)) (node (lf 1712209) (lf 1103503963624030216) (lf 1712209) (lf 1712209)) (node (lf 132507124760752) (lf 7305703369191469744150) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 7674737338654227218470) (lf 1409392645)) (node (lf 1318945) (lf 1080969473014235200) (lf 1318945) (lf 1318945)) (node (lf 12819194011) (lf 9371909858729212428340) (lf 12819194011) (lf 12819194011)) (node (lf 1117012018962432152) (lf 16443375696) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 647185) (lf 3375413) (lf 8191291226307494019142) (lf 647185)) (node (lf 15369281669) (lf 1144039658134208523) (lf 15369281669) (lf 15369281669)) (node (lf 55530236715075) (lf 139650862661696) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772475619) (lf 972878683709308936) (lf 15772475619) (lf 15772475619))) (node (node (lf 29139004465157) (lf 3539301) (lf 29139004465157) (lf 29139004465157)) (node (lf 1062946280693907620) (lf 7379472334386467536924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 972891882211803272) (lf 136355146301546) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1957999) (lf 7305604288900155785236) (lf 1957999) (lf 1957999))) (node (node (lf 119307817394325) (lf 900805692213133323) (lf 119307817394325) (lf 119307817394325)) (node (lf 12282388627) (lf 8412535047308448284716) (lf 12282388627) (lf 12282388627)) (node (lf 1712273) (lf 1103473178103300116) (lf 1712273) (lf 1712273)) (node (lf 1859795) (lf 7674728322658879438870) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7231862348606289805445) (lf 3211535) (lf 111062083518506) (lf 7231862348606289805445)) (node (lf 88521223381137) (lf 14362001415) (lf 88521223381137) (lf 88521223381137)) (node (lf 11732696719070564040734) (lf 9150449851752004452406) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911))) (node (node (lf 1695903) (lf 3473729) (lf 1695903) (lf 1695903)) (node (lf 15503646887) (lf 8855211858086892765208) (lf 15503646887) (lf 15503646887)) (node (lf 56630687899719) (lf 9372062987713613070400) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820014244) (lf 114358336749576) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 7084369465202851627036) (lf 16040468655) (lf 16040468655)) (node (lf 13624713357) (lf 9150639022727563657306) (lf 13624713357) (lf 13624713357)) (node (lf 140203907735787) (lf 828759098391920660) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671595675) (lf 1026915279751708679) (lf 10671595675) (lf 10671595675)) (node (lf 1098977826827436180) (lf 117659287601196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14698569923) (lf 1103512760656707606) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 882806692369694746) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 9740205143287027277830) (lf 3162395) (lf 936856486981271620) (lf 9740205143287027277830)) (node (lf 3422871587) (lf 15704612970) (lf 3422871587) (lf 3422871587)) (node (lf 9371810785588483047582) (lf 8855401025763917086774) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587343) (lf 7453178234893030866952) (lf 17114587343) (lf 17114587343))) (node (node (lf 11879456909) (lf 3342667) (lf 11879456909) (lf 11879456909)) (node (lf 101166211170440) (lf 8855337958876459368472) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486430125394151096454) (lf 8855473093253559795784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846534) (lf 7674566187574735667212) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (node (lf 11216124826914795126800) (lf 8855337961075482624028) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302214727) (lf 9372026982006338224234) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017710) (lf 130851816718356) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1946329101) (lf 1026919680415924276) (lf 1946329101) (lf 1946329101)) (node (lf 135802102669463) (lf 9371972904725949218860) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110882003) (lf 1103489671851704356) (lf 122610110882003) (lf 122610110882003)) (node (lf 206716307161176) (lf 855785095008075808) (lf 206716307161176) (lf 206716307161176)))))) (node (node (node (node (node (lf 286725) (lf 1121531563521802424) (lf 999900283084193824) (lf 286725)) (node (lf 88521223348365) (lf 864791193341919286) (lf 88521223348365) (lf 88521223348365)) (node (lf 9076653869361651925142) (lf 100067638165556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 16443015204) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 13490069641) (lf 3178785) (lf 936857586492899398) (lf 13490069641)) (node (lf 15235063971) (lf 16643981319) (lf 15235063971) (lf 15235063971)) (node (lf 1441187619047604256) (lf 8634058111277509328950) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612367) (lf 7453205256490795139080) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 11879587985) (lf 3277139) (lf 11879587985) (lf 11879587985)) (node (lf 90068884478223274941366282) (lf 125354526933016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 9371999941716876279880) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 90169349013516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7896026205551422750854) (lf 3473791) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 125354795368476) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449862223) (lf 1103464381204840456) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 7969714098252183502870) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335435) (lf 140204243140798) (lf 828759099465662500) (lf 1335435)) (node (lf 6375858207) (lf 1116992772206690358) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184565) (lf 8855337974269622157364) (lf 136902151184565) (lf 136902151184565)) (node (lf 1549304248486510664) (lf 2007224) (lf 1549304248486510664) (lf 1549304248486510664))) (node (node (lf 9731940485) (lf 3260715) (lf 8191246189211708604484) (lf 9731940485)) (node (lf 10773348923200854310916) (lf 1053962166686400523) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277955) (lf 8633977051981774651456) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 7453250292487068925960) (lf 7181475939) (lf 7181475939))) (node (node (lf 14161207443) (lf 3277149) (lf 14161207443) (lf 14161207443)) (node (lf 26941055082509) (lf 9371972893730832941080) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013063) (lf 139652607492186) (lf 119311039013063) (lf 119311039013063)) (node (lf 1071985919098699946) (lf 122055186694156) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 88520954929301) (lf 10201686040) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691421747) (lf 9371999917527620468764) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884099088) (lf 1103475376589717516) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 811091) (lf 936849887629803542) (lf 811091) (lf 811091)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 130853024677926) (lf 4630814725)) (node (lf 87045020344130017658339344) (lf 13422878792) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11946770586) (lf 9371927873127721943092) (lf 11946770586) (lf 11946770586)) (node (lf 52232909905995) (lf 16443621486) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 1187975) (lf 3522869) (lf 130855172161606) (lf 1187975)) (node (lf 30239724199971) (lf 1080992560946429963) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907571876035) (lf 8412697187890150195264) (lf 125907571876035) (lf 125907571876035)) (node (lf 8634112179769926238370) (lf 7305793433487435923464) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 99516339626131) (lf 3359083) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 8855211860285916020764) (lf 3288719399) (lf 3288719399)) (node (lf 14698537163) (lf 8412697199984778100822) (lf 14698537163) (lf 14698537163)) (node (lf 69826572574823) (lf 7305631310497920057364) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 119307817394313) (lf 963856091224653852) (lf 119307817394313) (lf 119307817394313)) (node (lf 169328347856932) (lf 105564659515436) (lf 169328347856932) (lf 169328347856932)) (node (lf 16174948497) (lf 1103496267847827476) (lf 16174948497) (lf 16174948497)) (node (lf 2007269) (lf 108861718052886) (lf 2007269) (lf 2007269)))) (node (node (node (lf 581639) (lf 3195157) (lf 7674737344151785357360) (lf 581639)) (node (lf 12953329821) (lf 15301640199) (lf 12953329821) (lf 12953329821)) (node (lf 106115691372703) (lf 9371846809433940754486) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364418639) (lf 8191020976244990836744) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 2214731789) (lf 3342661) (lf 2214731789) (lf 2214731789)) (node (lf 11208532105) (lf 100065759117336) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768159698950) (lf 128656283091016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65427854647335) (lf 81373255860236) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 47832447000599) (lf 3539315) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 8633895967397272535068) (lf 16040452263) (lf 16040452263)) (node (lf 15906414733) (lf 9371981942711529554020) (lf 15906414733) (lf 15906414733)) (node (lf 132507192058031) (lf 936849887495585812) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14698143899) (lf 1053936880133685292) (lf 14698143899) (lf 14698143899)) (node (lf 34638307581975) (lf 131952938975276) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1103472079396962336) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 108861986488346) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 548899) (lf 1999084) (lf 7305793446681575456800) (lf 548899)) (node (lf 86321998758028) (lf 12214255627) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115288719541) (lf 8486322028001467220020) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 1103489671985922086) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 106507) (lf 3178789) (lf 13557497930) (lf 106507)) (node (lf 12013887651) (lf 17046683659) (lf 12013887651) (lf 12013887651)) (node (lf 106115691323553) (lf 8855464076158700388406) (lf 106115691323553) (lf 106115691323553)) (node (lf 9371950412022486253726) (lf 6272631650169745866760) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1543675923) (lf 3424599) (lf 1543675923) (lf 1543675923)) (node (lf 11611234467) (lf 136349643374616) (lf 11611234467) (lf 11611234467)) (node (lf 44535120453641) (lf 119861129461846) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 7010528436916257636364) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 48929945346069) (lf 1105931) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953460909) (lf 136349911810076) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 1103478674856214536) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792661942320) (lf 7305649325995941199894) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 1597603) (lf 3195139) (lf 7305793448880598712356) (lf 1597603)) (node (lf 14966595743) (lf 12885426183) (lf 14966595743) (lf 14966595743)) (node (lf 12953526425) (lf 125356405981236) (lf 12953526425) (lf 12953526425)) (node (lf 16711885015) (lf 1103500669115629636) (lf 16711885015) (lf 16711885015))) (node (node (lf 95118293049477) (lf 3440941) (lf 8191291225207982391364) (lf 95118293049477)) (node (lf 125905692565667) (lf 1053967664244621323) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 117660629778496) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 7969786148149640167432) (lf 6913024035) (lf 6913024035))) (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (node (lf 1351106279510409228) (lf 9150638986443679940632) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119310502109321) (lf 136354743648356) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726061) (lf 6493929535256949604372) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520954929289) (lf 1035911486239457304) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691405331) (lf 7379508371979579588652) (lf 3691405331) (lf 3691405331)) (node (lf 16174948559) (lf 1103490769752735756) (lf 16174948559) (lf 16174948559)) (node (lf 2023669) (lf 1071957876451164182) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 96768432144426) (lf 13221568645)) (node (lf 10625612834976674545680) (lf 1035937874518523976) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 35738356211743) (lf 9371981916323250487348) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245001371) (lf 6124949611188743929864) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1302667) (lf 3522871) (lf 130855843250256) (lf 1302667)) (node (lf 10847144907794593103878) (lf 1144050653854679160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907571875973) (lf 9150611986836148224064) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603336999258325028) (lf 8191237149027105013768) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 99516339626117) (lf 3539307) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449468971) (lf 7084360458003596869660) (lf 7449468971) (lf 7449468971)) (node (lf 15772377291) (lf 9371972927815693402198) (lf 15772377291) (lf 15772377291)) (node (lf 61030076833871) (lf 6272631656766815633428) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7969714099905612644488) (lf 900814488306286599) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973740197) (lf 9150449846254446313516) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839151123) (lf 1103469879702585366) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 122055857782806) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1630343) (lf 3227927) (lf 130853695766576) (lf 1630343)) (node (lf 12953329809) (lf 15435874311) (lf 12953329809) (lf 12953329809)) (node (lf 12819292335) (lf 126456051843126) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 6493929528659879837704) (lf 14967070935) (lf 14967070935))) (node (node (lf 3288473609) (lf 3293511) (lf 3288473609) (lf 3288473609)) (node (lf 12416589989) (lf 105563317338136) (lf 12416589989) (lf 12416589989)) (node (lf 118211393167559) (lf 8043744296414825070664) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143526599) (lf 82472767504396) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84023517546408279848181766) (lf 3424633) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 62125695688749) (lf 105563585773596) (lf 62125695688749) (lf 62125695688749)) (node (lf 129755929673868) (lf 9150666049822886068324) (lf 129755929673868) (lf 129755929673868)) (node (lf 131407411994831) (lf 1071957876316946452) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143888236565) (lf 900818890580885556) (lf 18143888236565) (lf 18143888236565)) (node (lf 11437512784544503578646) (lf 8412679162496524402732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470487) (lf 1103490771094913056) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577781975) (lf 828753601639006240) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1204357) (lf 1720444884563640382) (lf 7674737335355692335136) (lf 1204357)) (node (lf 2214846487) (lf 981884783385329718) (lf 2214846487) (lf 2214846487)) (node (lf 12953526455) (lf 7379562419573154644020) (lf 12953526455) (lf 12953526455)) (node (lf 9076770979996205891734) (lf 16443031590) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1155211) (lf 3211559) (lf 15973417070) (lf 1155211)) (node (lf 29140078338083) (lf 1026938371845161046) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115624206496) (lf 9371981917422762115126) (lf 106115624206496) (lf 106115624206496)) (node (lf 14564335777) (lf 828753600028393480) (lf 14564335777) (lf 14564335777))) (node (node (lf 3422740499) (lf 3211609) (lf 3422740499) (lf 3422740499)) (node (lf 129204361715875) (lf 8634040080386325397528) (lf 129204361715875) (lf 129204361715875)) (node (lf 48933166948361) (lf 131955757547606) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900334251) (lf 7305703363693911605260) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 18143619751945) (lf 136348502523915) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607917) (lf 8412697168098940895260) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972615) (lf 1103490769484300296) (lf 14966972615) (lf 14966972615)) (node (lf 132507124990160) (lf 6494019608349008805910) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 130852890460196) (lf 1409359877)) (node (lf 12819095703) (lf 963875882433953856) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405433594008) (lf 136351522422836) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16711885001) (lf 1103503967784779846) (lf 16711885001) (lf 16711885001))) (node (node (lf 6346382602072256233604) (lf 3211569) (lf 130855037943876) (lf 6346382602072256233604)) (node (lf 15369347237) (lf 1117018060974129252) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 128655746220096) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 891813890416492552) (lf 15772459235) (lf 15772459235))) (node (node (lf 15944596496389) (lf 3424613) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318390243469) (lf 6641602571436743295004) (lf 97318390243469) (lf 97318390243469)) (node (lf 936859236700815496) (lf 136354877866086) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941733) (lf 7969669061156398088212) (lf 1941733) (lf 1941733))) (node (node (lf 119309428007063) (lf 1143997877296545816) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170899) (lf 7084369473998944649260) (lf 12148170899) (lf 12148170899)) (node (lf 1712329) (lf 1103464382010146836) (lf 1712329) (lf 1712329)) (node (lf 2023651) (lf 104463671476246) (lf 2023651) (lf 2023651)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 7453376411968333201450) (lf 11074183301)) (node (lf 106113677910169) (lf 1080973869248479243) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823216672815) (lf 8043645207327418089526) (lf 69823216672815) (lf 69823216672815)) (node (lf 120410617757850) (lf 8190984947447971807240) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1433735) (lf 3375425) (lf 1433735) (lf 1433735)) (node (lf 15503515811) (lf 94568200896536) (lf 15503515811) (lf 15503515811)) (node (lf 47833655337027) (lf 8855491103254022799424) (lf 47833655337027) (lf 47833655337027)) (node (lf 1099008066820260004) (lf 108860778528776) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 810731505810817156) (lf 3441009) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702699) (lf 8486313007608072929308) (lf 11879702699) (lf 11879702699)) (node (lf 15906513099) (lf 8855464095949909688410) (lf 15906513099) (lf 15906513099)) (node (lf 69826438291535) (lf 8191102047635353419796) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269787) (lf 11543085067) (lf 1269787) (lf 1269787)) (node (lf 1098979476296319140) (lf 8633977040986658373676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698602707) (lf 1103490770423824406) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 7305631313796454940698) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 79791760533807327459983364) (lf 3408153) (lf 12752191550) (lf 79791760533807327459983364)) (node (lf 2885984291) (lf 15704342535) (lf 2885984291) (lf 2885984291)) (node (lf 17114325151) (lf 139650191573046) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 7969669054559328321544) (lf 14967038159) (lf 14967038159))) (node (node (lf 5436219409) (lf 3162443) (lf 5436219409) (lf 5436219409)) (node (lf 828759099600830600) (lf 109961363914776) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127008023044291) (lf 8855464086054305038408) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941351) (lf 6493974566855176880140) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 118208171548823) (lf 3539321) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695672337) (lf 109961632350236) (lf 62125695672337) (lf 62125695672337)) (node (lf 5436465223) (lf 9150666050922397696102) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 114359142055956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 18143888187405) (lf 12080734260) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015777091751) (lf 9150566939844758159404) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 1103475378200330276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 91270202834976) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1204359) (lf 140204310257855) (lf 130852622024736) (lf 1204359)) (node (lf 4228112411) (lf 1035927978913873974) (lf 4228112411) (lf 4228112411)) (node (lf 16711622839) (lf 8855301945472603127860) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 1103490772168654896) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 1155085) (lf 3326247) (lf 114361960628286) (lf 1155085)) (node (lf 55528894341157) (lf 1080981567373705302) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570601027) (lf 9372062982216054931510) (lf 5570601027) (lf 5570601027)) (node (lf 14899871904) (lf 7674593206973476683784) (lf 14899871904) (lf 14899871904))) (node (node (lf 12013707411) (lf 3391835) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 8486529178191163850776) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039078920) (lf 126458467762266) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1071986469458690250) (lf 12349177868) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10330573015638421454868) (lf 900803497418096664) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16174686353) (lf 8855464061865049227292) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434569) (lf 16442785800) (lf 62127843434569) (lf 62127843434569)) (node (lf 132506990543024) (lf 7969786155846221561878) (lf 132506990543024) (lf 132506990543024)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 8191246172719034187814) (lf 2483134469)) (node (lf 35736342749209) (lf 1116998268757737479) (lf 35736342749209) (lf 35736342749209)) (node (lf 12013887643) (lf 8412697181293080428596) (lf 12013887643) (lf 12013887643)) (node (lf 1794139) (lf 16443441240) (lf 1794139) (lf 1794139))) (node (node (lf 385055) (lf 3391797) (lf 114362497499206) (lf 385055)) (node (lf 99517413499013) (lf 1053968765702455398) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530236715013) (lf 8043744292016778559552) (lf 55530236715013) (lf 55530236715013)) (node (lf 15504007363) (lf 999900281473581064) (lf 15504007363) (lf 15504007363))) (node (node (lf 10182728842672787832836) (lf 3359079) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1062946280693907596) (lf 94568469331996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1663051) (lf 139653681234026) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7674539170375017906196) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 101715094446217) (lf 10469212167) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466531) (lf 8633895976193365557292) (lf 1466531) (lf 1466531)) (node (lf 16174948497) (lf 1103475377126588436) (lf 16174948497) (lf 16174948497)) (node (lf 1859763) (lf 8191237156723686408214) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1105927) (lf 3244303) (lf 118758665027626) (lf 1105927)) (node (lf 106113677893785) (lf 14362402902) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575607) (lf 109963377180726) (lf 12953575607) (lf 12953575607)) (node (lf 52232909938767) (lf 828743704423596040) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1695919) (lf 3522881) (lf 1695919) (lf 1695919)) (node (lf 127005875298467) (lf 9371720692151699734552) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687883331) (lf 117661166649416) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 118756383326216) (lf 1892455) (lf 1892455))) (node (node (lf 30238247673875) (lf 3359091) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 7379517370382741323804) (lf 11745452199) (lf 11745452199)) (node (lf 15906463885) (lf 9150666044325327929434) (lf 15906463885) (lf 15906463885)) (node (lf 132507192090831) (lf 96766955749396) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10537361555) (lf 1026915282100977708) (lf 10537361555) (lf 10537361555)) (node (lf 1098979476296204436) (lf 119858310889516) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14698569875) (lf 1103472078994309146) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 972878684917268506) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 9731907717) (lf 3195163) (lf 972885284000301124) (lf 9731907717)) (node (lf 6644097059) (lf 16107044871) (lf 6644097059) (lf 6644097059)) (node (lf 1581121) (lf 9150548930943806783542) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 84671522357256) (lf 17114587295) (lf 17114587295))) (node (node (lf 14026940557) (lf 3178833) (lf 14026940557) (lf 14026940557)) (node (lf 101166882275464) (lf 9150485864056349065240) (lf 101166882275464) (lf 101166882275464)) (node (lf 8486466154191170060422) (lf 9150620998433449492552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846502) (lf 8191075021639542636556) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 6715326495144419672198) (lf 3359103) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11216124835161333678096) (lf 9150485866255372320796) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375989323) (lf 9372063010803357253738) (lf 6375989323) (lf 6375989323)) (node (lf 8855513644349823500462) (lf 7305604289999667413014) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10477894764999764770828) (lf 1116991672695062580) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015642841239) (lf 9371999926323713490988) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748167) (lf 1103490771363348516) (lf 119311441748167) (lf 119311441748167)) (node (lf 25233924184) (lf 882806692772347936) (lf 25233924184) (lf 25233924184)))))))
set_option maxRecDepth 524288 in
private def p39677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6be035822b035e05fa401c73b067918ce31987e5100522de1a480f309020dea451c8b7114548f639d8568a3f747ec22e450380de140a496c5d70cad234e49688d291fb235447e523b90a621f64bc887ca3cf023c0748327007e028244ec01123ce227291cc10f031605aa430c4a709a514b6027852c859f019416740c390c2030a91bc6390d4148d6085858b01c148ce08592318b1a03828ddd1bb014948be1c480e0a45b0e2c070486992a221a2915c6930c2d48a64748846a44f238446f8488a44b107420251a98dd225844a0518d869a463247cc97b11f123b604d835701c1217e1cc80e090b7030c8d4816c8013030c42d885f12f225a442388ed0012138a2a9c09d0aa523fe47f85a2a44701b41ac80e0a44316ec3cf521f8f121692004c00900f148761f38004a42b48542a9521b806a029290cc84b1149485e2ba80610942143c272521580460382909c0fd0f3d48462df80e090cb2194061520f8186216c4bc884700f14836030819102d9482e42d80c2a4130e7424b518fa31e0b3a8fdd1fb018525864be89610f5948060309200a40f212c45c52058322480e076807d80c201f2900c03900e947fe0c880ed068e00128fec061230d4676240837e800b0184002892d113a0b34006800723390016030884f10e600128fdc86111a32544468488190de22028d0c0110186468441748a9925a22a28fcc06b0472181c0c048e592d223928fbc11b23ad23c646a88f0a37746ec061485d90ba030a881c0c32206168a8fac0c30b52440e881885aa3e70d743cb51f1a3da1222123d1d1048d21664258856860b024c1824337915224b442c4053812e03f419b8052a3df09b435051ed92de236a41dc83b120547ae61991e9961604e45c551e7925a20d28f2c7cd0ff5247e4be891e92df25c44b7486390c6030a8f1c911126226228f0c18b0791477e1718404a2e345c41e351dd84ce125a8edc5bb0f35469e07d91a692ff26044bf9176a3b3163c07051b981f246e28c2c0c9019e46128ebc06b046e0fe40bf51d5838a12340808270a3a70c1c06191a1114522864bc88a0913325a444c51d19116212e4b4884aa38701948e151cf80c6030c8d48170a39b12a42b851cb811e0c9c05251c9878e471e8b887faa38b228c45b837ca253012c89451c3806e01d28b9d1730ff521564bd8854a31346241be51c1a1ce24ca029c053016d46fe4bd88a2a37b099c24c51b380ca46ca8ddc85b12f2214a8dcc097009202da41dc0c3107621928dbc85f018523be44e892d11dd46d62c9868ea36709ec167400580ea00140b551b181420dec8d7c855116f25ec45b51ad813a46ae2c480e0917722ec061486f92d221ba8d4c86f12d2217a45dc861224e05aa41bc8371175469e04b8207230921ae4bc886aa333018c01c80ed0322461e03a80c3230e211a896d12d06f522568cc8894a34b08740b551a392f2225243fc97b10fd23a64bc88e8a34325ec42e4887910e09228cfc11b02fd21c64388951113546760b58075233721ac8ccc979108d465e444886792f6219a88ec09d2239465641b889ca327099c34f5191930625264be8948a31f2274061883710c5463613d82cca3170dec8c4c0c3116a461e4bc885aa30b014405b4959930e1e3441fc83f12b1460e32e869ea3031f344228816a2ff16742b450eb8f9a43aa467c5b70f2d210e3b18824851b210c467428b85160a343e14845908a25fa8bec179081145ee0558570a2f31f3c3fc51778f9a20628bac7fd22e70f248b8c96d117f25f445f516d8f9245b241ec96f107a236c2414845908a25ac3fe516f86d6120a8b6c3b107b120163e28804a2d71f343fe51698fb220628b2c14b22c9459e46b88c9930223228b2c7c5076610b41ec48c19182121441e88daa2c725fc4c088bca2c30e9c1e4515f82ce0fba4b1c9630f5945763f0882490f719f41d04841908221ea48ec9811239456e3e28802a2b3099c3505157907a23341f7490b9302242a8aac443088a0efc18e515392e223021d0c3a1071a03828a8c02b005a1b1a8a7c0ab04ca08328a6c29106c60c728a5c263015608328a4c1670bed451e3d8880ea28b0de41228488a2870d7c18e51418ba644fe260801111c625e4416513d902a1e2c89dc97f1302254a89cc7d908a20fb289bc443088e44d604d828306c20c72899c465088544c604e8591095e154a897c7c908460f5a896c89512f222d2895c50d1dad44a603481010372022a893c95110e144961d983d6a247026c223512181a603640184287850a0a1c3e146138fde184c037859109f9447e037859109f544762c98552a23701a408481c70a62022a88cc101045606bc13851178f2e1e7c1ae91158b360382889c1210bc144463db87bd0c2920263f18808a21f040403481c70a5e022a886c1a72217046c0a9480b8c6e202a884c7c51015441e3e287e1100d441608383a2a20725e447f510186ba1e0a30cc6190f72184a87fc58b00de148425384fc8a5b01a4082852d011543f62c5852909f543ee3d9880ea1f31fec36690f792da24d64be8934a1eb1ecc879c73b101d43c63e087b9046208cc20350ef8cc6192c2c08814a1db16c42e180e0a1d71fec40b90e992d6439e4c0897ea1cb1f4431187fca1c704ac0f550e18fa61ff286fc7fd21bb1e941e350db86ea1e4286cc28906be0b8286bc3750651) (ReplayFast.packedGroup 6 0x752998c5c10d414cbe1d3845107dd4cb649788aaa657153c32b532984c21a6a993c313088d1c463a08710a64b02b42b653238d6e1c7a990c26709294c7e2a78650a63b152c328531b8d7600c298cc39d09314c5e3e39244a62b12ec36552fd8ce64bf2989c4650925217e04a80930e210e1e1c3885ea6234c1c34f530f83c2194a986c76b0ed2038498385c70d3d4c2e3b580e0a61347b4242530784ca09540705305847a1a7a981c37506554bf62a792fd0ca14c061b4877ea5ff22cc19652fd8f66486a97dc44b09094be61898720a5ef070c10552f586261102979c28306394bc604a809325d14bbe4b7894aa5db0e3c249481f903e110a975c58d24214ba63538712a5cf025c07d80e0a5cb452c070809704194b8e253852309f547368e68552a5c313949148078a46308bc0849230a5bf21ac42952dd8d7a1c7a96dc35d0f26163c3bf52d9813219f433980e1003e07aa96bc68125ab175c32852d38e7615ba968c64d21c54b3e35e8780a59b18e434d52cb84460f9c0b552c98bae19bc328460f894e183c93952798e5649e28e2c32104ee4712963c84700f10ff6305852703060ff493652c5816a0832961c03900f149de3c192770f01490636292408ddf1bbc37a87c2a58316e41d152bf86b60e8a95ec6790d314aee116827087fb0fd41fe92b9896612c43e152b78b1613f295ac5270a014ace08d81a902a54ac63b48822a55f01bc07052ad84ea480444a82cca5570ec41eb52a9908e4a9e2bc88f6a54b01ac11b80e0a5471fac33c8826a543214494fc9030b514a6e115929aa53b08e40bf529b892206c4138529986ba4a1c1d152978e5a1c9294ac6b70da94a4e39492918eba1c8a946d28d08f91e563ca880ea51f039401a807483b304540ec421f843e0762946c3b9088d4a2e23180e0a5130d6c11d9232a50f1ccc407528584764452941c7830f024a0635e8724a4ff126c271475f8ebe038293ec11b030d491e11b806b248d222612480a310aa222293dc4ad09a549c62cd9270a22b0da488a52798d6e1c9293bc6bd0e0549d63948724a3a3474412452738b2e13ea938c82124c90cde1918336a4df134c39b856ca4db162c27d526b878e22fc46c8482a24f05b48938832a4d3195c34743398672203a933c7c5101d221e47b8886a4cb0da43c1526380560b0a930c13f24bf21a4419525d8e4a1adc36282c2a4b7129c28152598d26456a143c2870585495e4258078a4ab166425384fca28303bc28c9140a4a71f243e28436a4a3249445e524f8e5e0cf2926c237023605fa91cc6a521f148d62dc879ea38b0d148e28306a4371cb4407520d90420da423e520b89961cdc8a386d4a3ff212c03a51bb8e5e0cfa19bc0a1066e0c1a8d8d19b00e9469690c8078a33b237c24244ad895a12ac3e15199844223da8c7c075233646928a0c7890af61692895c7eb0cf2208a891c8c911792606074803f064e260288cc3d5116b015c0ab440b81d20d1c01f8275064e0b3444b91a310aa22d4050837b03da11fc88c440388061eec20548ef91de13924c0c08f236125f604791ba92f701948c749798ba245024b8c2172331184e309861492d315e42d44967869246724b2c0992245258e10b923892bf01bc91a495b842e48324a8c21723fd2536047921a928f1464895480b8f8a202a03cc06100f101d6030807480f7018403d407780c201da0ecc09103b10b3603282cc814b023c052430781260c1a0edc09103b5139603384e48143023c0504543812a150a271c06709c5139e03384e685a3019416842d380ca0b4a0b8c06302e105b6031816c82df018c0b7416b80c605aa2a0c0950a81028e04780a28613024c18446338f8a18ca4a1c97112c524de4b88942921f25c448748f392e223ca466c971119921e64b88878926325c449b48ad92fa22b2441c97d110520c64b48830923325a448c489392d2224a47bc979241520b64bc882c91c325e447b48df91c2237a463c8e1118d22ce47088b2922324c4488494592b6253249fc95b128924e64ad8938924b2604492492f9302251a46ac981127d175646a85d492572354497490391aa240a473c8d511cd241e4a88906920b2544482492992a224aa48dc951123522364a8888c907325ec41c482f92f620ba448c97b11211eb64b387ac924f25943d6492592be1eb232dc9250cb52426494865a920f249c32d45d592121752482c9070ba920e648285d4802320e40084835906a0042419c833002120c64188010905f20bc008482d905a0042123c0ed00c2091a8c6c0652319469608a80632349475611691d4a29b026c8a651438136450a404c7c5101143f603790fc8daf1f1c36b43db8f920f6a1eec7c907b90b8603682e0863b026c18e44fd80de13f20bfc06b02fd06160358184830f01ac0c3408b80d2022a05bc097016d060e0358182830301ac0c046d58f8e1b5236ec7c70db91b663e386d88db71f1c36d43d98f920f621efc7c907bd0f5e3e483d6900f1f1440350e38132438a0f5c09903d513fe03784fe8a0301bc28044fb80de13ea8fbc1ab23ed492e3f1915aa24b1f24892511f895e447a887c04f221d436603690d8a4931594407524786d24762922c737101d490e035822b036205fa8cfc11b02ad091e1238074834f08ac03581a7233d490636180309163256c458523f83da054a8e1c0ef2385)) (q (ReplayFast.packedGroup 6 0x51e63168699255e43b2a3bc7d11a2d51d62de9310a8e747342b65471882e1252a37c181081951b613785bd0d3d51ae29f870ca8d330bc5c38139160d519e2dd86a0a8cb270409c89f2a8c701ac0c0802501c151864b689350d95517e3b1945d8fd2208aa2dc7f30f8551663f39457883e201aa2ac6a70d95514e209916ca8a31fb42348826a89f175c32893530c3551363d287faa89708b49d254498e1a464440a544788622012a22c6b50da9510e3f98610a8831d049a8c6a726a21c32a1fc73f0d561c32a1ec73b016a0cfa267c4c7099e00c2a1dc45109094a0604e809b250150e6249836b0f1950de4988956a86b1a9c3669345a68a24f2a19c2b307bd49be04e809700520054937856a90871fa4421543188962092786c3271e1950be04e80990ca950b63f18804a85712848d053f38c5e4fcaa14c26d0931509e8738816a82f027404d9279012e00a400a872d282d509632e873d10514a463949290a8471cc44075421873a1e7a9ffc09701324ffaa0fc7250e4e1ca43c1541d8e7a205aa0dc2bb0dad506631a8614a8171ccca0554178ade15b42db84d2a82b1f4c87c54138d9a504649c88c2a81f0e9c09c83c8a81b1c2c3c65405812e02641075029812e0264a024f15864a0c8478a4f059e0a0c8c814540b813a025c2dd856ca8131a9c3665407813a02643398654a80b099c10649c5938a269c09c89f6a2bf1f7c8af54038e6a0cfa948c09d01364a42a00c7d32801455e8ab8984a8030fbc3fe828d12ed24b604e809912594ffe12f820ca7fb1f2440753fb812e0264130820ca7f316dc35053f7812e4fd604c820ca7e71f944034ef583ee07bc77a53f1928626129f7c6790d394fb63ae879a851f0a3c14887c2a7d7024c1a28862a7d3019413a882ca7cf056c2a953e5812a15fc47b53e386a2089c8db4e4b81d203cc72553e184ea0a929efc14d07bd4f763ea8816a7b7041c9ecc22d01c1156e2ad880ea7af041c9eac22f01c14f4e7b385151ec54e662cc8500a473121446c88db117e47de4b790de8c1b013404544b3a77208b413891f7273212cc30687eb1045183611684370766112c11e847d01a2035c1b2835b06c2111c10081df07ba0a5415c82ab05660aec01892390c1a4f3639987988c1b18349e68d3923ca25dc46f848519694f363e793cd0ff625b44bb893511be4dbc2428cd0a79b1f3c3fd90eb12da25dc3a3893511be4dbc2428ccc8c1b183469b52398fde1afc37f460d9a8a2fa465d8d410e8e4f32259c43707661f24116844b0cba19e434a869308fa203c06880d706b60d843ce84470402077c1ee9243052a0ae415582b3057600c42ec84b30c2e1f2c3f7872d0c1a48e469b8d451a7a2fa465d8d410e9a4f3291cd2390c4a2c2c5848b070d5643e24bfc97f12d54f4686990450dca43029e7c6a721f14f361ba906ea7971b4c9dad0f70ff548e63fe896b21ce206469c92391a6118366758ce52472338a259c5d90c1a12cc3e15399a77210dc1d9822d04e218b49e586790d2a11f406880d706c2111c10081df07ba4e6415c82ab276a14ea9e5c62d279616c434c53cba55e08b49e393a501a2111c10081df07ba490c15c82ab0c324ed62758030a55f01ac9da51f7845a4ee421b83b306d2483423e87eb23ee18b434c858f278e007403592aea533175c98751f7845a0da423e87eb241a4ee421b83b304e2112c11e896527964c349e385990eee4a641ee91f7028e08040a791290c36111c2ec90d900620bec18783a2a5330aec94c53cb941a28c452389a3151218949dd53c58d4e1b4294cc22d06d211f43f587c9101e4834396873b25324f149e385950b1e1ddc9e58447226e43641ee912905f54f2e3e4820104060f742b593c980b649ea9e3d3a501c2026422353c580d601b403780d90c361dfc9e1c7bd0e054f06977870ea77f1e349dec83f12e54eee98490e0a7731f949d753b78d4a1aac646539985e60f749cc52af88ea19e441186990c32163c95753b580de18621f9c59910450fae1f587a507e54ece1908304a38b1e2438591c4a7631be417041d9843a07629d7c62f22b546be01f91aea75b00d405153ab90b202829d4c7370da94e9e022813ea74b026c1b080e0a7471cb439053a1878200c29cfc82f1091216e031885aa4334864182539d84f60c129cdc05b00614e6621b93978fca456a9cac101038e022a9c9c6bf27231fc43e1538f819a032c4108780a71b0e5439d938b815a0cfa451c34506f6228c1825389868a09dc1908306a35f0c9c05291af06f94e1e1188123030d4e1630193838b2e14029a9c59126a510563f38415100d4e06387937f88964df61818440a6f7454c46d537988be0ee422053778cc61d4c40a5375816a08429b8d37109314dce2cd9100885b10b41ec5371a5121a824acc959102d4dbe35286cca6db1bac9b5c8d512654da631d869ca6cf0e3c24c5365886244229b1c14b07b14d8615983d682b7175c329415582b6005c0aa535f8e82205a9aec427089612529adc36108f94d663e29286a6af1b2c351871ea6ab1ca44075353895e13f29a8c6cb269f24c44a5534d816a0d0a9a5c7310f3d4d264a788b321ad4d1e8ad87b70dad4d1646383c6a68708f434e53418a9e4b2299fc3b3088d4cf6047809326054cee21283dea6731fcc30d5337873a1e6299ac1070d3208bc88b53338112) (q (ReplayFast.packedGroup 6 0x155c34b8225210a525c800873b0e5a02542bf80ed063a41441a69186932b473c01d8515107600147dd806f00d6007c00981c31f8e42fc1128697203603b40c88075109a223491f82489323265c4c887ff12da1cb44a492f11329473e373883b1f7f01bc8544d9b92e61ffa41dc50f0a161b9c858850b0dce20ec002850b0dce1a5c6cd81912029366e373806f29d60014373850b1346070c7b948758cd624ac43a483b80d63f02373cd9b000a14143738505205e20ec7df8f76801b139c00682c9239d20eea8a80690a1e39a22d3c83b0b4d545603795151ee9545e13a82ccaa2b366c00285050dcf070c37355098e8e1ba2a83c06f00d61ef43db861aa9db1d1c22893dc9b3714148178fbf1b3538be72f8f650a1e3d9a6cdd0931b36143ca674d9b80de42321f4c7c10f76186a1f2c7d10ff90016a838505217a38bc037806d208201bc0358fc71b3601bc83490bd00de00140ca9508800b0d1c85e80ef1f760894a76865d255e00141f483e52a2a17a44d4843508522a848b989f8aa2b01bca84ce35101e158486054eda9da42f2a80c06f00d23b5a6cdc06f00d2366ca8094ed1d6e3af46c885091f7e3ad2a80c06f2a025424288850f212154268448519210d5416034950f2a09366e6cd8fbaa18342a428b90c09b3714140379509205e366ca898e350a2e38b2a89c50b0a2242caa88ce330a2a38b2a84c65d2a121a72a87c5112a1d541e03780692a22251ca8995071da5544e2888edcaa235444a879506aa2301a476f550f8a1e432aa84c80f01ae031c24886990f2a533639d83a29f773eeca6695090a1e1444865950d8a0a38be28585111c5e3efc8594e2fa05e38baa85d011101d54267dd94cd00de53f47dd806f2a1243028d9c34d23655426a66851700de42a471c8fbe94832b2c1ba8a40aa0f01bca7e54cd9f7601bc03494cd1dae01a4a82cedf00d2143476e550392fe4792a80c06f00d23adc75e850d1d755266a4c8ed6a9cb1cd440754cd9f7642f60348edf217a01bc0348ed700d252662848ed09b3701bc0348d9b1b2e14246ca50bd8a0a1584817880e849b064c10b824ca1171f4c83ed1c722c140be01180130f8e134a7dfc561101d3eee0348fbb1f7e1a447704fbfa99a3eec7df850500d240bc283907d03863b02373d0110dcd41f603486e720223b42818c01f00261f240ab502f9f7640660348edca02f0784a43500f8fda52627dfc0691f7601bc76b4fbba99a3eec2858515097601bc0358fbf0d221a5c8458fc52032070c0c889a29f7f01bc035801f002653a485e8fc303861a4c0ab8153202e0f540f680ed0322085c85790329f775334a7286911f76070c849806f1f7b143c8464fbba99a5394348850500de008c0098fbb2a02531483e4fbba99a53943488693201e3efc076850500de01ac00f801302ae054c3e483d503da203c8088fbd0a1e3eeca81902e9f7b03b40358fbd2062540e10b90aea023008c009873709a5403e282806f0046004c80795032006143c800500fa01e143c8085501aa02134aa81c4d30386540639b86e6a9cb141485a90138046004c80950afa3a248027dfc5050046004c7df9013a62e134a7dfc06f00d63efc28790a71f761a4ca724fbf9f7e42bc7de8693032240427dfc6910d2e3efc0c89012a9ff22fc8b054fda17e146486054cda99a53ee0378f74a99b533428785111ef23ddc3488f7a84ff09fc13e8924a9f31fe4a7bc92512d553d635a86d6a9e71ef43db86168dcf007c00993fd02ad045e1a3805f10ba218ca44882f232a1b9c371811702320b34492815f12d61fe44da54f186a24872382c8bf07991c0638287b70e0153be01a9186a9db01bc84a851121193ffe7d181911ffd53ae841850b211953a68438fd78a1641f277dc5631e3d3bce7798fd703e63bea779c1f703de3bcaa73c7ab0f4a17d2a72c191201d538e3e68814a9c3153c38f54df8e7602d42b854dd84ea5222a6dc7330f2d526e3f4949aa9b327ac4ff829f156d535e45f83c6a9ab1a9436554d3853e1b4aa68d4c51d6d533e0348ec0a99b01a473454cb883e52a2970c00f000e4b82a64c06b00d239e2a63c0691d1952be0358069295d057e0b1815f23415316287851520f1530e3f3841b1009530639c880ea97f01bc034853aa4d70e9c93554bda4a20f1aa5dd34526dd481e903837ca973112c20654b78fc2456a967c703259e1c12a5ac7d50e8e44f2a59cebd032639c2a57d4ad295e397c03580692963062c73854af80d652b40348e82a95b52b40c881971e6152b67a1818d1f0152ae0c68fa6a00f064480350d5a1861b9486a54a980da01ac3f383b90811529e2289169294b120ca51c8df1315528600980210e6e1cec161549f83c2082aa4ec36b05f5526e037806d0ec61c12a32d46513455266036806b08e60ee4206549780de01ac0348fa51d6e0644800549580da01ac1d88408a9271f8421a8804a92301bc036948f8d6a1c0aa46c7e11009522e036806b08d2100aa44c34712f5521e1dc8442a4af09d4480c353059d168e2d192571201012602480f9011523962ba85410982239447d5485a24213f2a41c6bd0e4d0c1e3b786bd0df908763f6882482e300fc1a78277064a20c44528306822b087408a8170a90303ec10180b6a8ff1764a3ec4b70f854b5e2a392d6a8f74c243ff5477a8ee1f4c951847318e5) (ReplayFast.packedGroup 6 0x136e4448efb014a264c74980bf132207240c48005021e01b4034805f09ce3a1c74e8ec91d5a085c24d804501e60d1c26d887f10763a9c21e8e351cf919b610b80f310b5139e44489911df602944c98e93017e07240c480051dfe3a4c0e4818900d21a442738217044a3a2a273cf01101e035c034802125a616ec396831d1d1a01b40348ea3094215f4034805f058e19b472b85f309cd3c06406856e9dff15f4087806d00d21a449248d9d1b1236346c78ef7844a17cc079834710b53a4e749809500d2156476c4e93811e01a472c44db90da136c42e4993814a00324c6c30511524faa26dc4db02d902fe05289911112001400680691b3e02fc3c98ee300da01bc3808069021e01b402f82ef1d463b4474986e50936011413a8993113a495a05fd0f301ae031c21783a2814b3bec4c881c91112142c26b8f27014a158c80a40a59e4e3bec4c881c900da3fdc7938889000a00dc77d8991021e02940e4818900be3c0407280bf05de3fb2052cf2709ae3bec4c881c91112001405280e501de3bda052c1c90312043c7fd91c3108e21ac4c680a50d223bfa052d1c31092215401b80a5021e470c423886b2596212442a803701460c8c0f98fdb201a10f47fc4f2789ae222428580051df6085c07680370312043c348903500823f944c68f269e43085c087903310de222c12481f71e4140d60768563236240ce4c690b49fcb03b48d844d79fca222205fc08f04ea02fc90084d7273d02fe13a808f01ca4804423886b23464fa40b684d9017e0b3a7f2c50f0a1614148588e3d2a153c962f087c29df72224a828efb2a1a222277dc889217a54124c8c00500d2264477d8f25031a063c75e4f259df6222403580691ce214447d44efb800a04bc4c894af00d222240358efb1ce2143c34b94aa9df72644002818d299d264603489911d810b1e01e808f021e085c37380e710ae214c437883111ee0b1c0b54991911201bc287899101ca53ac77d90929323001401b80751112143c002803701ae01bc036806b00be0084423884911c22154a75903b1f5a424c08785550ac6423c78f857d0942150c052883b0e120c7c18e9052931b08942f9816c911301bc846888900de3c94834898d1fca2224002950113220634077806f00da017ca7e8555208242e41a391c3108e1a54861822527c92636002950111121a5c4c64fe7864e09d41a389811fce11fc42b889311324f8416683c307c210da80cc567101d3f9e19380a0931b07247928991031a2634349818d00de01b402f9041217e41a4861834701e2470c11292a89fcb2224a80806f21821a5c7dd4fbf86ea1222792d1cf09223c927ddd0a90a2a42fa792c0d7018e1ccca664e4b844653c2444c88900de406a444d5011112001407680371c962642791c197006e395610b824691132224a808005032e03b4063806f00da01ac00981ed03ee07bc72a903d1f863c8c7f28217016e0c7c7928053066640cc82c920104ea0d3490c4f2580d601bc7e1806d207a419c80c91c3243a211c84e88a1087a4e7482c4e5580de01ac7e3806f00da410400281ed1f7607dc0378f2501aa007c0f588892a0200140638013016e3f9c02983330a2a01bc8288fbf0aba413481a905b012a39527dfc5151f7d414603785790aea41342ae864f214d413603790b89fcf085c0cb80ed00de4064828904d1fce15d485c5051818e004c05b873b00de1574a88880ea09b024c04a9057087a487484d501980de0d1c1a8834d20c610f48264fe7842e065c076803700be461a7ddc1ef00de3f9a72ac34d12e1392e10b90509c93193c2b64e3583de07626f1c21701da4142444c889042e2646035806f1f8d2226a808005032e03b401b888923fe222a444d501000a065c076824900de0014a80888903ee3c92444c1ef03da01bc06a801f0ac622240f589911c5a49224c8c55900de145c92487b31c6a1a44328488980de378c92446e783ee1b9a41dc09304f620ba373c0e7014501060fb8888801b01bc0348ed71da2141c76e400590761b9c002806f00d2003476b80691da201a4020892b8d2e3a32020c5072031003641d80691d8220ec03780691dae3eec32e823d107653a434f8069008215940068e4891e301bc03687ef0e05010641d8fbb00d601a402085f31cf101067dd865d047a1b9c41d94e90d3e01a40208565001a3952020c005038620ec7dd91d10082007c009815707a2197411e94e90d3e160c10d861d01ae031c010849b0b761cec39b872d0aca264418e844109ce19b424583a28cdb08f4034805f0cda219472580e71ca519b61a3923e89cf160c10d80d901ae01a4478892b09ce19b436f86e510221e0c77154e9800a20eca74880ea9f7141c76854e980d2007c00987c91b0a070c0ab4117a77a1e2a020c62f14bd003641d800500d2007c009800d0c7610ac0ab8e68801b1b9c41d80691da2039c0478fbb000a20ec8e8821b299217cc2c1861d00d2017c24d804129d20bbc7588e69068e070c432811711e20032a74c04101ce160c10d80d700d2017c0108d9f1d26203c39d872d063a3aa41a6832512f948fe1a68ea4a3a320ec4cac06d00d23a8a41dc06f00da20ec820883b132a473e0378e39101d42161f38950a0a306444cbd1d100e9265641d8997132a53ea4cbd1cf0076145441d86e7000a3eec06b806f00d6017c01094e91f4a)))) (q (q (ReplayFast.packedGroup 6 0x55a63f587c2aacf1f8c383551daa3a1ff2ab2c1df041d558e2a985890ae1558606e847caabf07ac066802d0aa5557620b8402aab7252c4989454aab3001452c555788a24eeaaaac00514a154460bb861888730c2caa492b1104e154c21c847709524f1c0569510aaa700b400d815687970e9c1e5554980465522aa8c23d0909553e2ec8030aa970dac24451f1a3e21ff2a84d54b072e5424a7b80230aa555363ec8451102d552e05a809d0b2a154c01184a929be16fc070880f03ba1ed4106822d0885097612e8156aa9303642a95547896e154aa84c0b5013a0e5c9b494f70aaa16fca8481dd01c155161c3879aaa871a64aa0c59d0f1502f635587cf017954fe3f48706aa7b12dc25486d49fcb1f3c7f2943eaa7754a49d8d3b1130954e62659444aa6f1d1c8c05535880e54ce118812303d554c68b887fe918323048b0527d88ca49f2820d041129554bea3f8552aa5b2524a95c9550f15431633090c4aa531f543a38814aa4b549469d55278fc61bf2862c4dd218954963a38d32aa47454c1e64cfd8e821d3467e55218e821d3469a551f8e821d34626551d8e0a25b2a8dc031078254662ed87c2aa2b54149585513a2c24dec24455118b7e15c2a87c4772a15540634f880f28965402a86c5bb2399542e41395058f5e203aa7ec30b013a0e5ca7b8553004600b425494fd2a0a542640785710f6a16fc9458442aa0b0e5ca7b809d015a038440784632a031ed422154fd887a07ac1148496a9ef16bc2ca879aa8eb0d84a3a93a49df73bec0e954f183c243d432954eb8e7e34e24bfc97f0ff953a626e86e8a99f1d0416354cd871e0d0a74ece9d1a0553262db86370d31531e26586daa9571d048c05461899a15c2a29c8c707914fae4a28987102d4f8e87490e0a7b7134416086daa76325bc8f24399818e02b41cc8030a75709b431e539d8e8e4f729b6c22901c14da61cb879a873316fc1cc857100b60d0a4f7c00513dd4c8e9779178a5ff0adc36e52d98f9a43e2968c2b70dad4b2e9778710948f001452352b3a4321c02954c3630f314a6e04481cea4fb20a441387e91ded495e3f08826a47f0e441a1521d8616079c070521986c61e0260ac7cd0fa63052906d16b21c230522d1c0f10b4505c60478170866f03a419b43fd836e0ff278ac7d52a11239624e88e49e0b3c5478251ff80ca4f8a8ebc23525b13a9e2ce8ea690e3025c43849938e5e264a8e5c03f239520ee032883aa183544c86051d184c24da28e7c0eb0145470e1ad93daa3631ccc91a496981ea25a24b3c0f312cd39662ba8e58814b08d405248bb81fa22ea373c03d0dcd45361b393b0a28711448b4511584764832861c1072535258e0318962929b03944a650bd87661102853c72b264542760a59452a13708d4968471b8e364532834c1e10ca9419e0f090638ca61f0422350598b360d8c07050578b2e180c97150518f761102826c29f0659278682689e10e562792826c7390e5e2aba820c96f0ff540d6978829f25fe253a819c3b9080940be21a9108a02b167435050138862202a808c94f11660caa806c63722b53fee23288249ff311a410e4ff78fd620927f6c017005a134a7f2d2ef0ff93f6e3df87029f771adc39586d69e4f085c0c894f09e431e44780d3bd0ffd12ce24684b29dff0ecc2214efb830a49f40ea48b7864222da77bc59506c61c743bf4ecf8d06056a764c05702b13ac684790970e16414a756c7db0fa21f5c6bc4eab960a19645694ea78a1e3eea751ce9d1a021cfc6834e9d8e8e1d0467d4e99888e0cc489b49479d323b744a38ede9d33543ca7e4e4f806a393a74ad4370f1921c603480f9222905be438816e9d2709d41a882cc9d17012c9594e878d8200c2163c7cd058d39f6253926c9cb312742a04e5784c24c1c33b818085130a248a14e4f81ca4eac03a4e358246475a4cbc72d0d86153438f477d85020b823bdc77b01be1df24c9c313067926463a38817130a233449b83ed0f521baa495c6a526de1d1c9b6490184be125245dc3331113015405b44e7803613ea26bc7cf0d4a51843fd40bda9ee1fea006c6e5120100160358889001a0014a6485111f9500160068889000a02f426b86910d2e01ac273887f04363f3a43fc06b1f11139e34b806b1f12142c03584e71f8201ac2b18eee89cf065c076803703ee265a26bc06b00d2003473c40bd801a135ca64404590ae224c153400d91120034285850f017a42c477d8697000a00340c688890a1600dc05e8efb021e1a4480a80ed206a3c82006cefb000a01140c5800d0b3a139a26dc7b30f5e186a006c00d017b02f477d800509b601140c684e6908b194c2a944e780d224ac76e44db800a062c022c04513450b1e4228814817b02f4444850f0a0a40bc03490191cb102fe44b82ce817b1414817809f0ab6167428290110ad9011628290130089010610b80e70081029632781ea808b029477d8991000a222405f899309b606240e48e93298e043c34884e70936011410b80690ab20b1c05e85830082395a163c06d00d2017c43f8e95058e394a43fc217021e01b403480f30082393c77b8e5689cf085c03680691d323aac767834701e617cc2c1885a89b7222477d80a513263a4c05f89910392062400284db09ce15f40348e8d00d23ac403680691d4603cc10b810f00d2017c1a388bb07ce3b12273c0691db1) (q (ReplayFast.packedGroup 6 0x1fc436087c2aa930a2422054fd877257c408e8446a9b7111c2218361063952063df8440a71712ec9da5369a1ee1fe299cc6bb055a1b5a996c7ef0f854106ae793c497e703cca6e43998cb22e2a19cc3390732410219cc3390e660e6469086592bee2e2a19cc73324ce0ce221cc65918590ce621c83990e6652043998bf329fa0ce25f9c3970e662fca991c5cb17b9162639a9368887316241cc843920831ccc82050df907a1fea2c4c3990b120e64898853f0b7656bc35390df196232f465d87cd0e661a7c34c861d264632d432c8b6f101e098412a87b30f6a1ebc3d887fd12da2524974870d06061cf4220879b119e1c1c1ad847d08024ce431e50dfab5e0e642dd938b2a92027429f90df1a4a351434f932d1a6e19645c794db0b2a1d9c983532d8e661d34ac5932d129619645f48931171e537c25d9454abaf11f422050dfab5e1a9c2dd853f0e661a7c34c823d0c3a437c3e687fd12da25dc4a495d6ab771cf41b5879aa1bf0e642dd86990c3a1ccc29f8d2721be1964afb8b90ab5f16ec6988d2f19661cccadd551587721122a87c29f2a17114493553b5a76a5152a3ac36b2b5d4e2e1cc85bb185a1ccc34f938b239a51d405a865916a14c8e991958aa7171654a6d45898e62162221cc7330732552404e880f2a2a542ca8787af08ea10e49c554818b76464caf450418b761a7c8209475aa9202742a991cd003603ec4079481016e1ed4223844304aa51d2afcc05b09a557de05a950d072653daafac303088d54263a687d5102947de8a991f6a9f30e9ca7c521d85ba48725f9d43d061654222c4d53d0b12154a56fcbc317e6059c56f55e9813a16ecaf4880f0d3e037c06e94f70f6a123c8aa844103d600ac18e55f3863a1102af8c3b9088e55d40f555e98aa6006ca86946d016d578e3d787b10df90e663998398abb30c0c97455d388ca4142adfc30326f1106e1dc937908be1f9c20d828908094d3e23893a4873356cc1cc494f89ba187caf14399929e57bcae995d90ed6151c1cc809d269e29e4adf534fabde57643b5873d2b02517c2a39267013a14fcaee95e9269e16e42df8a4701c157be0f384772bdb194c3dc8826a69f4cb469495ed1a5d4cb6353829f0e1a4d3c99655ed8d561c344a5896f21c257ae30e8698abd32f845f48be30d4e566caf3d2ef0e19577663a8bbb18da31bc353829f2bb9574e4a795d90ed61cf4a2f8547013a14fc6198c310d561c344a5896f28be30c44f9959b186e574c92b55e3abc61ff2af2c8d512d5578e4b995e1927e1ba2a09c29f0d4a504cac852fb847a4beaaefc6a52bbb1f3c87c55db874e1f7449255d9aa0a208aae9c4772b7f03842df839f0f3d56ee34c869f0c3a08f4adf494f929e56ce3e3880ea6371b7436b84d1263545be225916e929f151c1cc92670b761a6430e869f013a14fc4a795d32bb2576c14f95bb14f256cc65b55db8b761a7c53495b3196557662dd869f13aa56cc5e355d38b761a7c4f995b31831253e11e90df2ba6253cadf8d3c929f08f44a795bf1a5e0a7c353932d126624f449795d791be1c3439e95d5aa961e6a4a7c94f17c1574e619894f185d437e61c8d3f17d634c46a2829f265a24f449c88c712e6437aae8c39d0925573ea0883cca3e747cc3cf55cda94a5532ae5c7f1081156ee2dd853f0d4e56eaae4c0db04e1253e353894eab8f1d543a995c5821e19b2ae1c29f2ae755cc87055bbab764cb28b8c3a722e21ff2ae0c39f01c156fe3e687fd12ee237c244836b0f3d56f60f090fa929f08f43cb879f0e7a0dac4a7532d8d4e4f1425d85710f2e1e7c04f873d06d61c34996832eab7724cc497870d0e7a1e5a12ec0ab041a0974107537ba6f60f32adcc289206556de3f981790c2956ce407946d0f6a56caadac39d0f3556ce12d83a101c21e6c23095acab6316ec34f55af847a1222ad6c363088156ae2dd8698ab5316ec3cb522d873e48b2ad3c7ef09e61842ad2c7e7083e2012ad1c2dd244956863f08822ab3f564c5f4559d8e7a1c32acdc7cf0ff5253e4a7870cab330dac3ce55978e020bac29b559584da1a72ac9c29f2b230e9c1e3547d896a51f2ac7c29529e9563614f83ccab171aac3a6870caaf320141748798aae350743cb556d83ce194a87dd0fb0ca554062ca80e0a9e30ee422f8442a43b1fc4819506384c2055a2c4c589208316543cb43998a7e499c1cc95812a16543c40787b30f5e1f1c3298823087a1cf4abc8a6914f22a2450686a70fa6410438643998a8e02741cc906303ce0784ab6957087330274ac2854b061e0e642a3921d29e216ec1cb879ea43b499c544921d0b765402a78c09d2b0a152c18783990a8e53c42dd880f21ea1a6434f87b50f5e194c30e823d087a079c90e827100d62a3451886390392101caab80051411562616e8702918311444604cc58fa23312ac3c44b0905253e913894eab0b177c0f48652ab071eec899558188e655fe3f68826aafb1fbc37e557b87724e4aabcc09d0b2a0da49c5519da33a262a828d051104d55de63584511a4d55d61dc847108810ce61cb833d067e53dc19c85530f6a00b42238441046607aaab9c3a722e155c62dd869f0d32203c3da87af088255c4035806d018e035c138847d03921022ab8c38727160da43cd556f81660cfaab6c397067e15643cf538b870e4e2c070555f8192557aab5c61f0ff1) (ReplayFast.packedGroup 6 0x5d2eb718816ae931ccc2b85747915a2362b36c3b32d825954b3657458bb24e4aba1c411224959b69bc845f081e0a24aa487f32cd95d063a096a523221c3ab9fc1e1226e44bab9ec29f2b260e9c3ec96ff117a249432e85c9261d5c863b49720ade75bcc86b573b8e665ce63b1945f0f324a243cb56e5852a5b926cdc9391b355cde19096faae6b053c15c83dcaab7556cb7d50f7a1ee1ffa4c6c34513195cce07b87892e630d2c8c4572fad862bbab96c4112a9153e63e994f88b0316042a0572b8fa243e2b94d61518ea49acac8844b11861114458972786060ca2b92c7f921ef43dca0453cfa79e32dab91c53f25d15c863b583a1284f58dc0704953a84e254aae6c4510e825732ae9c3c92ba617dab8fc0c3125219aaaa4c3b92a9240cab65c93d126a237c4aa84832d961e32a52c375294959560159654adc71a9c4c18987126a22b44a4883f278a0cbc38696e30f1d5c2e3eb85cb0cc25c2a7cdc42b1f355c7628385f8ae370a7c1d385cb24a31f7c9289590ae3324944999408ae2f02c410857158856201a90ac09d242958960f0854b2c4a4e82b89cc712b262f92b88c3a70fbe250ab85c3a72e155c3e3f2970d884e2012b85d3f12d49498e02b9262ae1310c4a165707a3825022b82c53f0ad510862108804ae035c044ae5703a86e5152913d22710295b8e04f84bb0a7e5b8ab80c8df1f7d5bfe8a191632b2130263eb87d918114fae9f596faadfb00bc01585e0adf71a9c38756f986ea529aa91c29f2a460cb2b7bc29f065a5bcea0488b3127958960a480b1041d09460f0966f26b60944b1296f2adeb07841d98eff2cde4d6cb12822d2de71954b78c55f04195bbe2188494addb232c4aa83ef2d961e2aa08d59128225022b75c3a72dd30a7ca1a56e786ea436c4918482adcb24c4a045611ac224572b71c59d0ad55b8645f8876adbf45742cd9256adbb1a1c2a38654adb71654a3e8552adb311d48ae836321795766aec8446adaf10aca4656d5a9b6111c015802f0bc20a3ab5cc3b3084e5ae2b69c20b041a5b460288156aceb1f44b3a4923907e2372490c921124625bc4a287fb0f421c3ab67c12703055b363f48824ad971cf4225915cad93112c18190bcad8f1764ab4517f8a7e45fa561c7cf15855b161d996c388524d8ab60c42526c55afe2ec87c2ad7b1d04b1756bb8a7e12ec2b456b9a26e0f5ab30c3b32cde00c4b3080d708fa42f2b5bc52f05f95ad65f5966317755ace6a195091a695ac632e844b24ad5abe691837517bd588e6918bdf19621d04b1156ad8e8255329adc44726b6110ab55c3750f194bde0e492f6ad5323544a956a786e60db40615227a44e262ab0dc35708814e064aa89531292439c40a881b0f424e029bfc95512a62524873871126fe586ab52c7410fb22052b25c4652c955a8e23e9154ad431d041ba962ead3f25cc49f86eaad3b1cf4411569b8ed216cc3cb569985ae1c0ab4bc41d22f91b6635a86d8ad2b13ccabe5693874e0fbab48d0db18e55a3e39886dc83ab10bc0ea568d8fd65912b45c04f05f54e463e386b527215a2615e86dcad0f1a0c94c568586ea437a9e0d3c10ff55a0e3e987cf18dd5a0626586d493231f644c8567f874e1f4c1f6567d8f9e313ab3dc06900da0bfab3cc0cf2c4959de2c685470ad159d6355873f129d267e002899e803b026400e965aace74e84220567180420a4c18a80e0acc35984b2b566f8132009ca6d4c978f9a1f4c3e78c96acdb53c422f81dd0302100ab35c1df226d59a62c985952b41599e355873f0e1d599638186fd05b61e02b31c7410fb244f2b30c0d70639597e24a82ef092d5976116820aacb7110c222809b2741596604c809b0889595e9d080312cab077ca6d5653ac2a077cb0a964703ba0602adcc4730fda591c22081b12b714e861df93a0ac971114221809b0f76592aac1d5832c8959462328494948329044f55563aac615bab27c375090559361ab831cac9711948aa84452c930d8c4125647877211cc3f695490819465e220871b0f8504fe09f9197049159162328826ac871f1ca1156418f9a45d2b1fc74129c558f63e383bf0d761f0ab1dc2e51009045e08b916aac731aac3a6938127b958de1318496ac6b1fc416e86b50dfd568e3f895a2ac67529440b441988be0ee4206903308320602b18c74112da25ac4a490e70e22190ca71562fa77e4792b16c44b2bf558ae3a3878aac531c0c37f96278b3213eab12c0db04764552b11cc6b06ea55dcae655398e6e54e2b10c3210f191ace3a087d923ca43ac4b6897312d6115c22c8949107e439c388870d0f1a1e2c9bb86b301ee2632b0fc661102957ee3f383b90882110c14481dd03be57eab0ec8af11b6120c244844b047a11041088303013e0caaa91d523115d586e3a0870d0f42205ab0cc375115e236c86b832f0606027c2208211089608f42435617825e08f41055615877211cc2215613877211cc22056118e7a1e32b07c59d0a6558369bc845f2b71582e09c83ccac13137478a5607853e1f34b0155d3917e243293ed27d2ba532663e687d3193158161ba829f24d5580e8f294d7a1f225b43d494d6a9a70a7c9e594d3268b1e949a25601840207aaaffc17f0c3557f65df940f15b557ee206903308420602460c13904822302afbc6ab1ac957c61028444abd30bac38055cf991233242288d60ab5f))) (q (ReplayFast.packedGroup 6 0x41a4106853f013e4044974441bacaa1504133841b2efe5ae40ee97a9123a34fc6908d1518e22c2c3eb86610b96059c2fb890d122222fc4c4971322d24d74619491d84ce5ea4bd093590d4e247449d906d1a2e31cc58687d70cc2172c0b385f7121a24444b08989074e5acc61a87e32e1941b6133874126fe1e341b58431093124ee13393591a1e2f7c6918c6b0fae24ec78bd6eb185924ee3a08427092a12641eb844b06d60a54ba5491d9a4e2fac68d8c7719da2c44bd285cb0fbe059ca049719126630e4485970d0bf21f8c26e8d388a834d6493397ab0a82247465b8d3f17ca34ec68a86610b9624ec78b8295053e5e8c6194f179a2a1f5c5f283751e2e31c4afd844b1032260c4c28987126a243c41f86d30bea141c3c84f17aed25bfc5859165186524ee69d8d3f19ce24ec3a397ad1a65247693397ab26b2247478b8cb917ce345c330906d2e0e0a5414f97a3186941b668b87d722862064b168c729e2f1a9c3a08f1726fe1e343c5906d26462f743eb8661102a260c4c2893512c2243ca2a850729cd41b68368375195d4dfe3a093810c864dfa836c7410fae198440a938113065c1c3c689492e6d3c5e3a0893b1942337c5e887d70cc25dc414a829f2f46308a49dc63729925e84117868f0b36434a48ed2672f564d643e2966f197a2fac68d8a8d1a860dd42e5906d19da3c5c49d8c770fce57ec23784712daa5b740eb869f0cba5e94a048933127a24d448e88b312aa192ca0690d692771f7cb8c8c3922ca2c440b396e5281224cc49d89351262242c42089552c3217e486d812f0a1e0682b72c2952f453c5e9ac8d43197a2fac1ba8a8d1a36499cbd587c52cde08f413282552dca1f9cafd846f2daa112c1d196dd0406121c46c88dd126a252441f940921b6515425d856b0a7e44c497483250a0e3c5ab72ccbd18ee4d6c3ef9719040230e4b0e96e507b941b66a18cbd17d60dd4836873f2f5a34e22a0d2672f563484bd792672f561502bd8c4510cb74674aa64541a6b207b432d8d0f1962348c47096af0e8241b4670878d12aa4e049bf89350cce515425e8540a0db18dca6497a1045e099434780df0b360e8c83657afa4ce5eac69357ad8fc64032bd5c1e104a2110c237847112b95ea68e8863b0d1e5e9e2d686a0ad73099c93396b9041a5b4c2b2863b0d415c66353829f074e5c62bd2c295053e30e4bd1c42b07ad5e8631b93f8af1f0334347577f83c2110c230846312bb59bc0f094db229e008407085470ce241a2128d65503c25bd4128935b04aa5b4a1f1d79d2cde12d41f1826708ca5e3c24b43e392ba5e045f48d3d19761a9cb2987af0f961fb43f4928718ea34dc1f18d40aca734f43538cbb15122fa4bce828f2caa59bcb298c370f925b5401192872ef61f0cbcd8d41089611d433e83750906551c46c9777126a4c524aec28f1a490f8e1ba873f0f1a25544ab895d12c224dc46f86eb07c6120a25ac28f2caa59bc3e287e12daa008c25a806900de5dfc52344b58f8a1f84bbd8475096a1f0abcfc6a724a148462da9210af3b11dc0ee8442af375e34b6e869f0d32098410093070c7a0f74bae84c50a8a5ddabcbd2eb2f2d51ce2dd97910cfa03840559472af3311d43b58824aca734645f48a891a7a56e4353925118e956e6b3796532c8e584c23995b9043a0d8caa496dd2f2f06dc35044b583ba1f14147966f096e5e14bca86c70032134c25a57958c6e52dabc9d59318e15e469868822af1f11041ab831d00425dd6b6e91930cfa5dd2bc6c47508820d8c414578b84c25e262db9236af0f080c2b6578583ba5b74360965701625e1433e93072a8e084402c9776af0b208c34f8777260d5e0e232842309295e062e58d18a60b5b7498244b7895a12dcbbb577f8c6e5df62db853aaef7465c4125779a13a594a25ad7772cd2154a011c1dd0f72178401184ad096a5ddcb24c4752c921102bbbd6dd0ad6080c055869f0cfa0382b6ec5bd0b5a0382147d66f03c219cc22194db2bde11d4010914f2dba038212ec1e10bae5d8c12e94db088e1fcc3e4828eae431194b25882503ba5c82359c6a729f2533c32386b2aeeb0e6c0705345a68a1b32bb9c7ef0f863a1e35f8e86a8df5954220844305120774a3757718e820dd4b718814aedf4704b1f56998d825a62bb6c08905f956bead78030a973242c87385cb0cc217dc40c815d29715dae0f0844284bb0974bb146818f9a0784221844708960c0c34057558fa65d52a12c7d102ce1ff44b6896b1292242c38794250bed5da63eb81672286478e8f185f6aecf4ec4b1f51b38d4e1c349748303069e1104225967f04f60c144528899106246cc151936eac2f5d3461a497f8f9a25fa6cdcd9b0d9957461a480f72315508620b95d0a2ef1ccc2dc94208d031ff44b6896b1292439c97491770a7e197432a425dacaa078494c844329b61a14340846f0032008412e93c6a47348e4b0b951caec70784bb19298a4a30a7c1d39250a29759bc0f0913729b6111c144914aaecb11cc3f69548aec71a149ad57618fa21f4c63c575f85121032baec2ab057200c2badc7f105ba1afc2768702aeb344dc10083d8aeaf5b0c56b53e3978e2eec9f19142aeab5c94ba9c295225d5d4623e836906ca1c02b96c44b2e595d3e1d387d91285452e0f084470522110c23192990d02452cb38574d885e4c62b4bc7f32d2d) (q (ReplayFast.packedGroup 6 0x8e1b080230f961fa43fc972512e625ac4bb8295107e242c46f83dd029612dc1ba90db1f7e1e342ce823d0e7e1a7c6378d131a3e2c248a4c65d1223172c8a444b7996232bc62a8cb52e5e172c7f281670c8617da011c3612f3a1f24b2a966f0fee5b5401187c32ef6112c23a891106ea20f4506979b096e19f42a997852eee31bc9d7c4bb09ad20f641e90e092231f2401187c32f3a1fdc6578a310fa25e6c25b93b50cfa154c25d9776920f0d84bce86a70f925954b3787f717be27545dd87d321c25d5c87c93b512da25ac4ba829509762524485884107ba04bc483867922561facbc6873d2db65becbbb95f4920f2eec4ea979d0f924c8c5ee81670bee067c32e823d2f361a069d7820c86c311cc951977884270e840f08443088e0d844ae8471042644dc1ee814b08960a3c31f81ed0d0234ec69f8cb714f629dc6388b0b2302555c122874b0e92241c0614681851e1a0465e8d4317d60dd42a043a187421ed49438910a12318e49984911874224441dc83b321220f8ca5e84872891539e31693f8a89334f461b8c751a8234946a286a70fb21d04a7386450c825122a73c7412e9e252c4c2870d0c865a92a5ed09107c60ee41d991cea75f203c2b2869ea39f2fa469e8c3718ea350465d8d25053e1a9c1ba96b524d6351422592a2a1230ecc84891cf186d48ee0f096f10cad473e814826707720ecc1d287c11a322fa45448d3d18ea0a7c35387df239e351491d8d252f021984a73523b87660f043e081e10cae5894b6951cf98123494bc094bca1230ee41d987c1275e3f7ea878c369e3b0ee41d983c10f8207b40f0930f0cae19d404e854b030e5a8c06b9625274210dcb69803301621a4c34a8f1d21223ea47ef91cf24760762a87cbe91a7a31d465d92991a8a1a9cb9e53af981230dc94ccd1917d234f463a92991a49496600a8157280924463dd93af1221474661a8c072cc630e278bc67923a24a8a488c3c11e2e244492c87b5250e0ee41d994e9996e34ec69f8be5186631c41ba950ea4b31ed494383b90766496413384652ddd496665b8d3b17ca30cc6388375053e5e4c93588c3089620fcb0849118782244478bc2672d7210ecb774c098ce64c3a488c6a70f6a4a1c1dc83b30f760e9492c89112b9e302478b932317ce2f1c5ee8beb17765c443a089852a993c5e35395cf18120a7c353914b2822502463489330fae172c4924c09986a30ac60c8c07187230243a085cb27e25532488cf1717be4c8c5f38bdd177624448ad49278e7e53a2488c6a70fbe249c48889251266258431b863b17a22b5c0b394552e3a5bb278bcf1722b61a9c31b863b2e0e5884b72829f06ea5b2ca0457138d4e337cb8d8c5eae0f1a9c61a8c2b1832301c6118ae506ea172c3ef8167124e2584b6596ed12225c74a2a4f179e2e31aab72cd172e3631cab10ccaf18aa4a662e5979ea4b3499c3dd87c103c24c3c32b855f24b208328a5cc392dd631da831c62d2661121e23292a287c719bc94c43a187c64ee469e962120c6121c8a58d451a4a0e842ce85bb1a821d04afd43a19512452c133966f23261a8430286070cee5034b7295750e660e8449d879b092e02ac94256e5a6f2117cbaf56219a7a418c3e492872cda452c2439574aa5724d4a95557597d235146928c751a821d04aba859d2bf555d63a086a723261974ba096a52702260c49a96212811418e243825c9a975954a6d820d041e0064831425d84ba2fa46a28d3d197634946a585bb2c5a35026a5cbe91a4a2a24aba96e51a821ccc94386a10d324ff4132865d186e24ec1018d4aadcb2fa4b168d3cadc71f64836c45120d955d669e86a71a4a2fa4b2a86312c5a350439993fd186e24ec04f80b10156055cb5a8c75053e2a24a0496f7126624c418190e7125e587422095752c720dac23793c71a6e1d943cd56b5853e1f64ac996ff074e231c32087acac5b0dd4b11c74126fe1e32b0cd66f0886536c22383f7052259c2afdd37f0f15573eb118d26ab7f098425955bd88564fcaab8d6b517cd121eb37867922565e7495187eb2b025e3439e844b08ca4744243535d84c2099410084b307b1121e5f48a8919765e44b6e8d410d3e0dd411e878d1246121a8e8c62f27e6474434e8265096522ae20883d688371f9c80643e387c6106c45582672efe4d742dd869f281a1a3c2cd85bb0e6656d2a06c1dd2cf14d7669e88ab1a8a4d74bc08d190cc25034a73c7d70d4e350461b8741102a260c4c289492e225becadf8c74a81b1984b60966d1a822c3c63a874102ce26229aed77f1a494d262db80890c7214f28b2c5b70c7926263eb91e3102922ae69e966f1a8a262439993fd121a22ac49d4d4b853e59bc89b84431c0a08ec88b48ab8e664ff42dd80ab1a321f5c04f8be9151230dc45581dd0406445c34f48ab853e110c223844b06060cb445590e72ae1243639981e1121a0084a6d498993123512622ccc917ee352c6af83750fae1d048b28c45053e5b8c40b844b08820c0c9a496faa2cb352c3eb8bf719925954836844b2b9e110c220909d03ba0a240c08411080541b63a0901186ea58ca4c4cd1917d232ec6a087d706ea150469297810cc25dc414a829f186e5b0c1eb8b0f08225da463a493b8e6616ec2b68339123b164c8e6490d83c256f42218447229e19c433a93a48a830784221844706060d844ae867504aa) (ReplayFast.packedGroup 6 0x43dc1c683a10b42352a2e9c26708ca125cb2581dd08820d5c18e802120525dd22d0c38d00460e841d9977f127632641d996c10f92099c69d8c711a422c2c69f90e112e625ac41f90e7121612dc68a85a10b3a464c350865d0bfa1814a9495030f8634cc22586c1092e593422045a18f220dac2118498896f1984488438d871a1ed49438023071a1ed440783b907661eec1d287c104ce0e8491d84b70d4e121c2328497104a0dac39e87ff12da25cc41f878d28ee258469185cb1a2d0e36011826707421684bbf86b3071a21ec7808beb0f9a1a9c5ef89d313ae2ec45dd94f90ba2174c3fe839d12da25ac24b89351292439c464844b2366191c40c4f01871a5954780487b84ce21ea780d1f70f9a48247808c06a4131f343c3902904ce570c4f996172da60e740ee84970ffa112c230896b21ce206432e9211232547de61c95c318ed21ee22f9208871b40a4133846510f6110424b87af071a5c8478ec02106391ace01185a12efe0e8478e90f7096f12dc5ef8be713a62ec45dd86b317d512de25b91f6a1ef099c22f9470896f12dc60390f718ed12de3e995c3186a30e425b920ca3ef30b487b8d269e3b008c814826707425e742328441092e0c0c1448357063a1ffc148828312da2524b7d873d105219f41cd96708b43008c13389d50b4121ee81482672f3a11942208497071a1e5418e9193004221ea4eac423263116862d08023074259b4b6086a713aa2f7c5f38bbb15ae43844b9883f1e3a2faca6787410cba1e2c2ce91929e3b121c232932317ba1104181942493ab59b413389d52eaa31ccbc18c770f9a45ac25bd4bd096e5c924ead75518d524ee13397828b435cfc011c3a100460ecc1dc85a11a95241e0b38fa88b43008c1d087b5250e1f041d287b507660ee449d937f13aa241c2d08be693ab1fdc1f18f1c92774dfc3538c09250e16845ef8bb117764384a7c896d264619144a4959d225516869e796e90d4e30d44fa89f1180e0dd43e990e12e4a4ed4790896d12e625dc150829912c220fc46f85d10ba625e43c68483105e167c2d08745089e2172011c9d500460e8449d8d3f196e2f943e6930518660a7c3fe951d12de04bc39985bb0f3e0dacb0e518389e618b429c493b93aa008c1d09305121a460c8fb8bdf17d61f343fe896d12d6252487392870e6616ec49d96390f5e1ec40588be305ba52e438193e317b947de1d092390e6616ec49d809f28de0a7c3cf836b065e47dc457546f927602c494387b10f5e16ec1d08c390f9a1ff4399896d12d62524873963918620b74a5c870318564f8e89884f309ee134c2b452398d4e48e46165183a60a2434353937f23062f7c5f58bb117764f8c32094f8a3071a9c2dd91832472301a8c1d0e112da25ac45f90e72b2630e4aab9143047a460a9e7cc2d2b8631aa9bfcc19178e570c62a4e5786b611f24eac0231cae0e8498289d51a9730cc5f295c318e1275614780231cae0e84982979d2cde1a9c9e78bdf13aa2ec46a5937e9caf5e74b2a966f2c8e1fb4239900f2b025e64951954928de395cbcb53cf874259bc011828f2f3a4c143fb93cf053e55cc50695dd2e76210a9e7c9f3250e1ccc3d7979928e54c163e492868427517c421821308ea4baa109d45f0ec6084c4214d4b8cf21facbc842138cfa1e7423a95c080470e840118d4b0426350c69d8be7186a43de3e68f01853e5c92109c2131a960e840118f01120e30cc5f296071a7d241e87b890717d543de3538907247230e2780ccb7260a2f1a6a5c02307423c0469d8be71a9630d2780c21300460e8487b8f0118662f9414f95310f52366a780c6a71e022f7c5d887ff12da25249bf86792256560439e8bbb0e1a1914a7c537f93aa5e7499194f917761fb4adc4f018d4e0dd47809239853e366a780d23922561cf4780523998561f443fc897312ee20fc46f878d0e7a1cfc61887e92b0e209287bc3a10046306465b8bc71a970a7c87b421380460e840f0828f0886111c6a5844b0606027c10993cf26fe350c5f3923918694f3e6198be51a7e48e614f87cd24714dfea558c392dee2faa109cc19196e5bdc5e340238742084c01151498e820dd49e74907a2d625cc41f896d12921a9ca6787410f1a1c3432196ae907b5d741eb436188a2120a011c0231a7632dc5f28d2106ea0d8469f916b12e625dc41f88df0f1a1d1c699883d18e21fc4b968482907b114441e436197ca32dc53c96552cde1fdcbce836118e21f4c870883d12d625bc225890b2c3a110c951814b1a2a5e6c8a48b0a80471a9c011890717be2f9c5f594cf0e8245ac32195e6920f241c353937ea97b1d049e7d3bf22d54dfe6cd88ab852a22aa982ccb1197232f49bf87cd0e8245acb9284b70f19241e3538907260a348c6a18c7321c211444b6896b107a252487391430c864ba41908d9aa60b0dd49828c6b2c4631da982c3750fa6438441e93b51e4225b44b7844b097616744a4961d0886110410283032e4615aa483ccb11972315465e937f0fa61d043c6916b279e12de1909630804759bcbce8361120e008c33c912b25465e3439e844b096e52f46398a81260a4eeaa5ec3751e033c043c644b798aa28c43e996dd279e1a7c14a82652b7e0f5a011c361120e5e74b2a966f0fee008ca3b8d2318e6345c54090e10b9625b44b596c31292242c58681670bee1974321979b2bb1))))) (q (q (q (ReplayFast.packedGroup 6 0x479487c962f053658c41bc898c8c8f1f3435383b9213a48e42db91e521f24ed4875896d052a12ec22589490c8e0f7220ac61d051e1a0420a89111156350cb038c3491571a9c1dc88ab2c5a30e414f90f90f4a50d2455cc192c0e32f220ac7f3077259bc20a8a810822247220ac3b9082a22ac1ba94092de624f418188df2b0e42f220ac28f0d020ee465e8cb10e8257ec2ce841107ae0f6489b82010d4109760118251071a1fcc30e828f0772515c12e438d80460e344868d3d24a25e2c7ef438d8046094420a861d0d020a3c1dc838d242a483493585b704c21a6c32e922797ce5d9c5f55215a42a098430e8911244e4d3c68b861f19d216dc9668089281a1a3c9aec5970a754d3e353962d1872346c14f972aa44f1a9c60c8cbd197232bc14f87cd0e82198436691c1102924466588d231a4e5abcb5e438d804609441c68be90c3a51621c6c251004624341c644158c3a1a0414783b9213a1054935921524a11a061dc81e10d02453c22394db088616b4010934e871b1874147891107720e32488c61d051e0ee484e8911082a48562a08d611e2e58b48a5cd170c462c3278bcb110c46346a6b0ccaf0c462bba2a0cb050c46343a1c6ccbb1a8235841ba8541071935866a28c371976350468c829f0fae1984bb8468183c2111ca6d8681062a2572486c0230c3a516412844158c3a10545f4861d082a34f430e828f082a42741dc890d04ba4dfa48ec3d707b2552489b847108de08047804911877207844888eff229e44dc2d684712c320f5a486c61d051e10541dc825d0c3a16dc488890d051e10541dc838d1a821d0448e823d0d3619749c096ab197524763a08cbb1a320dd43eb8661244d24461dc81e11dfe1a04237895c921b187414784151a890a3e1dc966f2c2611cc10e979d06c62442128c0230c3a094439985bb250e1a8434c87b504aa2434147935b040612d648e856c851f4a1c3da890d04aa09943d785bb0e665e6433e92152f0e3582128c25100460a3c25a8be517d651c45e3923b177512d625a825100460a3ca74828f0d4e452c3e68f17186a306460387412477114487548b395ca189461144b587665b0c25a8251004622cc91ccbd10c4a2b5a459c25100460a3c30e85b724721a8225ac3b304a2008c14788b307c648ecb6184b52533339c3128b0a896b0ecc25a862516222bbc586962d160948ee0118251051e22cc30e923929cd22ce1d9861d247616dc7ef96c3116612d492cc625160522ce30f84b4851f0a3c30e88b30cf24a8c9f792af08ee11d4130887b239f009492c48b38c3a473c13097890d3a3f7c906867311664a6430f8c2b2dd631a294cd7131845473e8e7926b97ba188c56b51cfa39e1a9c928cd150c462c2a8e7d1cf185631a414f9414a39f1f443118ae51e2f0a7c87c428f8c3a0eccb37979d239e0a3c78b520d97ba187c5e851cf8cf24af4bc692af2db93f7e673861f1a293c5e1d98f170c3e1894b618b029e2f337c31196c315ed24be650861f195d22ce687861f19c10a3e1d9979d2cde5cd42db86990d4219f41328d6104020f641ee82f3055614f429d84c500de595a128c28f1e2e09447ef83e3239d1a06b3c82550d35094678b8681051e008c5f2861d272e1a9c1288bb117d62f9c5ee8bbb2e162f7a128d2670c3a09443dd900d24d51a06011861d272e3c5c14780230c3a1a043dd915a8d0322cca7492670f8a1a04bd581dd2b9e483449782612f51483661a8c392c5a3062497c6a72e264f3c2e5862124a22b9a459d4e924ce1f142db900d2f4253243dd87e3047a095432e86812f56080c34780df0b2611f42b5844109760c0c906829f278a24cc49e90e7125e22ccb5996fb21ae548465e520d986a30e460c8c070e825ec278bd20d17d24834011861d0fc25e5478b926b900e2f445ee8621086a2b5a906c28f241a49aa6b0c44329b63584223526b986e32ec6a08c75053e0dd49359729089607849519298a41b008c30e94b6851f008c1d9920d051e4d74a1254738fde1bfaa38cbeb0e822f9aa12c3b30c3a5094a3896c326fd51c691d85ad07661f2493396f50d021a74a37c1dd0d1d50961d982611a960f64215937ea7c73454585862119cd4f3e6578d172c5a346a25acca119d2317cb718cec851f0eccb3780230c3a5e7414786792f1a4abc43d428f8f92203c1d9920d0046187414786a10aca08440a584b526ff3464587862119d50a3e011861d051e1f84b8a428f847a0a3a906c3b3004618742db920d24764d76ade825ca47316dc91d83b32caa09546a5935b07b20f749ae82f3247242f418a97352cc213ac29d523b8d420ecc12a8d4b26b60f740f0923901be1a3c34c523988fa484697990bca41b16dc011861d257a1a8411e9795051f2fa469e921107660a3c6929781076632ec6a083752e021e34b29873f241948461d984b4a41b1fa469b52098c2e4a743084c9d8f9a1f4c64e51f7853e580a4e8c00513a131161818c44a367078432b4f01adba1a826b0c0212749352e12a820126b5311629f87129277032c064847c8d034d6cb3c82550d01244678e887badba206e34c86a10cfa4c1a359c4a709fd191e30296fb0a7e0c0caf8856a8c0b1a9c38645fd85fe183417c45a18b8214ea1d0c7412812470440d438d988a3582011c0230b4221ec2fe838d1a960e822fec0230b42099c4ea45a18046) (q (ReplayFast.packedGroup 6 0x3bc9038078ae6f099c21b573580b60b0ab97c42b05760f5c3dd8804ae5b45f4018814507b15cae15d83d6ae0f1afc27b8702a21b104c3f683b126c65c04b83846900ae101c886849482db0fb41f8822302d94fc69f88818ae531f043dd8614ae4749ac5f453938f924e4ab90c72d24cd50e63a3936f238224d4225895528715c763c59437a86e1b2a74ac7471d2a4dbab8dc7f12e331af437f55d18af2089cae857158e8e1b2c49990e711aa4e74375844b058a1012b89c93f130d5c4615d9700ae1f089c22b96f6a3834e748e0936eae1718e49945707881e45b2b80c40f25555bde07b85792315598e3538939128a598c36654358e8250d424b836b2c5d54b6a96870cadeb016c73b52d58d064b52b79c06b2cb6048c01851238fb2448a8abc7d922ae45a2b78d2310b1618428d5c229013204248d5521f81ee487a907c061241d5bbe11285e91d115bb604d835f01c14b7e2be84a109c5258e37392df12c5486638e9218adcb1adc39056db8eba1e628b8c75d0e4128a63e98a2922e15b560778078ad97112cb30549d8d7a4be240fc7bb0f72078440f930e94530a5417d4a1f94521fa450f42cb85961baa803d49d090528de51b845114253eae7d590071d7d00362c28275001949f6399927cad831b9416356bf8a1642c2b5cc42f03a55ace3f996b2ad6b4ef43fd56b388225252b57c18b09095a0635b872b2d013a360c6818b1d195a8e036806b0f7e1edc20456898072168ab3ec2bb1f214b1e01c93e9258d59e62bb85a2acdf160c8ff539fa73e01e2b36c06f00d217cc0c88e62acc75bec14a830306795986037806d00d61fc4a8787bf0819595e3f89494acab01bc0368700a5f31cbc97c56538976167429b550d8e66543244ec275113a3a4a495c7d512550e560c58394a5a702d496953db8e764f6a8e5c73925fd21c611d8870a15f03a48e546bb8e721aea210c7e708413f9e0728fe682bf018c0af48ef81da42ba006c6e511de00321cac2171d110e161ca838501c1591e3f0882306d2495ab18c04b011558b63c593bd21c9588e3f487791049588631893eeac3b0edc1ec56198cfe1a7ab0bc10923b158463e490f2ac0720941b19649088a04a40f555fb84de5772984d3090ff557d609c9174a6171da498555f18926579e1ae93d6abbb11b423580e0abb319cc34f541b8d6a506aae7cf691d7a06347d455c3819603343c055c181b603743c055bd812e02742b7557d8132027432b528da1823b7a90ac40705ca10323cecf1d242905ce0b984088ecb13e43b2957c8ecf0e2c3b3879c89a31cc42689688803b026404d80cf01a24a3400e55b98fe20b74b14559d85aa0a4aac3cb030c4a337aabac63129e51bde37b87c2aae3099c10855198386070417f550f8fe21c0a35dc6bb055e1b5aa74c211041a047445a54e380b2055aa67c22d041152e630492b8a96300c40ef965aa95b0ee44e94ead8fe65afa43dcead10f54e4e1d89392a0971d84a24879aa0931d8439050238cde056a810d4ad1d0652c472f4f0f8fde5462786d0491e1a4082782cf0520963c3c19390229cef027473b54718476110aa2dc70128e6447aa2bc5d728b551261ab835d0e4150d622590eaa84b08c40c0541580b61b529e7c3b307b14f16118812302fd3e1e1d996c09cef12a40184e659cee3d2c73281911e6d3a26087816c9cef3a2473b81971f0d3a260c5818d1d114ec62048405046e06029c0c0c92f1d1e161b48784a69f165c27e52d18fb24cba945c54b0ad1448eac89123265d49261ac86fea44f102409387c2a42b1fcca8c51d1828e00c28bec3b5076e00c278ec3bb1e3944f611c81d29e3b0ef40184d619ac232ea64cc7f30bb60ef43e14a818cba174a4e9c7f322f9257e05a856c923b052c1ef4911919a261208fc11f02421f0a486c3bd080922ae35b872f25a121ee3e78d508d031fec8f2967c8c8f1cbc18980b5056e0d022e9d3b129c5105640e87c287c7118494543a1aeb20f5a147cd1b16221884676425d995e32843108aee84a3094487b80230c3a0944133869d04ba0a3c33c83a107c632646198d3f23ee2f921f1c61d04ce1a7433c83a1281a197435085b70b5a16f42dd859d2052474452396dd08c20f8c1d296e92ae10f8e24b844106ae3c7447643a18c3a099c34e865d0d4216dc2dd859d07665b0494c83a10c4a2b9c5888b0d0fa61d0489e43a1876619742db85bb2052099c211849907ae125414a844b2512296c1d08a54851f099c34e940d0d4216b42de85bb051e40a413384650ba6125c3dd87bf244620941ae877f071b257c381425d8046094412e838d082a34f21c6c0230c3a0944133869d04ba19e41f186a10b760e34a24841588624fca1c6c0230c3a0944133869d04ba19e41f186a10b760eccb87957484bb1874133869d281a1a842d6825d051f1a3c0f0977f041a1ed4924425d84ce1a74a0686a10b6e40a42328497092a10c42e995590f7621ec1ae882484a3008c30e8251077259bc340825d0e6616ec350869904ca095425a820329b6008488b425d871a2f94011861d04a20a3c1c6825d1a7634fc65b87cd082a47dc619441586ea29dc53d909d161618948f2962f12e625dc3a4874b107e237c86d8fbf228a08fc881438d84a20e34011861d0d020a3c12e84150d4e2f9c5ef8beb28e22f1c4e987cd0c8e489c5d886650cc6) (ReplayFast.packedGroup 6 0x1f24a3287c728d25f344fa8b5113e2308c09b81312f96389c2598c31082e30e434087cf0d4a30644b6897312ee24d449f88df090a48d461a874726de3c5426b86eb0936227209ec1cf0f9204f457244b3a5464af423d847921d904f60e7839515a601ec30e84b32f962bdc16e89a513425f4409a813d07c21f243e39469268a0a6c36f87c70f5e5c1c70b82d1112e20bc25e8e3109a601540fe8db28967073c56989a513425f4409a813d0f921f1ca348b090f9e1a943fd896d126a4dbc26b83c50536258432c849f0baa00420b6d7d501c101ee0e783950f921ed4be884b300f62b94312818f0332066c611816d1c4d12cebe88ad30c4a063c0cc819b16ee389c3da816d9b3e376c6f98087278a12cc221407b839e5f441ca87c90f8e51a430e87c5101a04e409e813515ce389c21b862900f62bdc6cf85110a2e146471c8e311c7a5f642b1805b299a534c91c407b8c3a073c3e487c728d20e54be88139027a04d43148505074e1f4c6cf807b108e21ac3fd91c912d60a5414f88c915ae05b41c782c505f518a61d387d3134a268440682f505da0bcc70b8e0704ea0a7c56b834300921414be58b090d4a1fec26b896d12d625844648979093e20e21cac7c916062e0c09c8c2a849b38c402d97d8839f073c2178e26839f073cbf48081049a5f643e384d30952389c0c482f5038a0bb40d98e391c76388c6f98e171bb602542be83472b8909360e78081010a5fa40c4861d1b62389c17a81c505da0bcc0d98e311c4637cc70b8e071bb614241a380f304ea043c1ca8e3910da21cc437885510ce4654445869d215e4e9c167824d1b6607b436f80b70c524e0a6d8c1cf2fd218743e387c50f92337c6758c231942338c9a297ab052a2f447138629810a01a43d7880d0f660bd40e281b31c460cf46f986170c2a12042cb8e2904764e920e7d7e91b3e389c0e786290dcf145c718460f868e0b3a0e7d7f1031218743d787b3097636d40e781b10d2a185473e8e332fc6211c288886b1bae5bbc71b41cf8ac612ec0c48db10a22073c7198def1b5e212442a86e6839f04bc30e860f039d36c62b1812f0c3a073c2aa818900f6211c42488e910aa36c4307c60f0d3936c66d886e71be136c66d792df1b6136d66da8e3d0a324504bf1c61d0f5e1ecc0d8861719bd450630e86a09b6b1874bf197f1101a5f6400c801500aa016c2b6911f26a61a8420e81890c3a1ebc3d981b10c2a38f428c807b1092214442a89031c0e4504174914d1b6a388a8a0c7b10f5e0becaf386fe9b6b42bc8a08db49c6701ec03a85190a2203947198e2d0ac636babf8c0371b3d5fbe14d94baafdb15e42d14df19bde4b7c6f857eb8a4238c2bf4c0890a0a18a60c48d9f006e01ec426891b0c515c563529714ae9b09b4ba657e784b25f9633d869c8b6b19dc2da8698a0931ec44069048afc70014be28a4aafc31f4c98457df8d164ac2b78d7d72f8a1ebc3d996f101c15f76406879723e65f143d787b3222e03842cc8610afb7013c43057d98f8e2182bebc7af0f6608bc1158614afab19dca3c57d3af8a1a74350867b21d95f463e287c92f9f30dc5878139171d5f3609787c9280a2712be5d7c50f621ebc3d984f30dfa1c0c30b861106ce08e42cd97c701c2021c876853aaf931ebc3d984ef0c22163429d57c78f6a2592be2c7af0f6601ac0378616a46b203491a5335abce1e5a91ac5c1246a4cd499857c38b8a1e7abe0c5c32f7f09ac35056df8fe2103283bd03b1f5a0f9c83b53c18d561cfc9e05583845e08a4ac155f188ca5b7c92b95f122b95ef621f909b232d57c6af89650af770dacb3157b98c06447abdbc11f00615ed616e97b38eda1af43f486feaf5f0a54892543189061cf4a1857ab853e4d12bd4d7a522493fe639e8ff8af4b0a5487c479d8f3a00c2af3c59b2bcd5e8e3b695a0af3f1fac3468826af370be417d8089086d51c611a94709ceb018473a579787520f2273ac06300ce39d24c0c48106922602bc9c7f302f2185a8f1c7d723c6206209fc10f042e04fa094c7410e1d02963978313088a11043df8129014a1c92bc7c59b1f3d487e2bd921eaf1b225c42a90ae8dbb1cdc36e5787823a048432957858b7615a2bc1c75b25b95e0604d83632c2d5dfe8e08b34ad6b152c25c55dd8fde5a64b838030a967039403c4fd58ef61dfc2cd88269f53162c2804f45abba209a487c8cd121e0fbc79ec7ab0bf13be6a51943a9de31a64084869c9dcb3b940f981ef1df13b9677881f71fa92ae655c8ee49e773cec0f88f4495733d1c0f88f3c94035ad43c849ed957227b414f8a00808b00fc1938045215d3e7e1b487809d5f52cc0ce81911f5139be737819d03223e7a737ce6f03263aba18bc771062e1c82bbdc47f048d5de67bb850f1ee93dee7bd85f31ee95dde31f81eaaeeb148473e44e5894215f4272577184720612451c2770642228a05fc34d017d4e3e399872d271d5da6027852d011614bc35057678e5e499aa12c12328495d7e0258156aeb306140c180c9002e022a281c591095e140ab72c72b2dc93966031806507e120ee3c58e590c0902fe41d80beaeaf012417b4839920a20e4419886d00ca05b2baac86f10621734744574f8ce6194aba5c1ab2e83046c0c1573f846e0612b9ec3e3217a23b4249573ba1da1a6aa6bc17903a54d16a6b87a12689535ea6b87faa40f))) (q (ReplayFast.packedGroup 6 0x73c01c8894acdf0d2c8db561786c61c0236dc6b70db5476608591d8abb720849c055c5adaa001c166558987ce0b32ac3c6f30df61f0a37bc72d25b91bc637886f6a3eb086c8fa51d986ba476203bc0ed033a01daab8c01b011549fe283927eaacf0f9c74955158c1618f29d9c0f1241d4e6e11b8186912b225403c52b1868a4eca8fac57923e948ae034810301c10b4e44a82d2a15b12b49cd488181e201e20ecd22b0c35045608a888103b13b6e070930b256216343cd4ecd9db63b3428790ac9db7141c2858edaaa270f5c8b6805702a50eae39a839307553e0605b856c8c1318242ff87c28efb1df41804e83a00a3a0c0ca8f809f1b43846494f2b832a066c0ce8f2a9ddb3e3419283211dd93e3677483231f1953ee2eb931ea90705f43f98614a8c72b5c59f813917613ffe7ff8eb4a5434a8403c54538cfa4ac2a20ce471c721b9470b48f991f2150aa15ce8f0681509e02a97d8a83f12a4269541b8fc6500e3ad9718a6d3111c1198440a69b096434d533f84b21a72997c29513254c6e8f08484a3931af4ab351c7820a58c28cfc2412f6142be09c9512a123143ca7d4ffd8e3a15b27edc059233d3d861ce83009ea309848484e5381a2031417e8e5305fd3cb604e809b24e93be604e809b013211243e086569de71cdca0d4e8f802a009c7474ea581ee228a748cef922853a3e1c982c2919f1ccc4674e5385660e8a728c32506463d42726c3930f3138de39792809c67027404d94829c431eec3df86fc9be3025c04d94029bdf3ff40c88fa09ba706347b04db58b96576a6d8c57d28552ae67798ab8922f245c6d88e4d0642394a6d8c323064a3a42543c73729e929fe176870293431eec7ed497982ce3cb24a6c09b013211cca8a492b81a6034404e809b283d246604d8099267d245e7288e8f064e3a9248ac09d012e16dc2b648e38e6e4c6a46ac2b312392276a2a93b5127a1e94a294873a6d25152437c33306b6111c11980e090db15c42b684bb0a7e5102433c859061e59ca42cc03103d2596a338c5470ce2194241cc09b013a49e21d5c2b3067904d61d58135079120b6338869e8d5f18c435044c39b3e130c71e468190b22532314c53f0c09189e3e28d40849b143c28a824c8bab18b495e44ef8f621ebc279958889af20343cf424d849a38e2261c50f1c710e5607880ef1c410b4691186fe84fb09d413e83c6839f09d4168413d8fa6471cac841378f520f1a098c385284d01ee0e797cd0c3a1f1c3e287c9026e01ec5728c2b186e30bc3128c23027a48d4be58c39186a04c4618407b8c3a04dc03d416d872646c209bd7c514bd01ee03d81cf2f9a1874097813709ae04f40b68b110f8a2c3c3e38b07101a4794b03896d12ee2b5c49a88df016a0844ab8823d15de12241b58343067e0a541899409253105b603d81cf025e1ed40c7819903360e540248d911b12361c0b6820307f2110a1cac7c50f9255c410784c307c20e5226bc7c52b0e3462261c2111c4e367c17a82f305da376c205ce231c0e36cc2058e16872b10dc9e28dd282db1f143e48d912e6e362209bc1cf2f9a18743e387c5246a04dc5818b07161e2c34be5813d16122c44098c6a50262479209bc1cf00f61f1c3d887af0f8a20343e4818f0332066c09b8d191a225eac935816d1a26389c6ed8df31b3e0994133822b05ea0bb41798437067a543c37f84f106c6518a0b6c1cf0f8a34643e38d112f5649acacd897711be05b41b5838f091235820b6c7c71a221f1468c95df052a073cbd5926b00f620349a641378c3a073cbe6923500f61f1c3e297cb026e04f46a18d311a7205b46a295df2f560a541ca8bea82db5f4cbeb826502d90e563e7880d07060cf4181830d278234fa09ed2a322564af49f783692fae585a09bc61d039e5f2c0c797cd246a141403d87c7026e0e543e691e512d6232409e8d2918de581c1d383ef265e2f8c2258cb509670e3c8ee413da3ca25ac873861d0f8e04f46968c6d2a5253b432e8cb30947099c34e413da3ca04ec099861d0d4a04c453f8a8302790e5609d81330f8e1f145458d2f1a82189c69b8c75150e24541ca882d05360b2449543958d4a1f543a384b30d9624cc46a95db09461ba209bc61d039e5f3491a87c52f9604ec09981990a0a1f1c3d787b5026e2a2c6978d410c4e34dc5438747122e24643ea86a5072a20bc25997150d96105c499893d1976439c46a88df228a1214a9486e92cde1baa259c6a50faa126c24f8f15128224d44b083c526dd0e563e287c71a5e0ea4bf741378c3a073cbe5813b02665f3491a85050f8e1ebc3d991e512d6439c09b8d291a5a29ac53395290262197435786ad0c221a6441697eb11c6130a09bc61d039e5f3491a88112f9604ec099850500f61ec44069607026e29cc5f18a6f027a1a9c6999345052a0c4c390833d0e4a1654880413da3ca25b449a896b0f9a1b2c87c83c50536249424f913e826f47944b9893f0f9a1ec440686a502622f9c09b84d509de1ba439e95211a761c8418693072fa504de8f2896b21ce1ec43d787b30c2219742e995090e7a4be469d413192d6439c4b9893f0f5e1ecc78a952909aa1974308407b839e5f3430e87c70f5e1f243d9946928ca0e5403d813d03325f44312813102722ddcbe584b3246a2e245c88b8d0d4a566c3a389730ba624fc32e8f1509aa1842098d7d107c2) (q (ReplayFast.packedGroup 6 0xcda00ec0150039412e394904a90f71f3443d50a5a4b24dfa344c6892bdd21d643a8e889cfb447c73e856c8efb1df417f50a38a523b560df91c69d9b018c11188629d9708cc9d24ec79d8e3b34288850d0a123b2a763ced51d8e145c2898ed29d8f428c28c8ec69dab3b548525087a9a2421ac1ec7370b6e132c2b4583b8e7a58d2c1cc36b306f16743c85835919a0fb2c19c42f2ca155be20b93f49627059c589443f8e7610fcab793a0af871cc4be1548f8fc653d4172948ea4b7171429ec53d24b614eac18c1810842061a9b8d37126410b6616c82dd0efd60be3f69615077211cca9a582d8b6e15a29dfd3bf0ff560ae2cd8780b0531d1c87542518d92094297fc4cb25fd58ee3f186b529ea58ecb1458278e8e5ec2817c63b205d609646f8360b047098434f54c18f8e5302c10c58f27b1241e3118906b03f56c412c826b2616208c3d79286b03b0d9c17f581b88f2087285dc0ad09693b5676a90bab033134c02a856cb02f0a7ca5d500ba01635dc3a68d7aa0171d043a38d749f5f35e46c0873f1afd37be6f78eb29d87402c7d781911d8553be047806101ca53bac0ac7ef0c2d604e355874d0dd520ae10d821912fd1a1e07086870ee6195432887b90f7a20ac21e8726b023170431e57138d4a54a4b898f14aa571d04a959454b01f1c9438f933586c61e0a4a9c9530f153abe3a38eaea4b34cd430f9258a66b2bdc3118cdea3a74cd43cf4f8b8126474a776c05909a53bae7c58eed1dd5603620e841102a9602e30b811b241160260b383f0b00f059ca70580586360a4ac01c1e129b53fbe3f388049d2f3fbc7c981911d2d5f161b282e0ae1b08cc23e5575884e0f5c3dd970c817f09ec05f480787ae1eec4035167a2ce0fb2a7dc7472c5d507623293f5abce591236dc72b0db54e3e34194fa826f0a7c49a88bf026e1b3293ac6a30f4250743905063af961ef49954e49a48249d23c2d063101a1e149fa8369047620841068211013239243e3880d0f925b74a7386af1f2e15c2724c09904764e04b6e8e48a0c71e149fa938f101d22561cd84988f0b083410888210476166c3c293b930051e16037806b104208ec2cd889503c21a3cbe2957511e21e1244ad0310f0a208411d83690896166c32e889520c6600e0f0868ea0c701bc03687ef20c649da44ac00500de01acaac8a5b133e25fc30e8623112a292a3c2c8210b3649c49aa8784af8b5f143189030a7eb4fd49424e5583223952c00c6072ee15ffe09c8b6eaffb1a943ed87acaff71fa433e97f98eee208a36ec4cb0db9579e24a84932bce20927cbc0592aa6134a7c5c09f1dda3e2c1938f96afef027c1918f0cafeb4ae427d57f3803200ac0a955c981965722bf8c02b005e238c26957ef829e051c74357e980b249ea5c4cb89161204e461857618e825beab9dc42507ad5c763f48826a7670d449d94db1812a36c2aa7c1212a9d56be33b869b0b161862a56c41d29594e4e1d893932b5d5b8608e81eaabf7047411481eaa9c304e40cf96e122c152b616e94aca8871cb4a7053c38f5e43ca8efc6c52f95458e0e091c69a8f10a448e4cef8e5e0c4c1a042bf829e0afa65fc75d104931e6ac891632a991d7e3b0875e88270ec4209814d07b51d8e120947a88031d8c200912b0fa21f4c63c87cb08e620925f6c4f305ba1c02589c7ff033e21044ba4a958d7e13dc37e404d80ae01340e8440188021d8a51cc3930e6a48823b1c7cd1a4d1006b8e97e90ec61004a3b4a1b85665d0a50bc3b12e02103c8ef8492857f0afc8cd44018eee1de43e987cb1626100450d8a172ec2318433c92a309e618b430c8611046e4a942ed90ed2fde05fa200cb13147219e49518ce10f9613cc3168619288610049e14a398e7a1de43bb8b1314721f4467784730fa22a5454987cb0f42209c33f80e1197e1ffc4b9883f0f1a0dac1ba8bed05ba5cdc0438d4728f30bec6cdc2951b3532fe30e87d115262a5487680e10d4209ac2a04a398fa21f4c65f87d30cf24a8cafd945108f628e4a3c8ca2abf74a8c33c8a1b142e318462b862d08da57ecb9d57ef84d64b32bf5c59d0d35352623492a296271f443e98b131a92321c9bec6792b0132fe63c8a93152a32fc23494510cfe03849be826f09294df63e887d3082e31e2780c2892dbd2c4e3bb87790e7a1f443e987cb0f425fac41392a30cfe31e45498a95077203849be87ff0c3a1894589826b1e014df64b6894926fa1c3abf5c7d308e631aabf4c7cf1a3d5c763e7876d1a3d54065c6813918694f565c281391859409604e806d06ce540278cc09d0b264f52783d0251e323c1c1908f10ab9f16dc2b84fa79f4e3d9c0c68eba8337573cb8e8f31033639c2b8ec195031e397a76acecd0a2a3b52757c6a52e390a0603682809d073abc74155f5874e57d2bf1c73f0f155f5639e96e4899f1cac18d84cf25295f4e25d853f25a556668b5845112ee460446f873d2b32120abe8c72f06261c92be5c54f252d580611493cf023a58024afc73b12bd5cde39c82b729e95c662bc822711ed4f661b493d8acdf06240aa9020a09f03ccb37502b8e6e499a812d025209e0c948155025864e0c8c81254cf8466533ab8ac35d0f260e8a953c0f5254d4ac63bd87830b2a1c92900c5490ded466e1d983dc84ef09dc958416b82d6466c9004281850242b2b77c4a709f52256a7988f0839f) (ReplayFast.packedGroup 6 0x52a4a4b87fb12ee237c74b899f149a595c17782b72d3e2742b2bc06d00d23eec17d96572aa95a7e518806b00d20dd47378fbeacaf0dac8e454a98b42291aa4bc00500de01a452a8ab32767132c29c53afa75e4ecaa4ac62304822c4a9d9ca4700de01a429c51c98f9e4722957c26126e9472639f93bea1fb1cf4b555021816a3eae39d83429f4f070c9ba45a180de01a42d04f9385760bf21d0c3a113463d4e5238639148e3a5e03780692ef939c619983a29bdf03b407791f094cb4abc32e806f00d653cc1e180690cf229948e481d294cb01bc036801f0026055c4db8f651ea623c44d786e50ba50e861d08189148e1414518806f00da01ac034801f002643f44f98157131e066c810823d0d2e18b47d38a5f21ca25b44bb88bf11be12142258403141a45840b3844f02763e947388f930aee4eca1d0ca471462035c06a806d00d601a41d08e831d2e525c30e90fd14ca2a347d58a0d08fa37ba7d5c06d00d6100cb2b844b295229c2532ca65292a2832532c06b00d23a0c532862d292e01ac52f85f31f59299603580691d061874870896b12161f4c7d5862d14be19cc0b38a650b9617dab1ec3b32ed543f687e8a8887430354063818904e21f2440790f30e5a0e82adbc62314bd52a63729180a3930984c224def88a237ba87ed4a921f92946037806d0e7a1d1c3a08a4f23922942a9fc6a509ba1b2c9b58f14a1fb202c06b80d5291a11f400290fd14114b3e06c80d700de01b43f192cea92b1fb4a4a548580da01a417e53d18e6a4ff29b6c06f00da4f429a6c6a52d3d43f6036806b20ed4246037806d0d7a1db4a9f4f49a8861ef498f44198f82177c18d84468463048c9c3823108313bf6232965928392afe3fc896d126a5c949b78abe9d4f1f443e98a1293cf279c76e96bf217d38ce7d790a083a301a403581d093cf3a9c8488ed693c709148f880ef03491c9ec00973f24ad184e26593a88bb70a5436e459f82ce448a24ec7430b3e1e2a16fc7c72c7a546a0f9c473197d07c6318934c83df07bc0f981f11e9107be77381ef1df905c64068796810305c427d8597223e43f404082df304605d691e91b882e301a4040809705b6021427c973901c1020616b82db05d6021404082ed0de61bec37c82e700d238cc27d89e701c205c403480310bb605d41e0951b03c604b4a3881c10c2505c617386f905da0bac71984fb13ce0b5c04086f30df601a40b8849d25ba2034a8d449d8512546c406834282e31bcc176808105ce1be417589e705ae0b7c393833b00d200c40868f0721063c7c8298eb1211e40b484b89e3093a05c24f3c09b013a279a9a7c09926d904b63d987b5025938ce2c582df0b2215aa16fc525009e129c173806905be38cc27e80d301be5fc41704f0386423c0a719c525009e129c173934e93cf38cc19d8f071d62279a9a7ca8709a50b7e292804f05be022c027852505aa129c16e94850d66176c9a786312b6d0b7e2538525009e5f6403480c5019a3c7427e84fb05be1bcc3ce50f1813243c4c4096e0b10b1fcc30b94f30f821e72640c7d119011e76756879cb107172c65858818f86177e2ef85dd006161fe39d95ceb0fb2094347587b820e123c1d141b183621852c3cc6a1045e1a62c3bc8270d3a5e3c34c58758ff625b44a493bf06421c3a451c7cf0e7e566c9e095df277e25cc451883f01ee1e2a9e0c7cf278161cebe8859525f1374e6e98eb2a3770c4c8dd587183d2177c096416f84460f9c0b79588a0b3026c82c519981224662bdbc465088143a687090e92a994bbe8bc92ef2ccd415685b90550e1642aa342c06900965eda0f2c1e50d0a056ac37c61f17b961b62eb8614b0d72b9c634862318e961a62ef81529ca339447735867a7424d6a945c4c52515402e0498345236d3ebe8058faeabcf119424b5451a8a211a420795e6b0cb16ec3cf856d01fa6172c31c3132dc96186208916c9f6346749ce45e98bce17a47d8585f8f761efc37f585d8ada22264448568b0b702d439d9562b0b35b74070826b0d3d5676339971c86230c44362959cb0af153c37b5167a2ce1212c2ac41f16c5614e32c8c42b0a31db496e584f8d321a8432e984ead1f0adc1c9968f2696158c1a1584f847a3a42a41c67b290561360c98e5aa3db12148f691e4b08361045c8584b96222e4409c8c38988f311c5ad58498cb22e42c22c013003e01a4c2241b18d3a06c41159842b08f1964658584582b2074215ac2a9056a00c29ead3d51609311e32c8c46b0873bc4138869cb0831964693583f8cb23492c10cf4d1d1a3e22c09c66f2b555f9e176840cafbf09d4bc695889d8f040476343f38d160fca9cdc12527355f063b693a299031f4c3e68c80a2ab59648aa578f82126082bc2c7d5302556261a89588a4b31194b2c40238d92008a421d25910854bfe39d92fea4ff15dc93f4a958fde2a52b8ac10b2e29235621488d4af072084bc757638e665e1218bc6c1062d5ce631897e6a96700d4a5957338c725f02b83c7ef2e0d48662ca9218a2e31ca48b856ed80da5bb200ec029003921ee3fb887aa2c714c48b155fb840257ea94ac72b252959c63f597deac4b1ca4bc1560388ea580a1dfc3bf2ce1489e1de9226abdf0274b1255bf8af65cca4a7c7d1129d46be07491aea9a30994adf43a187660e8225bc7d7096d4dfeb439762a4b3526cb9c4337868a)))) (q (q (ReplayFast.packedGroup 6 0x1a4c8218f57040e031c78545a380da01a474086931d410db60ca8003148e18b42f98a5e81af01bc0368069207a3a6c7f8818d1eaa081c78480c7806a168a050c06f00da01a405080c70aee15e474d903f03221a4c7f840c780de01b40348e9f207a06442c18ff30d26410a050c06f00da1a5c34880a103223fc42c18ff4814301bc03680691d42160c74d400380da01ac7ca800301b229c2001c06b00d239e40ca8a47146216e4316823f048a08f41d081cf0c3a1f3c3fe8973107e25b449a8f5300de01ac00f81970006031c06b80390076028479991191f1d0286316861d00d61b8c27080a10d9e3e444ed82b7152d035e0ca8a470c5a073c30e800500d601e442488511122240c06b836d0b061384b608aa3152619cc7e7436d9ea60e84037806b003e004c799911902ae3e3c1e193e081af291c0ca862d039e187451887cf0ffa25cc41f800500de01ac2db80a11f8615ecb5585aa818f1f3c3fe896b1216297c270865f0bf50286372858309c25aacb608aa315262a7c2e095d8800706541d081cf0c3a28c43e787fd12ee237c3fb80d503da3d4c002806b0006031c05080d71dde023c7f3920f06a2120a06bc06b1f2102861d08005018e01e4424885501aa07b47a98a3100d6007c88c8ee705de023c0508f2f06da483a063cf53074201ac00f8039006a3b9c88c8ee8800706540e7861d14621f3c3fe897711be25b449a80c70dc617a40018007007200ec36780d7039e1fdc7a983a100d6017c8db8899059a0f8421b967d14d117a600285e9131e483a2f4c195039e187451887cf0ffa25dc46f80d786a20d1c24140c781aa3d4c1d0800501ae031c037806b003e375c7999119040a3e3c7bf80390122483c1a3834d1f3a3e649438e708b73073c0ca861d0f9e1ff44ba8841000a01bc035819f034600dc2f485b91f0917a60e781950c3a1f3c3fe89751082067c0d18037000a01ac43f86972cf23f222dcc6970d263f0cbf68fc4839f073c52340d5948e065431689c11ea6268c523819501aa031c7a982710c6e28c403582411512297c7c48a3121ca25d442080d914e21f3c4c78f53003e004c0a980d5018e09c40ca861d07420014037806d00d2059c0b08a0d082227cca32951d13c639747a08f4709be4b1a2d0c5570ca1036652380d9039f065431b8a8881b3073c0ca861d000a01bc03687010e7a0364a4d85a111e2541c32e82c70c5a296a2d0c06d00de1c0439e8aa32302112cb308a3681b301b4037861d000a28c406c87e90e061a8ca4885a1149a18b454b40d980da01bc380873d01b2035c93b87f10fde284c8748aa28b4318742d0806d00de1c0439e85b90c5a2a7a2dcc7ff12da25cc49a883f0da1168600285a11496296c47886792a0d073e0ca861d000a01bc036806907ca25cc41f87010e7a073c2d08a5b29361fa452a94910e062934351878d06d651e20e7c06d00de06540e7949b0fd2524438186a30b72403c2f446d180de01a436596530f1517a6225861d14620f944bb88df00da01a48038f5307421fdc21b8a310566366c559964f13bd16e63f4949121221f440378069104e1a4429b84bb14d24ed453c41cf80da01bc380873d032a187451881cf0896598454690e91419073e036806f0e021cf40ca861d23022a320cad4a9032a3d4c002806f00da01ac03485b90e021cf42f490910fd2524438194f30da226c429d899f14aa292caaa8a4d0c461f44b928fcb208a3b7c9df816701de073a4d8c6d100de01ac03685b9032a52a42f487e90e0653cc84894910e021cf400280690b3a27444d88a4b153a2a5c29c878b09765c0a4d8cf5300de01a43e889eb133e26c44d5938b0a7127ae2ce962c93a300142db8a548da316e40ca94a90bd252dc034806f000a5df452c45e980da01bc3808f53000a28c406c80d701aa01ac0349277259e1fc43f7847d0da229644da8acf144e2a8429d845102ce3ecc73985e9033a3ed434a8f828da3035c037806d0e02036493b87ef1ea61b444d4c9d12b6e26a24e8cf530c46268a368c7ef0fe23d4c03586d1136e287c55181671f951b4603780692efa16822dcc195000a3a5c52745a180da01bc380873d000a28c487491812d9628220cac0050b7252dc0ca86d10b42296a368c0d701aa16e4a5b819522b61f9c23e87e51ea60014518806b0b42267c5048a4b08a217ae0b38fb6832b16e4a5b85eb032a1b422f5c41f074106562dc94b701ae1b7c06c8783296e01b4035936d277227440ca8f950dca3f4a0cac0d701aa11f403481950bd63b1451b8aa293a301bc03580691dae06547e346d181ae035423e86df01b21e0c7a98a31136626dc4ce874708a242822dcc9ef13a23d4c00280d7018e01ac0348a59136a2adc36885b90b420e8c5208e6e8da301a403783a1000a296429d859d0a7212ec3528f5300da1b4417d82b3086e27ac2d08aca93d73abc8078ace8da30dac1c98acb286e1e422dccab70d4a01a4037800514b214ec06b80c700da16e496082fa8b732adc4f5806900de001452c853b0a7212ec51882950da224f446f8fbf0b722b2a528c06b00d23cac736818f1cb927be0378069276627447a983a1000a28c406b80d52ab2267ca5b842b2996296c4f78a0908fa11445288a55272e1cc49a38a4b052a167a528ca5b0dbe036406b878714a21e0c85049d19ea60e8400287cf275e) (q (ReplayFast.packedGroup 6 0x16fc367c0a70ad91ab618994812fa1197ea2480fd074517ee21491248beb17d421e932a8beb1cb42a797cb0e461af493845a9a63e1ef42d445ab92aa5aaa2d4c54f2f9610f432a415b8ce6056cc2144e38006490226fc0030ce6501cc3b82be87d3051412743e58be65c7a15fc673104501ae15f806a849f000c41e41d180060aacbae86c33101073e7df89232d55066e18197d482d71ca4b6d4165ac8a1ebc3dc865124fa203a0adc63d0fd6056c9e2944e82b31db4a2e406f8ce61a72036c72f101d01ae0019067261e0c3c2ef406984324efc50083550af603d48fd405f845208041384021840e0552009c0ef02d50016001814f23a1000e00180050862291c00286370025007e355892680274424002c06f00d2291c002861d2ef9001602f80030026001400f802102ae108c990815880bf01b40098003000a007c010815708465944001815902ca017c00280212062203c2b091930cba1cb4225819b2caa01ac14a85f50b562afc4bf8aba8337004c0018005003e00840ab8423148e056426f839d264216dc2d19783232501b6001826702b101ae0098003000a007c01081570846521202fc1650996291a010c02100be05940ac90190421008600184df09224f3c0b28a470996000c26f8491071e01b403480130042074202fc4df00060e3c0368069002600843e487c70586017c24882fc80bf004c3e484df00060e3c01087c7058601b4034805f09160bf202fc4df00060e3c0b28159042215743e387c909760014036806b00d2557402f819b039e093c4da89991356534c4cd41cf9bd60f9c506419b80261f2426f8003071e00843e382c302b207b423f806d00d20f920b2ca47000605640f684df000a11fc037806d00d2007c009816508461244245841705de055c29b85390b3a1874108819b0aca1564407805f039e0f9c1f2cde91b1a37d401c8e54839f000c26f81650922122c0098005003e108c0ab8a4700d201bc29b8159042215642b2880f00be07b423f8deb1b8a3c8c6c9405f80de01b4035806900be37646e78db71bae361c6ea80950afa03b401b81970432461c1a88dd082cb01ac7d680691d820594001819102b24c8426f8003091e40220cdc4df00060e741b58a271e42288a0b2ca470006059426f839d000a0dac0378069136a26cc0cd87d30a6e14e42ce861d0f224ef43fc419b800a26d44ce81cf2d465acc1f441658026291c26f8003071e01b4034802105fa482c1614159800a268c2718005003e004c0ac80030846054c035806907b2066ca57869307c905665448159000a267c26f80031336138ca3285a914ca1244a73415989be000c009801f000a0544271806b00d251942d4819b02b212440b245a98c5a291a271c5fb00da138c03485a905f90fa64d4800300da01acaae844b09be0e74002806f2a1e0fa22fdc5fb000a138c00184171d4e197c4ce89a913360e9ca3291748cbf17ec00184171d4e137c2488013003e00142718151141a01ac034865f138e27e4afa813902c9197e4e086232bea27ca2fdc013003e0014271815109be000c1c7806b136a272455089ff027216a42fd84172ab21b7451394d912f117ee00289b509be000c036806b00d2066ca57861d047a123c2019807144d16a626f8003071e004c01085a889c7000c21184e3279d17d626f8003073a2b2c55b8acf23822b02271c005003e004c0a943a1893600321b8c62316250566001806b00d2066c2488e64800b2a24001800502b210941b8415982b2137c001806d00d2004c010838f085e074616182fc82b300141d0800300d601a400f8013085e5ae40e8825f02b10e86001806d00d210947c9400589c60e8427180030bd2103c00245e9884a16e61368494800b18742258a8d00de01b400287010e7a4602002c00509be000c527839d2a6e29522d5c7cd1585138e26f800300da01a4009802109c60e3c17e85a985865284ad944df948e16dc26f44e3885e000a1d0c003084a0e8226fc4df09c5168e39693fc89c727cc27180032cf6105c50644e3948e2a240368069297e187451444df800601b4034842305fd117632e84a2881f10949e781bd2ca10fa64da89b3136e54dc4d743e580de01ac1f4424f8322062c6c2424b827245ca05dc24f0176092a1d0c63906e3000c035806904da074a0e7c003081e522a0cac167074e574a0b2cf2b309a294206cc3b32f6d035e14a8fba80073d4c00189a281431cfcb554003948e06543168a5f0006035c0c8818b032a02840e780d90c3a3d4c1d0806f00d2007c009816714e2283420881571cc659b480796c11519035e1d081950c3a03640e78a470c5a035c4ba884112da22fc001837102ce283420889f302ca04ec0d28039079905960508a310742065430e80d9039e291c31680d712ee237c001837102ce283420889f3090a25b445f827d2b12468c423889f1206226c468889709120d1c4c78a7102c205943e8896b121625cc49f800500de01a402f96d5105e173426f86ad1d0a17d434b8ed308ba03dc2bc8f150b510dc60ca8a470c5a297a1b6d1a3108e5b5206bc7fd07ca1f3c54d40d58aee138a050c003032a01bc03680a10d2e1a444ca81911fe20db47fa40a1800602840c88994818f0dc48e440a1832a000c05080d51ea60e84002806d003e035c1b685a3031a031c7f98f4122325a247f540c780da) (ReplayFast.packedGroup 6 0x3e3c7f38c5e9fd745846194fe783da32846748c2323ca25ac22888c912da22fc3e9934521be458496891ed05460de409fc18b027d3f8e612949d18653e267c78c5f194247944bb88df02b60d841b58f8905664082035c1e1076658f40358fcf84764d6a7e2c75b266d3f0e1ce8fb58e6648827cec66f30d93e6e32e95aa9f331974ad84f958e8218127c9c6bd2f953e3e0ad8cec9ce31d044bc44a384ce40a473884a288bb1174a814c678ff647943e98c669f1333b46748ca117a23e161ba83609f071dbc3b880e08b2300e46f143078ede0c1c2c892dc9393272496e4f7f877208d42214f7b848253827abc67f267d26c633e89b09eab3f544124f538fd23a5a7a3d7bf01c13d161b589929e831a2433998429d0f3a1c4114f2f83a25522795c2411f7d3c8e39e82be9e3b1674b734f1987060e440704f0b84560612784c0cd01ba09c2345c7eb0d165fe277ed83929bd3bbeac891611dd30a540978e809db711e4b1141958fbe0652769c7e11d0e5682740d37528ea408266fc2370c3527ce37c82fa8207040c04549eb86ba60724d4d5df184923c617c922b05f91a1e88780490421121e5348dd6881f033c06d80dd046608b46eb8565041909a6119965c82b7056c232965904d210c4740426982b6121c0ad89eb19be429457b8ceb0fa2056c0b28ceb08ca59644d489f31336308c5bb95f518bd0366bf983dc809b1194b2c840f084a01343f58e6e809b1194b2c83b311e2036477f84252e764e1c9899651279e0cc4026828306ae095c13481452bf600c418e85510d0d3976b2c8abb87362aea509d09b03d60f048cb49f3890e1194b2c82672642579c21783890c7a128c350867f142527ae136983282cb19cc0b249a988ca3bfc21196012ca1056e0ad89eb0c3a292439985bb2b56267e72e86a08427517c33f821282b7056c3e28ca119c627ac4f98b772dae308cad2949318be4ee457b8cdf08330904c03415b93d6338c524899f16ee26a4339868928be5604731815a8007000c20c4ecb80064162753c003269d3a8600198849d3f000c8784e9b800662022efc0030bbd3a5e0018efc9d0f000cc3b479d80061e7216fc00305bd0ad600182b49d0b000cc33468780061a1a740c0032be139de001978e9ce7000c7654e7180064dc2737c00327e939b6001941c9cc7000cc0f4e5d8006474a21fc003087d3956001922c9c93000c72444cf8006133a726c0031e3137ae00197f09bb3000caa74dd780064c426eac0031d0d373e00197729b1b000cbf74ce580064e4a3afc0030ebd32fe00191ac9627000c8564acf80065bd2565c00323b12b0e00193d89583000c76d486f800621ba098c0030261219e001886690b3000c42c4abf8006546a55dc003245d2ade0018f449567000caee4aa380065e02550c0032ce52a7e0019234870b000c1c24a9d800646aa54dc0032e792a5e001972c9527000c9854a8d800652c2544c0031ced0f8e00183e28427000c1094a7980065e42538c00322f929a600196dc94cb000c78e4a5f800657ba52dc0032eb9296600193a094ab000cb2d48e38006238a528c003289523b600188ec949f000c9eb4a4d80064e92525c003278d291e00191c2870f000c1c34a4180064b9a51bc003260d28c600192e49453000c9864a27800648c2511c0032509287e00192889427000c9194a0d8006445a070c00301c1282600190ec8063000c01849f9929225024f7c00313dd17ee14a85fa93e753949aa8022933f000c4f99287133e1ed43d787b104a25e74bcc9453197e45c4070843d229d27ce0018673103e1a24bc849ef8cf24a8c895863108ee4c2c2e3826b0d3527ae6748ce3194227bc4f989eb29262bda4f5c7c516ee33a412089eb184604e48798bd1053e4dec7df49eb80061f146748a492db227ac32c883d19c2337c339958521e65b7492b958130622f4434f8c5f06ea61ec0b38f9a93e7000c5bb8ca1149233ac4fc8c232f562f444f9865919c219cc34490f321ea1ed43d786712c9261624f9cca118462ddc57b89f302aa04e46e18659086e33844ffc6732b0127e66758b770f9219644078ce10e5a19cc8798ce72b022f4462f83750fa647249df8ce50e7a51724f9cceb15ee09048798bd11f7e073c46d873d12de44ac8728cde93df27cc4f78ce293e7000c6748ce319d629244f98c232f564d145e8829521e602d439d90210f6a33bc1a0836b06ae0e44bce8ce723920384bfd8ce493e7338c3e489d093df1f144e849eb876611dca389256907b000c3f086790c5e20f24f1c6c32d8d277e1d9842926c1206e001881a93b7153477649d1a1e6486c12849c9a23e1c1a472c8e50f15271e09b895493833dec79c49b787f25cfa4dac30306d650f24cdc7ed133518a639e86289367000c3f497fb1e8926c6001940b0b761ccc33f83870f361d7485d930a935f098435049ab96ee26a632c8ce09347617405b801b2239267e2dd8733016a257c1c994f727da47324cec73b24cd266e00184692add227e211838f0566227a4ccc2951a8d265604f9704931f1cec05a834092f320fcbdd878c924f000ca2992eb2a89248e39a8e4c91e3000c3f69450913f50cc18091290931226e00187e928ba5fec413873d06d25504988487f8e7a44aa41ed87722551e4685a90ab0c923f8a368c003265607a498f854f0e5210f47248723250a))) (q (ReplayFast.packedGroup 6 0x11026a3c62d09e61fbcb4c8d468d0b18b427987ef0d094fd616b93f4a90b0b6cae0982b2bfd520609982ce8d6351d469842cf9192059c8af83f104ea0d441678897105e1ac42e68924a6671afc27684c50bba5ad28c1c42926651a16c0587bd0bb237643429182a7db18b49f654798846099c9c59321237a16dc34f84ed098a5e0cacb53bba776555c225959d1a6151d63a090e8a8d72a5c015824ea8cb0eb4a44546183c24d6aa2fc42309455146339944faff651743bc8dd6a48f2b1c9788ab48bab491c2ea544b82ce4b42a1bc62d200d50ce15d86dca8430614b9f822b0929507eb088b7aa83b1fa431684f32412426a8c1c05923050fa621483e9279d4cee214826d0bd23bec11b96b8829b0ae40a6933aa59b08f432e92cca3df18e48f753f5861e0a4a9f6c5d70cde569a9f0cc732bea2c329ecc26d2f114f5e3f484dea78f1194b8e52478b62491c98041d584da0752980d2a3260244aa923c5c309e64a8c33c912b0c5a491c30c4c7d8fa21f4c63e53bd8e82359a9d9c58f0f014ebe2798ab2a74b5e6c86c833ca743079c52a86550f8251c252ac1e70cad078e01680171542295418581e301c14a963f580e1254a1a3430a5397af3e2a4c7fb4c7b8f9e31ea9c9c3c130e14e2e9c982b905564e2a058c0b128c1351e6a3920907ba053c6ec980aa4131f041db9208a7270f5c1ef814f14e14e2e0028a7107b1426e3f784f32d32536c9e29815213618629bfc3b3224a4decb869136a6f70ecc89292f308814dc606d831d26e103661da80d8a6e3118c85e536d8cba3a424f9c9f30a6d0eae39a83ab05660e4c86c834305f60be4214804898f71f443e98c7aa69f1cd4b4753438ce64d0a9a3d47719394d0e21d88269427209411a8a12a67f0aec6a3533780920bea996c43700920c02994c7cd102d4c4e228836129464d7a988c45126bd4c3e32e859d26514c360aa8ee6a6170a5454353078c62128a975c8bd119244e2973d0bd226e08ccba8521181b6118c90852e588ee29a296ec42309462dea967c45127d54b1e30f8d10a5831cf4833529582123a9a944c42f071e50a252fd1b314be4dfa942c4290f920ecc89293cf05560ae40a28dd518cd4a0e0c594008d73189458344c98d7213223b5c7c3024e1daa93ec0870a794906a129214a46b3c2434d5233819a0e8a918c4731ea9132626493a8a45f047c0a94385870a09bc24b4f479e8e19f4743522d847210321fbc30107ee0bea915c39f2f851dae239921488f311e43b5821ca44319e434f44cb89964d22903c2bb2e8547ee15d9124a3ef0ee4b1c51d9857a0ab401851d3899616dcc1e9295226214ca8e8c00530c147363e386b71931470e281856aa00b3af47b48197200946b62df85af01c146ae1ce934aa2a3454408f519d8fda11ec33f8826a30f419c399918730c93fc67f88d10a32f344c3118b08a30f1cf4a35517d8e7a08728bad151193145c61c98992a22f117ca1050f19a3a19645c350eda8d20a7ca314f018772117ca7893792a663c022e2c5b30b8a038285dc47901c142d6187833ca15b509477f418187620fe40c0811b07b142ae3999864a1431ccc2dd98192ec542469a18484a0cf1cccad4505980b65a2a821cae50c4630aa81fc58b2fe940f645c837c834b0d2490381a4a063467440b50198772117ca9a94f0a01f09ac5614ea182f63a82803c6791d0d3d5e2069425290d3d1e31c8f5714123d1a7fac45f09293fce350869d0cea28227f8c623160d3f9e3f882dd083a05cc3e4841319c905ce1de8172903718e440d8f5714113f8e1dc961508e650942064f898896405a3bbc7790eee0382797ca090a6d38de22f84172439373e3f684731e5e60ba681c5dd263933de91393b099eb0b5415582fc88270ae42094cf3aa9a56ec1b04ca98b7640844af94df00b6507a652c423279e0ecc89782ab0572295c3e48dd918ce373c6c686bd028a2dea633cdd9265926f63e684a3237a4c8430e836b08961fe44bf89730cba20fcc1b91928ee317646e7443f8ee23e3c21f8ce31846581c5e8477182b6319c4b6893519c6090c1d985a30ee226f468147718b46056c7c78c6712da10fc67187710485309e3388919076644bc211913703ce2a6c44ac26f11292f4e4b590e712da2524bb096c926bd1dc61d989350ee25cec14a8b7da812339a3b8c77116f70ecc8978423057244dc9e78a53823a054a3b8cf870046294c94c445d84ce1f3422e86a1089616748ee836b140110fe674815b1f1e319c4b98ce3048610fc39d8e7119cd10fe4b9883f0e5e10fc5bd880e887f0c4c9c6872f293a38dc39e876f0ee24a0c3c683e30a9a0dac220843f08892dee18987b50f621104c3992f908c21e0a5bccea50f15295e1d9842326c1294e1339434937b5d4ca04424398be3e245bc8f8f0fa647944b5897721ce232446f8b7b137a295c5298ca9184e2df4228954d228647dc968943b0906161c11282432e6126f665091e512ee237c4b588c921ce25b445f87d308a255348a194ed26be47b4241873d0b0e3f8c10d813d22c259fc0fc89bd17e52dee67b8bd319492de66508c5f1f123e3c67491e512ee237c22890eb0e7a1d1c3a091ed06c20dd45e88b790482277c57b4b7996f252745bd4bd388a2479487589770e7a1d1c3a088df19e633d41b0949d06ea2f4a7f1cfe31f0a2eba7c4cf8919c6) (q (ReplayFast.packedGroup 6 0x57f45a24ca5a10642342839092993b5d04b0e818299272bbc3128ca098fb4da4a444c5b8e7602b491f414dac22053262cc0b300b2558a613c153005a0474bc38fcf10cd12e625c87b90e050a4e16b829297fb4da4aeb4a1385b60e0c17c49958f824d0cba7482ba3ca39c44b9414d9de60532342c63d21290536982814c82e711443b1414d829a05cc342414d8d0a05344158c7d085234b469d86a72f5120ae6498685932a053436f87f70d0a284c415891916f6517ca3c863c905732748a587f912da2524923897711be25ac4648bfd004635c46b48c8f199a2c8c6a690e92aae11441b081670ea620ac122915f28ca0faa5fed14b17a632e2509ca1312323292509c685029a0ecc5fe8d47087e2d9c5094bfd9972426c21f8b6717a72e346398bd308a2350a5f6c047059d1a163f48bfd029a1a148a58a13029a1a1465c949b0896452c5c68bd38ec62c32509c0231a591a163428a1307660ae434287e90f922f4a509c3b30fd21f241ee97e914252f4e93d8a1296cf1894586468597da2d9c27987e92d321a141ec4b6796ce13cc3f4969905ca2f4c5f6c4f30fd218b49044bd387ba1a163e489190d092ef635f96c696cf13cc3f4870316ce26843de84f307b218b4c054b6789e61fa438187010e361ef44d09699217a445430d8e3529b505360a68b6702e710448928919082245b415583b10fe20b740b98413213a1f247f38dd51d3e536a4dec9bd19d92d9e4ca814c962f5d1448c824e95d71894588499587621fc420882dd080a102411b8919224a06042eac3b10fe2104416e84090f9205ecba28a5a829b2fb42ea843f250a26545758919029a29c4017802d07663e1c9b894db03d617746134aeb95d610a4640891907660fa4892937f2d8600b489b80db03d6177458b87f912d6439c2a586510cba58fca188c70962f187c497986f1fbe41b46344aeb990210a48928295137a1fe44b689351a7e502469849bd8c3e346a4cad2850baa10fc5f68b17132a2bac21189bd16f52bae64087f9266625dc46f8bbd18b62bac6468bbf00463efc1208b66977b25cc41f874117a63164b558bbc95b7114479e90db168a1d8c56d49958fee10fc58b863d25ba4c4a034c06909050cae86d83750b3a120c22590bd06064ba44ca832a962f320430f862516362c5458b8bd323c9322e32c8c8aa50b324c2ea843f17da2464652928526264ccc8a78c70a66745ac3e6933317a650c68b5897711be25cc41f8cb717ca3cf486d5333a2d625dc46f948b17f23e14665531398ee1f4c3fc897711be34c40118b11283a32f2942c62524724a645888aef15ce0dd43e69312a29f453c5dd4ec7970619646874bed8fd21f2448c83b3292e2fb421483e92d864494017801b0d7e44dc3e18e9b21c52fb62ea8bed2ff60ecc3f496491232525c07087c92fea056c3fb8a690c7a1efc76386a0a29318f49eb4e6d98d619645b04e538ff225b4353946b12c138863fd8cf592ee237c4b9883f06ea50c4b554c9392324a125fec423123239b25f6c7e90baa1efc509d7fb0766525c48c87e92c920384951867922561f24534869f1482291c080856b2a5e51fc2eb8ecf03d21bc452d82fa8f7f0ecc3e4927b2fd20ae48cd45d58baa1fc416e975b08221efc5098bed0112104c0b98cf500624f647294bed87621fc420882dd080a102411b818094270ec43f8841105ba1014204975b02f62fb47cf80d3049d1efe2ea83b10fe2104416e84730809175650985d5123251e22eaca130baa2ff4044814b08525b0c3dd87bf280a4e2c27684c51c4259942c7853697fb175450987f71a8e32045fe986b0046324c62c8bbd229232325fed33324d6008c5fe8bf928ea2f2a999d33324a2008c3fc8d6d199625dc1ba9824a6674ccc0118d31291751d46594d47876624642798d47057244dc97381df05122aca999c7f71ac241b478b514f98aa5a8463b45d594261fa43e4891907665e74bfd85d52c92257451b8a6901c2021c8a780ab03be08446c687c30bc212c425585369427284c211891907662dec89293cf07d244dc9088145266607aa9bdc7d30ff225cc41f896d12925c943538741297a2de65bc812894271fdc1d9937b1426426c64087fb12ee237ca48948b30d62b9c5dd8fbf06ea09045b694bd16cd52466598cb717a632f2a45c7fb12ee237ca48948b16220d84a3a837515b5522e3fd897711be5244a0e836128ea11441ba8763168950765c88f2b17d53cf61b0878921d1284e9bd87f7283a526c2258a1330d62b9c62a87ff0ec625dc59c88df2c9d284ea4d844b2ff624641d994970fd25924070808714d21fdc3e987fb12da25ac49a88c91216284c6b094a11966522c29b84d5195e2bbc0b38f3d22bd528674386a12196293cbc1906b0f12434a509c7d30ff625dc46f949b089624641d994970fd259245348a13090618741ba8b3f0ec62b5aa4dc7e90f9242f477f971d2f7a2092a45c3b312321f2425d84ad099a148c36586d32d321a8c14a8031023e466a509c9190f92137c74386a1047a5f842258a131dfd292e23b847514954dee1d9891908520fa4892802f005a006c35f84ed29160ecc892913712321f243f48e9b0dfa07ac3bc847726f5426e316909aa92f11dca38971ca9233c5c7c2926aa8d7620c6574a7f94fe14da538c42914e251aaa45d37f25ce0b6cb0b5489aea2) (ReplayFast.packedGroup 6 0x237c4b688bf18660e9c65b953122c20a540978e8123d101a603481f5017a05340b096430891058605e814d03ea01a422483ab18be31ec3fc896b121625cc49f896d126a2b9c5058a0f18d231b46378bbb2e4a1a9c1e2894f09ba0a8414c87510dda0b3444b882f0b9e05842fc444998be31a4637967518e50dc66038c6d2f562eea0facad521c225cc41f87f700d218f405e814d03ea0dc448385f083eb4c1405e40c7ab92290205ec7f7175a01a656a8069029a31ec3fc897711be25cc41f80bd15ce31bc0638b61048212241b58fb518e602849e08bbb0606306a063cc6f18f61fe44b9883f260a31cc05089b5177501a605e8c690fa2112456a87ff12ee237c4ba884112e620fc49f896d117e02f46398ae7180e283c8a2806903ea2d84637813904821d8c27080c701424f04bcb8305033e22a4766406995aa02f4603844918e6283c50587ff12ee237c3fb84370d5231b435d8bbb1f7e0dd4a5e80688d775cdc15b91cb0e721aec57193a506b30d6417046a98ffe25b44a497250d4e21ccbd58295097612f45dd444995aa02f43fb8437212a60440b687ff12ee237c5738a11180e2eecbd58c6d0e6248ac9a5836b091208f4120869f16c2503450640bd817a2c0c05e8ad521c225cc41f8449029a1aa41b84141a1c225b44a487d302810dc668b8d1301424f048e4837117b91aa69828449817a43844b68949117e30acac8940f052a2e0c22486dd1a21112614a87d30d4e21ccbd584bb097a2f7205ecad521c225cc41f8449029a02f498285f196122c3405093c123922b5c1b8c30306d6306a0d0c5c50f3d0506b9286a710e6263c01140bd95aa11240a685050be250cc0a090e112da1f4c05e8a731a520eccb9286a710e60a544b0804707ba0ebc1d6812f266502f63e9816721c225ac48585f70bf2160c4ba884112e624fc1658371017a2a0c69683a52e4a21cc14a804707ba04bc0d04141878643844b588c90fa61eac2e78e59028229cc694972517da21ca0a0c7d302ce43844b588c90f560fc42e685cf12ea21041b882c902822a0c69692092e4a00e46f7906c82830dc40a08d2c8be34c1422441418fa6059c870896b11921eac1f882c912e624fc270915f089a39642e685cf12ea21044b689492e4a21cc9788047034220cc434814088931fdc21b8ad521c225cc41f896d117e17c40fa81ed212a11241158fad02ce269c5868ae528ea56448b08b110086226c34886932126402407a813e845706149c397410456082a224c7f7086e425471394e5302256642248b11134e084a2f8cad521c225cc49f896d129222fc3e9850519821aa45848b0d15ca1aac165873f287e47241d3959122c253e437586e906f209d402185cf0be236c422794008d5343844b588c912da22fc3e98c0906e229cc3548c3086e3059c8708975108225cc41f893f0fa61aac16584e101424f0439f91c92fc61bac1bc806505922634182823f114a0dc40d1884b006e2202604c167186a34d41d3916125a202f4a808d430b92172c6048d2299831fdc21b90e112da22fc0b6844915ae2b94ac897ab052a1b745834ad598aa32bc5778ad50fee18f4483c1671792241a62bccb51972007c6504bc99f960614ba5975904563de476f81972039241e5e49759120d2b5662a8caf15aa053457787f7086e059c62b8fac95ab330456a9433196a32e44518cb299831fdc21b8c571f5a32bc0b38aee98af060c9c3973f024a110a60dc2b310052f2648381852e8208ac8024ae3ad6e425256ac16d260a1fdc21b8e2728461fdc21b8ad508922f2466097ab18352b565718af12f562b52224c1671f5a060c9c3973f024a48fc2244a1394261fe23a7c65918ad06860b38371034208fc122920e89c31aac3a784e10dd10b2e355875105954cce3fc8975108225ac485816706e217e40d08245093641b2989c4bb097926d69e089b523911aa64b688bf12d656443549160a5bb0cf41a190d92ead4a9e7778c32a50b07e47df523f8306061401580db063918a6314879aa41309043b183e7034547aea039450a32f1faca1b43e987660fa20f1c02503c53dfe2388f7ea00f1fac80349b18ce626c26f5c0271bd50936282824c91c7132447149958f762652876c5bb2e9107c633d81f0a1d30d6cc3d43f38fd60fca1ffc3ff273500260338008a1370464baa506d80c24e7a6d8c0671b6133963e48ce49fcf0ec4a89486f812e21ba487c7df121d2a6e48c8a9a9fc3036cb0143bf804e0efa267c09b099d3f3e3e995f49f0f0dacbfb4deb803237aa79ec3472b893be610d92a690b33be442c4ef3a32e34da646c1092de13116b2c96f290cf59644334aa1acb22a8200fc7db003d2efe3ff8a1392da252449a86a728aa26fea04898f89760a5425e4687991a5eac5df42cf852a1a1c167954b06011aa602188c9074e3964a4044bd931e311496943c5897a1aa436542cf83da08f4108820b00924f1476085911f5907d60a687f7086e05547798f6d23d654e43ff896d129224d44b587f7086e05547b686df28d250249788295137e43b450982cf03f207f40fa90091e3e0f147f049bf8fee10dc0aa8f6d16a207e40fe81f520123c7c4df8fe09de705343fb8bad886e1a124dfd5c9078b3c241148a40859f0f140218ad317062d844df81330fa20b3a5a6c7e919e92b866018c11175a2b847958b4c9a8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c0b985db10661fec4bb88df0c3a20d42db92bd108609449828d311f0a34b2421c0690fa61fec4bb88df12da22fc1288d31185e50ec0cc9160906b09445f0483384a23fc22edc06902e61f4c3fb8c931ac228d48cb8cbd0ff625b44b588bf1292439c41a88331832176cac848358fa61fec4b590e712da252445f83ab10670eccb1c85f1829a32d20b9d61102e5150630e85411e823c5a0b9c17300d220d45778ae50fa61fec4b590e712da22fc30e87f7027a458414a89c5098251a43e386dd214a401ca72868689831f4c3fd896d117e458409e804312d623241d38e5912921a9c97893b5053617c44b081350cb2127c4198011120a239c30f84c0906b05cc03488350497188c12587d30ff625dc46f861d10862d444fb8241200e50ec61c48438c46092c3e987fb12d623244b688bf0c3a0e9c8b9940f031e271496890071721092e3e98c2b04962e0a41ac7d318322dbc125c3a7049505ceb0881728d0f2c449888b0c8c37246480345f180861fec4b689490d4e4bc49da829b12c2044c24f925f274d13463fd896d129217c20b9d4c102e61f4c3fd896d1292134461785f18d4e4ed44c790f889a31f4c3fd897711be25b445f8eee82e701a418f87d30fee324c6b08a33145e28d40b69197197232f43fd874112e658bc2e990eb107e05ca17cd125217a0a54b9342cf9f7e07e48b042b78fd23c8a150c6ef0c350a66227888684d35ffc57741f583be09a474240bd9dfa4082034c0bd00d231c20f2c36b1f6901a615087c7017a07d40348e6d0e6e175c49692c90a9607943f786b529ea1f0c15e8a5883cb02f40f28299056d0a8605e81e5053207d4150814d056f0adc3ff8973107e31bc5dd80a118e50ade05e8c5485431ffc4b6897711be2b8463681371775079603481f505320a8439893390b76502c26898651f6a419c26491f3073e165401880e103ca154a150d305017a0dc414cd61129821fdc21b806903ea02f43ff896d126a22fc4a482a105320adc3f78c6d1cda2b9c39d8c5b2592408c96b853f278a4ba47ce83030c5a0cf41a0838300923a9cb3742b78ffe25b405e894903ea01a46378e6d0f9e4b2429f943f18224f845b4429982da0a62150c295056e50245b28c0d2c162ba20fac0bd00d20a840a682f903ea0b3c15d85f107db453c63942cf817a07d416742f9a60a0a8698b82a0859f008c63642a1817a0dc40fad4c1017a2efc6364173aba21e2a05ec0690fa60a843fc896d117e02f441a81f505f20b3c619814d0ea21f4c3fc897711be25cc41f817315b62ffc5d38f2b166105ce5968ba302e635f217cd61103ea0a843e987f912da22fc61982cfa3d245820fac835054202f43e987f912d6439c03482f903ea053416782bb10850b3e3e987f912d6439c4b9883f00462fe46b483ed10fe5aaa0fac2f9106a0a8405e87d30ff225dc46f896b21ce25b445f80690fee10dc6198be52b2634ac167868703e90b3e84a862d059d0be617c82b3029a01a441a82a1017a1f4c3fc896b21ce210e2f881f487db35a46b194ed1ad907d669d81f51a650be641a82a10fa61fe44bb88df12da22fc95340bda60a02f43e982a10ff225b445f8c3317ca564cb218d2a817b4c1405e415fa2a2054a05ec7f702be0adcb9b80bc82bf20d403483931be21cd43e982a10ff225ac464896d117e1fdc21b8c33074e56448b08295008602f44218299212a418418082f909e614bc29882c5211a420c849959907da0fc424d857701ee35b45648b31089a0a6c0af4835854232da3a8d12b2602163c78492208ddb540458646d9852a564460c42cfab22458414a812f059e1b6235dd1e125a11aa65f580a11a710a8698b82a08d0f4a8c89593010896163caa892208be34a8c89593010b1e4884a689124817b10dc1c98735274a02f2150c2a10f92053434386a921c225cc41f85f117c234a405092871a5917c603482a1029a1a1c35490e112ee237c4b9883f12da25243e9972500461aec98285f08d774a8c895844b0e7a120c24296fb06422cfc1208ad68be317c45e9947528391a1631686848d5332cc65a87c911464a1c65c4687ac220a82342d00701a64c02150c7d300d21fe44b6896b12ee22fc46488df05420eac3428c2f17c22c1c8b0812f28d21a1c69892d1031650ea343ca6d0fd644ac951867919ea09a45148d2c8d0b1f4c3fc896b119225b44a488bf126a178ca2a940909c22b940118b5104821d8caab868489c3564c1a743ab99662f1cac98c1885431f4c3fc897711be25b445f80690756138418f87d30ff225dc46f896b119225b44a488bf126a178ca2a940905420d3c5728b5104821d8ca1d868588964a8c61c434f808e4bc435387d3074e458414d94f91cb2127c0898835106622a448286450c0a4ba41a7830489c330bcac89161052a04bc740946887571f4c3fc896d129222fc49a8cb318322bbc35394552812503c25d8295097a2dba150c7d314250a661c98735265a0d0a05ec3930e6a4b72034c06918e24c5c05e41f5a9da34fa05ec0bd029a31ec03487f912da24d40fa8d2b161632dc68a8d3326de0a54011919b171604bca4a41f5ac2202f20b0c23d0b6e1a6a05ec06918e21fdc21b868500d230cc3e987f912da22fcac882950dba01a461980bd0d0e30cc3e983a70ff225b445f83c923d2008c69540bd80d231c403487ff12ee) (q (ReplayFast.packedGroup 6 0x56ac12c865d0cee0e1c3cd873d0ba632f2358c6310e89176e4f785818e6a026c04b942b067d0cae4b590e712e620fc3a096a502c34c3c3c5405da62e0584358806910d218743e987fb12ee237c4b590e700ba13844188b870b6e19642c0869880bb1f4c02e86a721f20a548cd87d302c24ed425d806900ba1ac4b0888690c3a1fec4b9883f0656176c421843f30de144c86d45dba8ce469c876432b8fa64ed425d86a70c3a1fec4b590e712da25242db91870bb60cac2289143259a47b2195c7d3276a12ec3fd897711be25cc41f896d129222b45f5832b1a8522065c696ad1721176e2db97890d32469c0dc86730bb615aa418c4e10c3a1f4c698883108a24d7c696487f8d4e219e2fd90f88d6301a435886d900b91ac60b0805d10fe220403488670fa61fec4b9883f17c234b435880a1169a34a2433c7d310cd2206982805c90ff0174439c9df00d11ac63588d2c90d30174b62806890cf17ecb9241f5951a07d401848439a2e187c674474584c2519a3a1ccf51761017698b805c85332ec480a90da82831f4c3fd896b11920e9c72c897711be25cc41f896d115a4cf47df96ab06ea436c07a87450e860a6486f405d82c201a40a0805d0fa61fec30e897711be25ac8738c2b0c3e308c4218b510cb216dc6168867186a5ab461c86730d31219e30e95ab0e6633cc3398c38908730ac30f978b1845017630e818909821384bc587d30ff625b445f9161025e04f414a897711be25ac8738b870b6e20c469688430cb207e439d8d1d2fc24a2c2258867011202cc266805c906316dc53693310e6633ccc3c823d04d634c454995d489c34b1c671414182c201a40a0834f185e1f4c3fd897711be25ac873896d10e612ec27087d30ff625cc41f8b51186a1964a3a8c2d187219cc4188bb1014233d43f48c3090631cec40789790f5e5a72270c9490fa616ec399976319e614fc302873d0f360dac8f8823d16a230e432c95d918590d3e0c4834f0fa61fec4b688bf22c225dc46f84e1106234b4421cb87250a2f82418c7d30ff625dc46f896b21ce16ec3998cf328162e1c69886591cc616063398d1c89c31f4c0c4834f0ff625b445f916109c234b4a3a8b871a6219640fc8d1d28f626549dd844b088234a418192ee89c31cec3e987fb12ee237c4b590e7281616ec67983ed1a610d3e3e987fb12da22fc8b0813d008625ac46483a71cb22524353887325e21384b75829b29f204d432c81f9069e1734a3d8831089a229447d83052df61604974414190860504617484380d21f4c0b087fb12da22fcbc5818903da13841d3897711be210c21f8eef0fa61fec4b588c91cb225dc46f8973107e29ac6888be11a5a05a47df96ab21b6127407a8745110d210e03487d302c21fec0c481ed09c209844bb88df12d6439c2dd873319e656c439985bb281634c4aec867f0cfa203c25a8e550f5e02acbcc8ac089c31f4cb928873008e1fec4b6894925e21a9c4b588c9117e0e9c8b0829b29f2396427085cd0b9e4982419d85316b105a6227816907dd12f64a484bc856f39543cd4161856e058403486d9885247ea343c0c501a20e8a0b0c161056e01a43e987fb12da22fc26586870e6e1b64a7a46878fa61fec4b9893f18ae32ba2f8c4752c45058615b816100d24d3ca058731099261948338fb50b2a39542a982590cea56c215bccb3056e05843e9868710661f4c35390f919722f1cc3a873f0be120ce3fd896d12921a9c8c345358a0614d22a0c54119711a1eb0882b68bb744c429a45419ce232f21f6c9b11cc50ade3e987fb12da32cc1f681730bb632bc60c892f0fa64ed43fd896d126a502402384bb12924bc4353896b119225cc41f893f074e0a6c2a094f91cb20f1472981130b9620c447d86291972315c9bd883b056e32f2321c67328b918a639d83932ec616ec31441738fa605cc3fd45db8a0a1f4c3fd896d07da30642a0c7d3276a1fec4b689352812011c4a492f10d4e25ac46483a7053639644b08caf0226173489f43eda9fe30621d5c0cd24b5092e0178393056a1cd485a4161a62e01a40b0824b07564abc659892f00450eae13086392305092e034978b125e1f4c0b092af0ff205ce4b688bf075505863e9812f029641f460c406982e631c40b98b0b049601a431281730c3a32dc6738a7d232e34fc22895030cba0584bf0424b80d2188c68a8173849605cc573424b82e601a430e87f70c4a092cc358c5518be284473690070cde175c63b95a707da31ba125c0690c4a05cc3fb8c5530d6317c1258a11232e31dc1f6953918dd0fb68f2896b21ce25b44a4874d2b165424875853f0c864b24abb424b82e61fdc034986b1422465c63b91e512d6439c4b68949126a1f3430e8c6d0d4e4ed4a04829504964c4c1f685c10d3219740a6950918dd092e8f2896d126a31b4a0482950f9a4ed425d86a7129212f41b8417380d218743e9824b02e6176c3fd896b21ce3aac7a08b110d0e3e6c8a1417384961f4c034861d0bb61fec4b590e70a8205cc4d390072c861a1a0b9c17304960944583454180d2150498b8ff08a8305cc128424b82e601a430e88330bb6150412587d30ff625dc46f896b21ce186c4218451228650ec9af865d048256ac5c64843a60a20d6a0e8d428a831f4c3fd897711be188c5c18241287619642a04833a62e05cc034862510660944671483380d2) (ReplayFast.packedGroup 6 0x1eec2164665913e2dec211804d0cca17a44169701225e0bf41da97c5029a34f2416c4230bd209b40e6942907122254944891907a6484489b8a9b14d220b4b7040539fbe34f2026c04d0fee014c85288fd8c7a108c84a4881894e251a434c02d0036054a029c0530ac31094892842505e250a2029c425009a014c1eb92ab076a053418082fd07120b82158c7c912320ecc74d4053857609b415982ab0572013421294290bd2014c0e6913507a6051443482b127fa158434f97831d6121a621287f70bd207340a29429071222540a687c911fa10fc23287f50ef60ffc4f3880f0aae220482a850b10d123f621285e9221a119c3bd88fd197e3ac247ed26f0ad62a5c2a280e091f70ec430d48e79f5e1dec86943ffa5724484bfa42b1959e12a415884d2839b0f641ff81cc91ab00dc01a8ee68cdb3a8c33648a385fe5f1424948819db23aa43858ee290ff4304a4c487385ca58a2434d0c721721c2c82d4867a1263b0428a90828c53421c3148fd71d7520ee7608fbd212520c63a0873f1aa1201e9c193992b410136026941e8eab5cfcbb888268bf717ec83f466d99fa342a026c04d0cda19942f484252852112c1b58d191a8a1d043eb89588ea73ebc3a2c77b212d1ac6c1f8b8e8cdb3504332c4252852108431d880705e24cea314d4c50a0e3ad230dc3d707b2015c88545fb9d7a142c84445b580b23bb401681528a833a7468344d18fc610ac40241798fe618c40bc8f9c8983348c32c8b8c893b57943fd4449a7021a6a21cd5ab0b765d8cc3c91b487db16dcad58733133d0f6e355874d2a12179c37443c588722d421b8d84716dd0d3e49a894928aa5aec302432b8f9a1d04c3a41618b7612d4ad5405d8e6a01720a0c15b185101761c982dd266e0d0a008c01100ba31c2034c74102c258fa008d31700ba31b4034805d00220504318861b065631dc73692c90a7e47944b689492b160534637432b91aa09420a0c05d18da1a9c034805d0022050462a832b1902219a195c6a71cda2654b08832b069e072430e81bd1b360f6a1a7c67327ae56ac1a7432b8ce601bcaec95b10c3a16743ff8973177620fcb48414180ba31b40a0801180220174636401180d201740088631065639b4c09892d200e0dc439d8c77105631ca195c63104c24fbc12884d10f9a31da008c05d00220dc217cd1a7016e16f4350401180ba0be402e87fb276a25b44b984bb1292004439d8c770c5239c4639401180d201741958e6d00221cec9da84bb2b7a0fb433993d7069f1a642db844880231fec4b6894925e225cc41f88bf126a1a9c87c93b5008e12ec31f863918be0f145058c0716c20a6c09a8629002231cc22488fd10761cf43a0864318ed0cae26882f98fa231a2167c3671049050603481410d4e266487c4299852a4d120a0c14d18f5017698b814100ba0b3c14c80690fa61fec4bb88df12da22b45f293051a760dd4214848308960be2167c14100ba30cc69597ab17c90a6602e8cb6828321cc02e8141196e2e2c61983a70fa645cc39d87d30ff625dc46f865903f23484a1d97e11a7e112c40786730f5e209a0b9c9950fd25fecb24868901c1050602e87d300d21fec4b688bf255e04bc0a58fea80bb01a402e8173093a13041958141031218c436c87d30ff625dc46f896b21ce25b445f82992d5a19b44408beb059e30e214cc5e3171a2a148038540828301a4195933f00ba01a4318826127de07b4260849d02e6062441887d30ff625ac8738973107e0d3cb56829902822faa1a7c7d30ff625dc46f896b1192439c5418c3517ce350c69183a7027a0d84aa691430e9a4ddc332913906e65372195c05d00d218c40b9849d098216d41a787d30ff625ac8738973107e0cacb56866d029a1aa2195c7d30ff625b449a832b1a590d3e3e987fb12d6439c2fd96ad0c6219b4440834f187119b63f5900719ea27622fdcd2d0bb730d4bd58be68b6b01a4b628069031205cc24e84c103da09445f08c2f028234b22a0c7d30ff625dc46f896b1192439c4b688bf1506350c61a845106c247b4aa692d10eaa04d43a9866c8983530403489df0b6a1cec02e849d0fa605cc3fd89730bc601a40c486310bb615041a78c2f186a39c461c434f8fa61fec4bb88df12da22fc0c49161069e07e4260943b1a61176e39d880f2f8e401a2dac05d093a05cc03488d50fa61fec4bb88df12da22fc77784d112d6439c62489fd2d5a18c48038c4a893b590c24e43418136025c1a045418fa61fec4bb88df12d62324873896d117e270c5a88b9122c211441b091ed2a9a571c968449d80ba01a424e86b10e6621a224ec06900ba1ac4399863127a253942ed94670b76604cad587b52e720e4c2da826b0f3644549ad81e303d505ce24e80690db205ca24eccb30fa601a443f8172865717eca04417380ba01a43a28541065605cc31884cb0bc628d4803849c86571d1402e80690c6209849f787d306561fea24ec7d30ff625ac8738973107e2dbc5198a2f197232f465087412d4a4d7c24e93bf0f16116422b865901ee5c7a2a0d4c10a810cae65c832b1979150602e874500d218c439d87d30ff625cc65993b5097656f480385411965226e35389bf276920c62eb8a5e8e8b1d14399805d00d220c4434c63128ce16ecc0995ab04d6268c25a483180ba1ac40344745a69e017439980690b0218c4a3385bb0bb6))) (q (ReplayFast.packedGroup 6 0x4d840e9899689a3317457a8bcf131e330a0e9c31907be074a18cc08507be283c2688919076644949e7938b26c24d8cb9597411a960c64008937f01960b6c224870109da429431e860d00463a0c592444981be3e7cad6431987be283c268808507664d8c9e78d4b12324e2c4f5831914265d0431e8b0f1d0610248e384488633021448c938b132e44941d9808526c624649c593cf09a2283c1ef89eb1426429418c4a13898a1cb42a6982c86331dbcba0863d063224ec3068a12863318f42208319088608040ee876f0d1e29a434d4a1388961cf456191811d062c42507c0850f9224641d99125279e4e2c15c81470ee117a601484f70bd127ae0f085dd0aa2195a4eac0df2ac1074e253840903a5220635286e926d61b3236cc6d92a4254922fdcd291a6212e63a38d2c894f032c0668782876f1afc25c424386ba0e8a0e9c9eb0f0648cc3be41878fb2205cc1a8984810b0f7c3e485fb137e24641d989df07d200b45078085094e12c4982921b00224dfc06580db016e268c2b592c90ca216dc34881d31f52134484a805313aa425a042ca0f123217ec1f4802d07660f7c9828a13142e268c0c385dd0ca219c41db808501c2074c4cb82430f7f16dc4404243a212090a36ccd4329d634fa121c3df0022449414a86d912320fa41d987c90f7e1fd41218faf095a431c8698509216d1efe16d870083a744547658440810b021413581d2876f283c48c85fb07d20f7c01683b3142e268c2ee8651279e1b644ef89bf0f9218e4348921b26fe032c05b856b0f7e0edc16d870105b60d74a8c4a1787be17ec4ef87c901b6486c9bf4a138c624b244d194712a21283e48c85fb07d200b44ef83b3137e0f7c483854b26fe036c4d143b78c6218ec3fa424384860eda505c3751d2927f665d89f788a231d24eacd410e8235124dfc2b927bd0d66180835905f917ee1ef85fb076644949e7889f26c20ae40a98a53137e44dc22194712b0a3aac1d99361279e08b48c285b713aa1a6c297842c93df2ccc594977f164927562db872d0ae117ee2fd840901920f7c03f89bf87664f3c30cca5326b517ee1d993cf224a0ae49b087c902a6047489b935507660f7c9e79125057217ec0a9811d26b64d8406d84d1137d17ee1d993cf113e449415c82bb26c224641ef87c913aa054c4348eed023a44dc9ad844301ba51c4116869b0c323a0c27d9355214a17ec48249d587664f3c89282b905564d8448c83df0f92054c31e811d226e4d6c28c935501b626fe4d8877c8487090c6558c6508a2343230cc7c92e52444430c824f1e1e4ada4dad3850d3d26c606d80c90745268e0f5935a913f4f1492684429103131429943df87be4f6402644639ae61d046b544238d8622021efc423279e227c1558423112a013448c89a3264246f4002838905e20f7c23183e29347227c15989a2934f16dc2b549a38b462dea47dc0e1141213c429d48f18c0a57dc38648a392561e72440c54d252d186e39f93bc8bd3376455987ef0a32521454a44e98f1a34b21efc1dd07bd118e27484c51e5d10b6760900903223eb21efc4631dfd015e64b87fa809b015c0268423112a1024a14863104da0bc4175838909460f7c1eb8e8b12325ca4ad7867b11e11026306808b00960f7a1e9c507216d0ede21f8d0919fe34348e08cf880af015c21193210f92203c2078057084646f4990835b009a40a444a80e10cee29a48c943b5910207320eccdd31f41015e02b971100ae01343f98423076207641da840928521f2416e8fe70b4645d21dad42911f5076602680570fe607642478a1683b3015c211804d03b218c4a6b41d98fe60ec4b80861b05c6102202bc89f0566227c211804d123210b4a14849904b6268c02b83d90f821eec1db83b503b2108c0268a5b09ee228a02bc42d1232227c02b84232852126412d89a3009a0aac6ec88a30fde0f4a216c42d08464f3a216c919113e17a424782ab085a01322f4c0570bd2054c08e8efe87a707643e4830100ae0f4c15584610de60bfa4d1c1a72c3a05fa440c88109a526663248ed8931b60840cb81911e7124b643f928c923b263473c482da256163c98045198d7a1182289c7ef0d7a182438144619e1e1dc4018442d8b4611842318a69085907360e685190a2e144c76e45199da21464858442d933219bc34f4427a4722fa20a5c56926a6279a026c14b08460134216882c809b108c0a5804d094646f4178891d0c79052e4d38427279e269cb9789a7298601344d384272aea0f4c8de97210296081474c440f8476103a0a5c04d260a268c4d3814b084e55d48de8c9d2e424c841ad82952052099c106823314d21a7c3c2948d285a4e1441d892d0a823b0a4d3c9a3009a052c31e49a3a8be01320e6d0b32196145476f414b84be052c0e6499f9d1a39e24ccc3b329b64dc4b70498f82ce3baa4c6cfc90a2a3f024bcd4f108be24bea128402925b2bf457d8af928722c022a1c5750a8519b688f856a8a8319b42a04907813a153453844a989a612a42b64905887e2bfa47ed0a52129227e2119124809b168c0264665a5621c82212c9b72159013602684250cca2754211912907bd1996212804d08463d82212c2b3084a2dea2b0c6f927311096ba6804c839b10940e68494809b0134332856127c623f4211882d900a1eec44a860d07ad15862b08664885b109488488050382) (q (ReplayFast.packedGroup 6 0x2fa45878241039d10260088cba87bb197439e8f48863309045d241f583ea0acc03589190766466c1da8319079f001405a84c530fd0c66042842903ea0acc8cd83b312320f7c2d1842b00d60c6463e830b079e1c0417680110b6e14dc02c8c270d610f3eae093b326b6294c04180590a6d0ed636093f4863307d4159919b010a10a43e4831905d21bec379922f00a23eaa18cc085085201ac27881f50566466c1d9891906320ed4295852305f60cccc3f43b580d613c4042842903ea0acc48c83b323360c6418583cf0106021c851815301c20ed40f143cf87be0214215842900d6168c0fa82b30766466c48c831900220bec78c833328e21ac4c3f84cd30d255b218cc44726d2294c78c83dc83eb02140fa83cf05ca0f542d1806b085210ac1ef8919226e4f1420484490e0213b452d939303be0c62204d2f317f90f7604182fa83eb0f7c042842b0b460efc035840903ea187401143bf8022118c4828d6f17f632446b98ccf294a55320fac3df0766466c6a583dd010a07d404383bf0e0211249d9982b0d350efe48c919b1b1a0ecc27684f12146001434d9471077d07d61ef83b32336352c0a38919029e4ebc17d85d903ea26c429d869b2c7a13c4347440987be168c1d983dd010a10a48cd806b2fe6536c529808305f659340fa844087bb0b6c1448bfc87a3186c75543b5a8e2475434d4391a29635020fac93b257d01ae042842908560f7c03585a300221dec7d783b303ea466c7be829505e60acc89b840907223b8a0fac3df00d6021421585a3076607d40088faf0ef607b421483d5029e352c44f9037203e3f4c2c88ee300920bd40458f2920de24ec4c08e3283eb0214215806b08520f7c2d180110ef63ebc1d981f51dc6012417a82f305da3ca4837919b206e411c44f804b04ea5e347e9808b2b1224ec71941f587be01ac042842b0b460ecc21480110bfe3ebc3bd87c903ea42dc2da919b1efa0a54159913708120e469e2818d1fa507d60088faf0ef6145c28585150f7e431c8678fa929724ada0e6cec52132145484f406b810a10a4215806b05e60bb40e681f5233601240258ed501160314ae18d8d0e02516c430856a83eb01240fa821107ba501412a82651f06617a0fac7c922520f4476a85130d410736042806b05e6466c1ef8085085201ac02583d10116032430c406bac2201ac23085a303e901ae23083df039a0044042842908561f240a7814707a20f540358deb1dda17a431e886109ea09444a38cf8839b0214214842b08c21f240a7814707a20f540358deb1dda17a431e84ab10c20f7c48b8997076a1bc44cf406b839a0acc8cd846107be02140e683910022053c1e882b3085210ac3e4891900d636349fa8c670c7a33ac496913125a5073623084af039a07d6a0283df0022021421584290f920ecc8cd82ab057244dc0fa81df0ee2429428c41cd88c20f7c257808508560f440e684f58b3a02141ef842b09e9176608592bf2c360e8a0e6c0111a9617640e6869b1a1232ac6868c6517b21974b7c44f5802213d44fe8d448bb3004430e8519804634ba257c0850856245c28c80850856118448b84290f920f4430485d90c7a263449684b1095e263a2ecc3d107aa1af41ef87c90fde1f0c2ec89a305ae505c00249a385f65c54a394609810a0f4421589170d7a10a43e48608922f10fc6754905999e32442288d728feb3c6417d45ff920a34245bf8cab1a1a31946828741233d155e775818d122d0e461d989190d7a0acc4c992f906260e449b48f8289eb2fa46a096e71975118637a8085085210ac1ef87c912320ecc2ab919b05560acc15c82e50fea168c89b846110c216b495992e688c34f146758b0f08c218f4852898d125a399427a95c92529118623085ff1ba91fd6042842b0dea155c8cd82b305ca0ae415583b3123210a467587c9076a18f42898461226e37549e285ffa7261ac22abc3b307be021421584290dea1f242ff87f521e633ac43485b5131a5fcca6d811d101e155c96489a301b608ccaf947f5810a10ac21486f519d621a42da85ff131a0ecc3e487f4931b18f4936892c8feb1af43f787f48bff021421483b32fe616d443483d507be10ac37a8ceb0f9207344f386090c7a13e42ff95870d7a0bec0e6863d0766269c2218441023a2634b2649a7839a279c301893b06b611f411983a327ce21bc2b546f587be168c00845198d7a0214214842b0f9224641d9919b0c120aac15c82e50a32144c496858b223e5fd437a86f6933f0becb8a8700931f1bbc37b4609839a279c304863c8a27144c31e498d8e7649bc2b880b30061118e2318d6e91cf2cbc47393eb1649168640786910b411fd63fa87c291cf2cbc599874116691fd62eb86b08f7f0044473461b931a267c734460db0f209c435044eba8920e8a216ca890ad90fb689e8efa863300443584085a60a02120e9d40b07d9021604287c9063224641d99125279e4e2c9b081d3101610b43fa947d095a13ac89b8205134d13ae04289192716284c0e9442d810a074c48c938b09d618b43df440993de2bb459a845115e9074e18c83b3224a0aac9e7808526c6227c1ef8d4b05764d843e481d3002244dc9bf980303ba032c06f8409085a4fcc280868f13a218343bd8b1515f22c745908b23164e2c7c30d90c48c1b1dec2fd8ec2885b10b458741d38766021448c938b26c6) (ReplayFast.packedGroup 6 0x2840a28a1b2e860ae4208916d12321cb406c83e9120e1b0c14040d982a6294c090932b0d610286ba182b90822286c1d987ed08e658542578123080d02163e492870142021498b806b07661f242d1840907b2053c1f940a180d602143f5931707661f240e782b313be1cec8cd80a101b221a40af86c72ad2175c62c40a1a71e0c4c05041cf80d602143f583b312321f241ef842907d20f644f196c728fe4b540e743df810a01ac3e4921b07be1d42042c7c921e6021498b81450b46118e1288d2e810b1f2487985a300d60ecc48c808508520fa41ec802f01aa19cc681408580d60f7c0a285a3076624642ef889f10d25fcc231808529b63d0433981e914a618f452d805900a216dc2b595d90a7e151c11e95c904e2041c3bf831d105213442258d37090a23644a48d3d287e35022efc14500d64f3c21286b123360ae415589190826177c339931c87e71fac4168685260248840ad927b07e644a44f342b78e661d7494891ad056d17660a286b08b6b4afc414453da6ba14f22a8d6470efd0316062808a8a7720ec0ad453389ba2202291c9190bbd146631c8f46898b16544114463afe60352170cee51e763b9a167c2e12f8a0b3a209d19b2726296a204d2a30cf220b4a68869e880b08b441341458f9205141ef8a1b00da004215dc0311bb2046c30a4145828a0aecba1814505760f7c7dd801087af39447a743bf895a3c921d8c7f105ba500a17cc6a32629093e29c892d02b505169828144846f24bc22141d18ebe1c820c0c4091e59053601885511c9105160a286f507620efc3e481810fe20b740a686bd244e074458b8cf683a3053416e87f10f921af491383b1080a112cae582370c3a104c4e997b51232449452d81d12eb64ae44de88430e0e1f3439e876f1f06576c80797eb12a506060a2861d0dea0ec41df83df0f920604231877b05f213143f98919224a4f3c89b954922ea093c15c815f03ba44d423784ad28fe4ae41eb8eb125311316bd7851885f306040a2861d0dea0ec41df87c9213a104c48c9125279e0fa415580d50bbe0be43f992b92f250be60c086f507620efc89282ab082642749e780d51232177c14a83e908c6051430e854b05f219442708fdf137a210c32e976f28110be617c85b7098a470c299446383021bd41df976487af28242994181828a1bd41d883bf07be1f2448c9125279e0a5415582b903020f5c231851911461b0c9c594fd0e2e203a28cc7f71e2e3fc46b097232296282c779446387ae1f241df86f50762051448c9125279e0aac15c8181052a118c48c89eb2715118e3fb886914a62164811844b1e2e3fc48a591c11de50f5e3e483bf0dea0ec40a28919224a4f3c15582b9030242741f486c30e5a241c140c997301e129c2c78f8083031fb423996152066485408e8281188a4ae430e82e710fe14e40ad41458dea0ec41df8145213a0f5c23187f105ba572c2028237030224642ea44638dea0ec41df814507ae0aac14a9861029e051c84e83df0f9224648e885230a76008c28c8973107e118c696453b89c61e7443d87f912da25cc41f853b1a5a32cc5f090fd132d14ee49a86d30976153439685690a6b16b4c0745238fda5d94b0a847313c6490228cd16b22f2359a0a2c3df0a32051437a83b1077e44949e78fe70556048408e844329b6112c995837108921304c2087cd2d0914661df86f5028a60bcb0a81e91fcd144ebf1917f1fc913b635286ea828b1bd41d883bf0f92104c48c9125279e0fa41558145095e13b43f8957b05ba48740a68dd525723a7c001844b0e0e1cf48c0984089db0f7c1df86f508264f3c0a284af224a0aac14a891907d20ec43e484ed29fa035418186c30f3a21ec3fc896d115a0dc422490d7098113d62cd980e89db1bd420983bf224a0f7c9e78145095e0a540bc87c910f61fe44b6893509da34b49b78d3489db21ec3fc8973107e13b4231c463196513b63fc896d126a4dbcb92921b1a6512be892891907621f246e744638bf65aac5f044618e8e5aaa22cc631200d115e3c5859d069d112659f865917bd10263de957c879f14d42b443bf88221bd21d7c6c30fd21db495c86fc8633207c0f080030f850b2e17297b2854b064c24242918aaa4d5a0fad7791cd1073e050829101ab536c04296e08143111c9b496e080d74c14035408581b60c749b4406ba62e07d41ef85a3002202142158faf085202841df830300d635ec6bb8d6f19b6326c6c087d5259d01ae1ef8085085610a403581f50b4602841df8303063e00447d785050786073c6bf8d7915a235cc5668cdd193e1aacb7d955b0fba252c4a48931119a24dc4aa936f05961ba437597e30f1a011c24d857704ea0de4152888f11d24fa447b80d5075e05a20e7c3df010a10ac214806b03ea168c05083bf061e0c0c159919b063e0ecc48c80111f5e073c2048449079e27dc3ea93eb11ce0c647d84449992a35d43ec92ce881335ac6b28c910d565ab48c88128877f0acc1d983df17fa0e0c40141cf802233646698ccf18ba28fc52181cf1306261c49a8949107e4dbcb3397e31d4a1e320e7d639273a54a44a4845908ae2554bf196f70f1902860088faf077e02845998cdb19363604bd8824104a22ea2050c3bf00223ebc0508b35180233740e7824104a22eaa050c0111f5e102400882511a6e11245d28b6b16925ab489d80a08893)))) (q (q (ReplayFast.packedGroup 6 0x422c14a83f3056207e4a1d8bc687e70c4c4c98cef0846025c0598a59154227541f942b1af561f4c3fd897711be25ac46490e705622cea17cc7d30ff625dc46f896b21ce1a0c34d8c51140a308417c8bb50822311a17cc7fb12e620fc4b689350e5a5aac26890db0e7a153c2ce944305f215a234dc7d30ff625dc46f896b21ce1cb434d831318320d84228836b24ea5e944c9469b8fa61fec4bb88df12d6439c34d86591832450c1b0954d0cba0dd439e8f4917651a6e60f91432a9a197439e8f4910651a0e5a78b5b16b20d84aa694ed06ea1cf45ab949d166d17661458011180e5eac2ec8683178628b42088c8a8d070a2c60397ab0bb21a0c00891e512da25dc45f88df17761a6c9a281f9052a3d14244469b87920f341d28685852a1782341c011176e281c208874e8bb30a2cbd5801116ba2ce45b689bb062647949a2842312ee0a5446f868485632d2c4dc8b4729da1762052c28b00220ac43418313014a4a4c23b84750a920ada342ccef0bc202cc52c43ddaa9a0f748a1468385160044158831329ca41243da8bfc8d030c4c5fe4619a8161a0a2d1c31b15410e5e3e687d3072e3052268d7ab188d0ac614582b100210e163ae88ce85170014145846502ca59641c284d105171a042d1828b18ee0e9cb74861917d513460b284d10d030a2c3408c38870b4f0cb228fe10cfe19f41c2468182ca0f1230cd2893096422a304d17702b5168e34086090b4631c43e9861920f9168e39d9417101e1ed43d885a28d071cec2a7921b0f661ec43288657288608d43b0875f235a4c92340c28b0d022fac0b284488d035eac304c28b1866505c61c921b0f5e1ed4396846522665edcb249645104a08d48eb871d14d209bc05085691176125a1f6d2fd07890e5ebd58bc2856318142a790aa85170014145860923ca25cc39d8e71056225b41cb8c73117e30d4a07928916190ac6145860923ca25cc39d8e7112da22fc1cb928905610e5e39d83970b760fb2145c005051630cc30491e512da22fc63891610c334a248f44609800a11fc30486810d0647944b6893528121a9c4b9883f129218645f346838d020a2c5f24681851618248f2896d126a581c61986a728120cac61a46198e822de4b5e4609800a1ccc2dd86090e7a56d2304c5bb0e660a2c8f2896d117e174c1a7865d186656c4bd5826d1a8d10462a797d10d5a1ef420845a386264bd4c39938d07c50a2e396828b101e1ec487a86090b460e3c73683c5265e04f2158cb5916d21bb48b0428b85620a2c35e85a30e5a203c3d986050c13510c98f873d15010a2e2d1872d1022203c3d8828b0c0b13441e242b18e5a502c2dd95b50e7a0ac47cc85d28563096c15845ff805a07aa2fac3b90bc117a68ce87ed01aa208c10e867d217507ce3f681f288c71fb48ce875d2522118a2f0d2f522de264a231c47908c6208a2efcc192f562f1a2ecc13d074e48ec968836108a2450c89c8749044a2fccbf045d58e523f122d4c2dd2ed916263529608855709b421780890c720aaa291c76d22551346bd58448895f0e6c1c4925901c1121e9358ff12f56410a235cc2f22c231b2125c027049511a635e97c088c71cd4493442b89163972214c06321350a1e0028286884b03d48fa44138fda3f8a208c6d1081317d42d4440783da4f521f9c0fd10dd0e161c280e0814b0c4c052905087db162439e966287d3239430243df8e5e0c4c97c93691f0619921ecd7ab18710efe1b48496876f279c0e58ca4876b18c4aca43af87723d5a16ac2d530090c6612f8498846f0ee422f9379051208da118c2312dbd0c5623487ed1cdd0b2e18193c0857330ac26e8c2285671a0cb4642b184de1d7a155c3ed0d390a86340928e852708d4070428b8a9e510cc0784a70b1e6172140d1611cd9073e5b38ce882e72bac676415f844a21d20a9c6ef029f279c29b815a828f5bf41454145a5465344b1041238d7a272206ac7750ee60382042c46b2c4501ae33995d903921a62002c145010a24641d9800508221fc416e95cb22da5d0c08d82ab057217549d88ce5213a06b429188090d61001603596d700d603541d98919010a1f240918bbd028e17640a782b3076a00148cd414f8f9202141d9806b01aa048c5de8919028e1764bce814f233636340028293062a19e4bfd8486829f24649c583b3010a296c165966a828f01ac06a81231d9e01ac06a81230f920ecc2eb8085278a1fa489586790541035604287e9076624643e4842913be0fa4b6189bf279e00bc35f83af05620352091c08500d61fa41d989190f92048c0a98d8d029e5e740a3976b06323a6c23a82ab076a25720a3c7c9010a01ac3f483b3024624640a98d8d0f86051c1df85e128fa4b4c3e483b3010a1fa4a3e802f2f3a2464b2483af29b60814534856a82a701ac0918153010a1fa4bf988690766246415f867322925924a4b958502e628240188a5b010e576402c810713e5054e1d981232fe602143e4806b0fd221a488987c30d7a584406a4123810a01ac3f483b312321f249e7919b084a0aac15982cb05ca44dc09185d903be296c58992b928fa0eda091d19b05720aac48c808505621afc209412183820c02042c085024210ac7f74121810a10aca46806a81b3134cade40a194d215b2042d305010a481c50d81450f92028490d84628143021420880d9014205143a940d9810a) (q (ReplayFast.packedGroup 6 0x117c20b92ed062a176438b4315882e4c8416e83150c3a1c5c43d87f912e620fc3a8836b073a3db437686fb0f191d4620b84928e2f105c99094c32f9e3db2363c6c729861c5a3a7c02b002e0b0a38bc41711f91c1e7b38f630a0e3d9237dc6ed30961d1c5c4434d80ca0d3237bc7d12ad515462cb869e869b09ec1a68f8a85c31544ad041ef85c22ae428381ef1fb207bc77a8f3e8deb0514a6f46f3a706140c27f84b10ca11bbe2818fa90d6615a2363d4c30c791b0e395880e8a271fe44b9883f0a2519ee8d6856c8ce31ad426495b88bb746b4ba445918e6a098405a85bb029212a4876454d8e521d7c3cb43bbaa565f4ca9642b582b632b20e8cee71ca20c9c7ac40af87720e4c39a91bb25ea4c9c18980a908e2074436181df09c60ad40578cee846f58343f9823685530eec1544533853e14ca276c59d0a7e48f2266c94109d904862dd86c90242094225fd78b0d61121e5ed829f185111a61dc83112c9248c222bd11f1cfa15ba188c3b908e64bd2125c24b00610aa6154831087db0b74ae543978b8e1ccc05584b4866f1f3466242d587720b5218bd51f18650a463ca856c850b1ed4879428381661334c3f40d98e82115a014c01500520362139d57d0ce203820a1c261246d02c605885bb0fee1b04008829101621b0400880a50d920486c1182611ea2502c396880f0d5a05241f687b50f6212bc05594710ebd02c605280b1016a048436080110d92050c13985b7087e18943634273a82e0014a6f895f0a92051412a8468828b02d49ba86830419050e3608011014a02c405a85da8163050c0028121028a16dc0908005028602c40a2d2392f5622ca058c0a50a9a099412a86c10022505c0a1800502421b2424380b10d7a3e0cb4a40b18d8200443648121090e18740529417232e1cb40588a130d321b2409084870cf619dc3608011282e0e5c052414382421b2437785b7087e16f40528261000a187436080110e5a1c240f6814902860edc16182830aaa156413986c5050a13ac19b82f3125a447c9a98145062e2ff219bd05321063c7c83084bf066d050e05286c102421b2437785b7087e050c008872d03da098430f880f00f6381c6f98dcb037e06ac2c88d9e82871b040a180108ddf0294130854da28204862a68121000a1b043fb86ef086e389487946ef814a048405a86c10022176e0c486c68a9b029409080b5000a1b0400894170a9a176ca748cee8bb702d418f872d03da062436886ef101e36ac7278d908a9b095434b895f0a9211a651b8f19061a50f21f6c72d0ada15c44ed82108523001414843b785860a0c92e439794b20fb40ef935a82431b04002801102421fdc148c43702871cb409fce27101d048e396856d0e3e4a5c0558eca824304843608011000a04fc2ed87ff12e620fc2ce878b0e7a1af437b85590e5a4a0436080a504c200440a48211028612ba090c121135e0292090c6c1014a004409f86f3000a176c3ff8973107e1af41308631024216742d685bd0f161cf437b93a30ab21cb4a82820d02460774b7641218de604fc31886c100221cb4364843f076e029413081490d820014364801105220e5c35e872d250212ec26993cb132e153414a856d0156197c7c181dd25ee048410542918e5a4a04130985108d21ab42a6831b029200c209fc005027e4d1c3fc896d186a04dc5f3413f8d921bcc21f80a504c21b04008872d03da1ffc4b68973126a20fc37a9095203a26bc2ce85ad1e421e2c079873d132e13f409f84bb052104fe49690b303663b5425f8fcb027e3de237ac6c10d921bcc21f87ff12e620fc05280110e5a18c437a859d1f521e2c39e899704c2052440784d31c4e38e471881cb0a16367a37ac0a50d82004437986c9087e098437a43b78ad2447c1db46f58c621a7c90d93831c4e072c26146f3af1602921f6c4e3095e49941f644f589ea1c7a378c54d00611bbe0e081c726e91b1e18f91bb19de0bbc17886c68da307247d346c79d820a8478f46c1800a1172356c1df0286082a34dc72d0a92163c2b444c59c9a1312341c11d29c5176624390948b47389c87943d987b22faa257c99727460c6c018414982925c5a22ec0a508ba1764052825124361ebc341867d0cfe12bc2d14683a052464ca3685ad156d1176052845d0c0b02d439d8267251253a4a66445d8c0a0294341861d0d365eac5f3845d17d51a6e30e8c3508ba30e2341c0a50046029490d87b50d061ffc4b681370d5a197434d844b2a062faa356d029232651b42d683e32642477422181dd08551a0e0528c150ff225cc41f86830cba1a6c225950318711a6e90d82670d36597c703469ba4364c848ee82f51b3e099c6f9842f03da1a6c8ac98010b2316446ed469ba4361a4471f4683814a1cb48a3860504ce464ca36859d0b5a30d4500878b06d61cf48ee93a30e3e39cc2ac820c8c0b029413395b10b761ccc814839d2b6a477451180ab0f0917661c785a384ce579a18cc42f06310fb62d18a8c85f30f04b6940a5800a0292145c38502b502961458011014a0be41f6813d052a134497e860487db0a2c05283ed00211346396831319de02cc0568423012e29645509369149603542a4872285f30294736828b05634bf400840a5814a0a2c00885d905f25eac158813d052a0fcc5f542b18516004405285d905f21f4c14587fb2f5625dc46f8011027a) (ReplayFast.packedGroup 6 0x501c06a80110ca2409495193870a7e1cf4002869901c6056c00f9077039210da00fcd3718e2326c63f801f13f223c2071c6730d32209c3dc81652e9e08a431c81e104e1002606592a30ce6209c3dc974f270e20a43288ef70a06495c002931704860594071826b04ca042408080fb086e14ec28287191dce3d9c7ad8f5d1cbe3cc47b58f65011e15e41a282250be60022065c2430ce608b413980cb019a038c13582650212040407d958502fe0ac497e82e08563162415f87b92e9e10f48958673057e1ee432885031cea059400284370c7e0ac44a097cf011e3d9c7ad8f5d1e623dac7b28f6f0af60d1411283e484e708b498b8165280e19cc1398ac306d239dc40e85950b321a6483482710a3201ac0e3853a84e708b423a827284870594a038673020e090c2c0822d148e0d6c2d78273857e1ee413945af8ce6165487a86508b03041c339882710521ee41ae86510b2a1602121c2430b69031e10180c68b134bf43bf4581a80e19cc7538ac32bd90f061e08bc08a9715e41a480f710dd151e09e8ae4888f1d1c2c496a90f150fd63ad8808867304fc360430f87ea060a125c87b1712137458141e989ba0f5a0f3d4150dad06b606e80c901b608bc753884481fb03f417d414d849605340f44181835a3f6a0a6c7330a9e060483191df0e4605340f387610ebe46b436741e983d21ccc125830f067242aa187c1e1061d0f063ca8c9086731ccc12593fd0672193c187c80f0f6a111a125c24b0a9e1ccc187864f101e1f2419c430f8e66092c2a3809b21f619d472a8fb485230c74b2692a884971ccc40787330f662954328824b0ada16bc2df88ed1d961e62125c7b30ca2295412585af0b7e23b476593cc84971ecc8d981e90e66484cc2e41e98e6607a412593a12c8658442c0839305220d0c19e80ad06163b2c8d6879a8523092c399880f2c8658442c093a103d20a4418583350cf50a461c987b50b021ccc19f8441015a288c8ed424b83d21ccc32785470496203c3da839328e2110c2238a4d015a16fc187424b83d2152c2a3864f013a1ccc015801707822164a388447149a0e1c18580ad0686176cb2191b12bf107a6a1789532b0a50bc32887b30bba07a4059824a83d34e84399856d052207a48d6430f8e660cfc1a19749061e2b3a4a9c411000a0ce21ddc7410e760eea4a3c22708b52506be7930c8e5f3dd49cc8f7c8b7b04e4603420580921e5a0a8c13f186504762de917a822f1d0408b405180a204741028150869f16ec1a7449d8d6a1b54971948e85871f3c24e86ea802b009c04d8015013a0b0c3978724926300bc00d82c2925f03bc9c48039234924b62289632924f4f14bb896cf0ca5246651b89178ce60afc1b48826804b00940158ea085a3032c1ae82d083b719240ed4907812a15d488141b9809606e4002815080ef00ec03b41a98b3603820abc11b009606a40ab41c1838258c2482c3a725d645820bac1750ad5240619382a091ff001418a818491fb00140aa4157800a055a473c061043615e4805884b240521b66e5880e87771a9c05a886d0b3a0eea472c7dd08a21d1cb1948e3882e389a45dd30b0279228e0028c2e913f0dd4a85488189924764471487f8fc61fbc31e487b95ee2ddc09c8c2290eb2934765987c90e30624150486fae3223fa0f4c30b067d05360f4814c8d871f1c3614869882e4d9a41dc45f082e4bb23f9c7d70e82587a38cd46901625f3a2fdd2811f05155e0028c3287af0f840b381890a0a0f5c3a886b309fe3ea4016818312390f5e0c48fc71e165d2cbac901b1eea065c76b425fa77218dca6485b70a79077e3e7934d2b3507462ab80bb83a20f5a006c42f04be20ec434842f094610bc41d9321071200341ce842f04be1c6405d93ff05e21fccaf482eb10de077c47181c1042206d4b28843d0bf6203c71c8dcb1c76376c7038e171c3a391c25086e5021e010c05f45fb901a159c4e885fb07a7431c1e990ce83bf10bc0ef886f84be128c0e0820a907702ec006842f0712097c38c883a801b097c2178389001a1c66990823b0e32287a05dd3ff10dd003600680ba90d34c843c2c8710f0902ee217908d0b2e4c8411d93ff1575003643480bb085e0e6c25088751d820bac178902d2076003484b487584be240451180970f0921be12f842f0b2e2aec11d849490d31fcc217908e8177097c217818903da11fc434807d109a223405d825f085e4022434c0ed01e2400a3f9c42f013a164c55d823b2641117664d845d191d1c6604c80d3146104fe1dc845f12ca001420b813f264216e418a87f32592406209fd3790e32105c09f4013821e004a419c16722be455c466865d11b64242416c241215d16ae09b85aa903f568c1d748098d7a589488f95269007179c2f98fca8f7f5fec8ce8edb01c1031600a80c485831fec8f287cf1a010abe16082af00611e761a395168f2f0844106811d2ebd1a0636080108b673ae475f86491cf515362d9854c8c0b295c30244238e6e531a20ac7c708221adcc31831327b6108c5508a5906d24c9c9b4868121c610523cac29f0f2913b63c584ed0e191e560028c128ee751843474551afea40fc2a84771a70614047d492348ea70904c1347518a0213fc06695708e2f2c0459584dd16351b1e9c19399104517662c78782862b0c5490586c6862b105c4bc8417062a05541338ff4862b))) (q (ReplayFast.packedGroup 6 0x1fdc0e982850012014c8528f170b6e47948ac89731ac220fc0348ff12c865304a9c914b2e461b64b55406983a6014c142800900d23c5c8f2896d129224d43e6889b04a101a69288053850a00240e987f700d2014c69f85b727b25c2c008865d1f12540a034c1d3050a002413080692f1226f2034c61d03a60a14004826128ce0e643e887fb12d6439c4b9883f127e187c034836d19d234d49ec953900220fa469643999a2a346c68b91e512e625ac41f90e700d10a16142861d0fee0e647f891d321490e661cc931709c10e66bc581d2850b074c3fb8681050a014c928909d18665eac5f2873b016a16dc25a970a850b1a9c0e9861d050a0e6405a8161079e1f443fd93b521f225b425d829509790f3e68d83bb1a2d0e661e7800507310f3e142868103a6187431187d10ff64ed44b6896b097624d48738439079e1464bd5909d185a30e43f98c34879f2fac5f387f317bd0a1636481d3000a0a141cc86230fa2187c3fd815b12da16dc49a81430a3249aa1cccc2b2f562f72142c6810fda467400281d30c3a43cc14284bb276a1f44615807b11390a16142873b30b64b4cade811d0a8a3a1c43a853a83a7074c1e78ec70c461f4430f8eab13560e649da84bb26910f3e0e98ec703a6188c30f89ab21e2132c7554399873234820e9c7f703a6014c0e983cf0d4e13b48f292d912da25cc41f814d10860364195873b241913b600489bc879f074c00489bd09c2590c42187410c3a47942e989730cba20fcaa141d38ab61f44004861d03a63c5c5488d3f27b2004465e87fb12da25cc49a883f0b1234c49da940909760a5420480091a7e1a9c4a485b709da1cccad590ed1f6a61e4b3b83cf070e46e2276cd3f1a861b6427686a88b132524b21983d2a72350c29f943f1a71074e2ad85890b42141430e85a90b5e29ac533824f03a634b22d7c5052c8654e469a8a6f14e6093a2d4c74d0d561f448f285d312e6179caf045a18a0a34ac53b8a7b2c8654e469d826b1a6516262ad8505014a0fa453b8a7b24a21624699826b029a34ea2c4c0a50b024d142ab4581852a10221f4d1e512d6439c4b9883f127e25b44a489350fa2141431f861d276a50241b6804703a616043a083e88b030a548a584091a69156e28280090c3a346c68a855b03a6345a2adca6114ba093a2a5d50d0ad9101633f84052c3114f654980e1104a0d6c3cd453b94961102063c0c704063c2228cd409000a0a7c57244df8a7a1a6221bc005086d131e121939c898b267456b44ab80123aaa252ca3915ad128e3a084512d5a0e9c3ec8983131622fc4a4896111be458438684a5022612140fc9260849f47943a096bd12e643ac2e98349107e093c3c5449d82ce3cda0e8c75b03a111a63e99692818f08a40634025802e009212fd7ad04bd03ae07593ac886712ac2694427aa7219c211bc13f046d102620e85a885ab1b1416a43e5827e5832187c14d08110496092830e80ef145c03b43db8ede48021d5c18917910db63ea83da829714140a54369a98232a21a2c505084d05a63ef8168860f021c1d541618e66058217bc13f1e010b8631b9106857f10cc31d84a28563274498b8ce284e700e41b6879c84d747944b9883f0e8e43aca9d94fb0a9658aa127c0f70af221ba121c6a50e8e260c4c28987126a24dc41f94d51e2a141c3c541fb8fc211a20dcc7dd0e8e06e20e8c7e328361ca4abc41bd8fc61cac183849c83731144808419ba91a1d120bfd0d703365aaa0b2c76d02b31fa47fd4153898e5112071d637092e08bc3bb406f80de0a7c1ba832f01c607f41e640e3917e23640fd8fbe80df0a7c45788b122a6237494283cc80d73ddc28a8f72803f535449a89551266439c3a3939d1d5e54a4a76970f0f19002600481650ce6056400f95810021007e0bf801f000a002432187790ce65c74bfd940700d65d3c1198a692bb2403cbe78165003e501c00486430ce65c74bfd87792e9e08cc53495d9201e03840808651132a038c00289ff086e4c5c6e1855b02a501ae03585d702fe038c00f80050012190c3bc86732e3a4f5cbfd94070d12038453495d9201e290408097cf0c7a3dac72f8f670a0a2354bf6406b803e0014339816500d6560421b406b8012190c3bc940700de01aa0bfc0e300121fa4a0397fb1232527a071c00501c60554071801f00124f5cb43916523d5038e00493d7037a038a037c68914d1007ead2800927ae19cc32181590c7618dca0397fb0ef21a24070806f02fe1fa448c971d1cee29040808995107a1f14bfa801f0e4e0014b4c958521e6220418e815b13ce4f240dc8f0715ad06e60e8946303e905fe00480e38c861de4344940714d25762037c10702165762004d2fd0012576403786732b6216b407187b90f5e1682071c9170efe0afa06acd9f019738e42858e308013501c339800901960994100974f0caa1ee448b84c51231032e00480050ce65e1c0dc868901aa1ee4328974f0196055434c8ef103762a7423a88290b02409476482f68197002400280ca81ab002400284df019706f40aa401f8ce6501c769863b11f900264ff814d262e0594a0386730196495c413882925461ee439e86512e9e14fc9c3822900120354812801f01c616740088d3720ee00446388c9b276e54b2071c5550d2e495c9518503000a10dc0e2824e803f19cc92b81651052209c3dc974f0452) (q (ReplayFast.packedGroup 6 0x87418180530e7a1ffc4b6894902da355cb7d8d5a810b0214a608d27082a021404880e70996056c68e8299000a10043c38165024e473c8cb81f7002210dc713806c83ef1fb423983112b020ebc10e867d05b105960528283233a5854ac0844518b6475a093c7fb12e620fc9fd814310361674500878b06d61cf4c0d8011061a493a073c4652cb2266c25986c101c7530487840919a4e105469240859a4e02140489317082a2fdc66483751556132c6ac829f01c632241d395932c0a605c46188bf0896113c2268d371162251441f88d9065e3efc07396cd0e7a1db43c78d5d0d4e241c38640e388e608745fb873d0b550246693808509962f7cbd580e302ca1cf40938091198d049e36e81510fda0ee423992152c261f1c38d83630f864bcc09384ce82cb0594239821c82cb5eac008870902a2331c64180570fa60dd4bd58aa5027a437c84587fb277e280414b8355089e04bc4b689770af622b446f8fbf047a03d443188a906124c0c04f81f704222e5a0a8d6810021038e651837502b6024439e80e30ff6437c225821d002233d4395950481c71f4c3e78c612c6a33c2048c37508024efa042cd27099610546708d2701223494232965913361b7414a82ad057a597cac1826708720c0c361831d027a021407193c11909038e6438aa9133502466938d1d02a21b0464483a717ee0a7c55695932976230c69b89450fd205946ae84651ea65914b2588250b3608d439e842b2df6038c1818090899700146164415af2a40ac0ad436987260da21fec6012d9d0c8e1918325064e386a191cdf7064637e21eacf0d1f0e0c948134339956e49da16fc49724a50aceb698154852306dc293860b052200b41fe87c50c790a4e88c83d524c50a46293860b2c4d04969298124841b06dc9e241eb8f56478a0b5d4b7086d05662c68292815b4adc0829570812700148e79006812307ac00b8438803f015c00f408f8b8e1cd4056854a811b159c10686830421015e265805712da02343fd87cf14e60244bda84cb00ae25b40b5408d80ae25b4265808d012213b43618a1c811b1f4c3fd4057800a023c04980910996015c188816a80af023414a808f0122015c23f84d107e502360ac8291011e22fc048805708fe132c0468415014a15120acc2910122023c45f864702b10a460478093117e0244265831123ca1fec86e8a0282b3132c0588544812b1cb42a4869b0e3d024e0478093298229aa049c08f12ee237c2ad84cb0532024426580570bea02c2047c095115a015c047809313ae4c0cb218a82812b22b4047809314d6275c826855a812302442658a7b25e2252c4b791e502b22a3a048ca7b0122132c04a894b12de05ae8f28a8e812b0244265805708fe004404a8a7302d614ec42f983b157905ae541964314d5025604a8093052102460b587c7012229cc0ac896d129222b42658057011e024c15993032782278440742b3ac8602540498ac705231aac389416b812229cc0ac896d1292132c02b847f002202540498aaf0d5611cc8be8714812305644b684cb00ae11fc0088091155e11cc0b540918996015c23f80110522521c265805708fe00441dc93910b92247c048809505661974326864b02d62a9a159c4cb00ae11fcabf80108523132c02b847f08e600420b5c94910be1cf4b66415989961ffc029861d011a401a0a8c7ed082e3a5a02bc4cb02a21fec26587cf14e61f343e887d30f46015c5198091012a024c0ac8a19142a28ac9e384650cba3fdc325873d0eda2484510415989961f3c5398e371465015e265815100ae566c5394057899628cc0ac86c102a2023402b82b30bae1fbc0b58a870d6a0af426482de82d7132c8f28abc80af132c51981590d82015c0a8816b1532439437b89ad055610fa0b5c15902a2132c3e38009101e320439580530ff105660a88a3309961fec3e78e3714e5015e02b91171465015e51981590e6202540478093298246ac99c805705223c442ac905c80af05442658a33073a17540b5805682b3132c51986c102a228743e987fb09950546519896d1292054498b833902b1151650e959113f50ce62658a6b222e1b020acc4cb156a0ce492341519466054426586c114d6530426586c112da252404a80930a8a1c44b33885f14e61cf42c48159157916264a480932cce29cc39b9539009a563c45f88ad0b4216244e645a1811e024c19645458a8a29ea2c4d5911395151626586c10e5a56cc5354151899625b44a48a330a8a4bc42c497ab000a05422c4ca3312da15144a492f11076132c19c89e48a8b25b498b8949027e2abc29d885f1ff22af229dc4cb012a024c96591e489db02c4265c4cb09da15144eb44ed951613b481789a489db156c29d8a8b0122023c0498241027213b4a9181ff110a454ca0785892b4a590c50e4589ab4a289229dc53b1385132e2658a328ab700144fa4545933a2a2a29dc53b151513b6047809309d914ee3e2902b13a229aa276d3032e8e3efa265ca8b099626744eb44cba6ca18dc02689f524ce1cb498b8a7b14d6023c0499034897b001460c44759b8e37043c48dcc879f055438c83ce888b11d41858439954217fc22243e9813a1bc21cdc39b2c6d094e1298496879f370c40741a9845e06a21cccf0b2ee21a72092d6cf024a1f0a1b6cae70b7a2d82142c0051855074e0028c3c80d3001461a40538c3a) (ReplayFast.packedGroup 6 0x249c7e5401f945e074465c8c551966001460c85e3074e1354c0b8399003e200c25d960f296907ce39e949d196d074651c964319662f1c0028c19053e07cc65d81d1196a569462a9593118624e49b741f3800a177c65941d1800a074465d96431966306451a8a39178e581c1098cbc83a307440028cb71832569462a83a72c8632ccb748a39178d05ae1f081f305c218dc0b541f395de32bc0028c19074e2f1c004946b04ba058445e959303d34c5c65941618fbe059c464890b22be5ac42fb40a78bc607a2050c68d19be5e7a001c7f100060b7440f400382c211bc23882dd2e361cb47c9854f061e505c2fd843d0142029c001416188e6112c0b08427004a25dc46f896d00a605340f98be517d652ac5f341f380a607ccb278231026e3062118ccd12956332a0f9cc3503a75eac696417385ba568ca1296de82c31fc409f94f108be4de4144823082a734843a08d22804b1ffc012812b00a65ed43fd80250f9e1f44689412b804a1fec3e891e503a61ffc8f280251e2e26f43fd87d10f9e35440958d4f0b024d12095c7ff23ca00944de87fb0f9e1f44a9c8d508127086415e4025825652b40128679233a05843ff861d0126610a095c1f3004b05fc3ff91e5004a52b40b9402589e604ac3ff861d23ca2a4419487c70e721ad4211802502a60aba194c16123ca32f4194812b0ff61e943d08d3130821cec05a95cf09761b2c49e88df118e001461c83c91dd24d12095c12b0ffe47940bf8beb295a05cca9c8d312f560c22194c7ff23ca05e49f681728613001461c42bd81ea121a156c8d3043904ae3ff861d02562764803412ba546112c3fd812b28ee05843ff861d200e4af478e8a3483e71fec3e787ff0c3a29d48034161882e1fec0b087cb07c9058694491e50ff61f3c6a487ff1a720584133886882c305cc9f68aeb30920212095c12b0ffe1fec3e787d123ca058402983b11aa10586095816102fe1ca43ff861d0d7a1d6c94085bb2b56519c1ed93cd2096293a0b0c7ff0c3a07cc2dd95ab30260584a3398790cee1d9c52041f3825605fe3fd87cf23ca34e2095c7ff0c3a04ac33c95aa825707cc029411f852a133c457812b023e0c0c196809f0fda1adc41c87c7057a05fc8ec8a650ed505fe3f6872b0f8e0ee4a3e84ad0add04ae14a84cf115e255c0bf872b107204ac1818329065a0dbc1bb809f055a167419b91d9061215b219bc13f052a133c4c291cd066e1fec4b688bf078e0f343d483a903fa00f41de42ad827e0af41568295099e255c3c5873d2c6a429c1f4809f099e255c8e683370ff625b445f83cd025e07f4268962b2aca2dd2268d56516e50ef609f91cd066e1fec4b9893f013e1cac1f0859d0f12028c42b885311320b343758ffd2c6a335451d93290872174a095c295099e22bc4ab817f027e20e41f096e524f21cf43c6836f06ee0c248ec91cd066e1fec4b688bf078e0f341d4812b065a07f401e80a310ae2264166905305ca40e2095c295099e22bc4ab817f24f25b9439e83090f1a0dbc09543098e5654f2095c13f10721c2414a84cf130a0f848ec91cd066e1fec4b68973117e24fc1e387a907520c2445288a7113223448c686eb02564ca44a385d28257109c66a411f852a133c4ab96e50e7a5aac93c87750fda165435b872b10721f1c15682bd027e1b5456783bd023e1f0c74d812b0aba0dc451b8208899f454c4b7944d078d128e61b85ab1975015e02b84a284d7015c135424f80ae093a259c057224d121e02b8886889f015c827444580ae3be221cc0572e3110ae02b91fc8853015cb8f442580ae109220ac05708510ed602b91a0875f015c907438780ae5bda1c2c0572b7d0da602b96a6869f015ca6e430b80ae169a182c05727d10b6602b91fe8583015c42d429980ae20ba14bc05710c9030e02b80c28517015c42e428380ae23da11ac057236d087602b8862834b015c4bd41a180ae4622057c05712e1017602b918a804702bc10e86c902b6008c1d8813f058225d44bb884111be017414f82a303420da45e841a18f0e06248b89239178a2cf409c82410ec60694244405d800a308a011c21d0312068411a86c902b6001461491e512da252461986a700ba461c4598022846b0684057821d03120a7c02e8bd0834302bc364815b000a0b044b68973127e08d467381a1015e0a6c14f89490d4e0a0c51c8bd485070f843a6978521d61c3c1a88e93112e46fc18242358d92056c160896d185230cc612874d0e660d3a0d0c6c902b628e424340af800a308c0c480052f5608d48f2896d03421c1443d8a49015e2f4211ac6c91f1d087610e8295000a08d41b48bd12f5626a211ac21d0312001443d82950d92056c00282c112da1c14611421d852a0ec40c486c902b606844b691e502e61ffa0d0c93516f9059633783b4824f51247d740e78fb614ca048d4530b76502c7da84051ca9021669380850122039c6af979519d1039e69380e72c860a2a073c7331a4e0214048964302b65e54556969b0b8247cc3588a371bae0e5cb0c8a0c8123348c04896430c1102460489643024e024497f8ce88123049c0ad80e71aae024405840e7870a039c0084127800a4c5c0ad8127070a0044239894d043a55fc3b48f7f1caa46c2093cc4317ea5eac6ab40e7ac260c2c4a683b908e61cd410e957f0ed251c41c381a0812311cc188961326fa))))) (q (q (q (ReplayFast.packedGroup 6 0x34bca498b0718da30bc68880091a3a172cbca815b0c420e9c0b088bd22c204bc46b816703a21d540478d2f0f8a43cc5f0800529265e540ad880f250e34b47df823d011a08441028565123902fe04795a51a5d023e05f80e3000a023c05f812302561fdc0f4806d02e61164095808f017e07a403694c10fee073c71384371c4e02c436884e11c7d073e0f4806d02561fdcbc58173886e389a071c173017e038c9be81f682e710742d14123a7f6473a05fc1cf02e64a8c225812303d2148c09581d1017e5a0c98487fb047a25b44b5823119ea588445f88c917762b5c8b0818b08d1073e0b992a30896048c071812b000a51dc61a80bf18e62a141d3919708b245cc0e78b0d25064c220b9c12303d21b0c09180e30256074400280bf02e61f441218be11c4234b2121c123016105ce5ee8c2b2f563442091c1d1011e0ee4b2484732c26209438d873d2c2a075cac0865d26fa00944b9883f12da247c8ce80e30012090c3c5859d04a62f7c991864b02e614fc0918f5484a7090c012812b03a233d400f42438486038c5f3931703a5090e01280e30256001461a823183a200143a1801e81c70744118945303d24a440714231a81611e48ce81d128a6023c53c80e108f2467400482b7072d023e0479643046108e6002821388920f14bd590f0811f0744109812b011e11cc412873d004a25cc41f8009003e08e432c8bdf2d56348a11ccb3f2d562e32118c00921e2023c109802512da0014004821d878a04dc2244213814a002498b90f081c71cb43ae85bb279a10141cf853c811f038c188808e83f72454014408f811e038c00481d126fa11cc1dc96151fc220940b98fd4811f502c071847903a2514c231919d0012023c07040e3814a002407141f38d324eac34f41e9825600420e8d3170f5e43cc3f087e903a234dc0048d250fda31d43f58d19000a30dc69786a51b6a22f4acf41d18fda04ac3d7921b0021051e0a382ce82d73c341ea8f031e2504ae98b816b04ce40a409580c901ba11b4129867f2c3226cc55b882925b61ebc90d412b82d6099c0e88465105219f409541d184ce07448148a69232619f4410839b01c105ae232965902d507461ae83be82d7266c00481518d8243c2006c00d063104ae72e8496825308b472b40e78fda11ec9168826817b39ac73088131ccd02d6aa691430b0e11441d388df118e0a3424184852b2244e4079821b069d007e002812b02523064095873b003e054465d802512e620fc4b681d101ce32d465c8a35016a4d1414a8c5b0f7e32f406c8371082232da05ac0b5097602f205ac12b016a007c0a88cbb004a25b449a86d328aa0a546778cb6817b074465c801f02a232ec0128973107e25b449a812b01ce32d4a6f80bd0b3a0a543c5940903e504ae00f95a5025632cc5e38cbb2f5612f2095c0e7196a007c51a87c70d6a109c1dc8c991d5a476454340e783a232e409580e719661cfc3618cb68257007c09595a5197504d607b8579043904ae09a8cbd003e0f840e88cb9145e04ac8758973089620fc1dc816b178e4bd422082cb196d05aea9d822729f658ac1a483770af20ab422d413582a232ec3e781511976039c65987c7026a1aac90d8cb682a3569400f4135800a30640738cb3003e0f840e88cb9145e28d401282c3277e25b44b982c5068e22fc49f883f0dd21e2c2ce8151178e09f4166889702d60a5414e83210dba4f046508cb7129e136465782990cf204d42f4869f04ca2dba0b5c01f004a25b445f800518321fb41e383a508e64df4912841282a3039c094d4c11965039e00f83e103a232e43528005183204a465d80252bbe5eac4b9883f01ce0b0c3c6878b01ee1e741a3912c81cf039c65e80051832074465c801f025232ecbd58bc70e7e0c4465b412981ce32f400f81290e7a11cc8ae412981ce32f40028c1903a21b7c00f81fb08e62f1c0949817026e0b143d284cc8253039c65e801f0fda495c00f841f28b2100c48682390c0e60c2073c01f03a232e40928cbb0fce039c8068ca0824b1d1c40886a507c204ac161953b29f6577c87589730f3a24fc41f88991e2a58ac2bb80f705b1039e0e88cb90e8e2044352801f145e001412184c7183254a411380e7197604ac16194fb2c0e25cc1a8883f070e58aa073c1d119721d1c1219529003e14140028c190dbe1084a2c862f195e1374a9f84470cc2039c25d859d19622f1ca6f86f302aa09a420f8f64803f315400f8cb5017e32ec3e28125196643cc5e3800528263062092c737017e499c65d40bf816207a200fc01f1976084c25e801f197622ec62a401f98aa02fc65987c5000a30641d3801f196e5ba48798bc6803f4ee46578c55205e2bbc0b387e3100a007c05f86bd024a5d9c0028c1919662f1c14f8f91126221ca05fc0bf2772054492540bf83a232e4b9b8bc718aa001460c83a70dbe007c65b816b197a1f643a093b9195e40bc577825d02ce08c440a8989130626143d385cd0b9e22fc4a488cd025256441f8829d017d08c60b58cbd277232bc51a865d0cc232c4ac2888082d75cdca4993b902d631520a8c1bd2859007e0a88cbb003e40343db861282a3054400fc01f1976084e0588cb2803f007cbd68cb4803f007cbca8cbc803f007c9dc8cae803f31540028c19074e074465c874719661a943ee85e3205e2bbc0b38637003e5c4c8d4946b0bca) (q (ReplayFast.packedGroup 6 0x3fcc25f409d8f6a26c495f809c81a300c421780d11576095c24a8467055503461c480dd141247ba02fc19105ea367a018c14100be1ec43d7811500621ed4068896515750346018825b01ca0744018805f0f621ebc6cf87031c4e385c6f9860b091603b46ed8f271c5100ce3e387c5101a1f241e7403180be1ec4018803307160e7c3b2814b01c2389cb9c9252806700cc02f86871362033c88280b30062389c3579252819f1ec43d78126816726c434387b10f5e042c5659249074500ce01887c502e6017c01980312f8e5ce41c18f190d1611f2019ce2700be1ec43d787b505d20bbca398703024213e478c979f25ea5702018c0d102fa037406d80cf07c2017c3d887b505ba0fb4b6f80e705ea291c11d82332e0e51cc34f87932e2a4ecc96282a9301a04b401880330166040c6ed8df301da06448c78de48207360c6c48d8712c63612068c05f0f621ebc08180d1024f037c168410380be1ec43d787b50f92040c08382dd2d2e09c48e780e1022b13e4381410380be0b7427781150d42040c34f41158f8e203401487b10f5e0e32081c05f05ba1ec43d786030e050396beb97e480bf017c07287c70f8a20343e48e27091612447148df3071e105c0ad82e905ea10bc1e08e171b3e2c3c1f381971bb621b408d93c5056502863e2877b1f5e391a04ec8ed0881017e08185e3101a389c0ad82e91c2e09d402f8189083a18c4b9c8e3f1cae01ec714886d02de06ac6ed405f9c4e0bd46cf82ef05d2040c07280a1013a1ec43e2880d0f662c3c0b9805f0c5a38fcbe49483033a44043fa8df31c8e049c882405f9c4e0bd4174815b01ca1f145878d9f004601cc0b983e10072385c2f187af0f6a203402f8e29081a3a4c0bd889710aa0454436807b032e38fc6f9860b0d2e130a08ac7c902aa5b440f680a31b65017e3e2817307c220343e483f91bb606340c8886d1be60554132805f03da04546f24103814202743e284592546465c8958e2702e60bd423d8acb02ed039605081f101ca023c3d8880d28921994081808f0f9234e4618960706262f8a081c0e50f8e34a2072c0e50f62023c05081f1101a51243328103011e486472387c709721f1c69841038f8e023c05080e50f9e1ec440681f106d61ebc3d984f5301e1c7c39e85990c2218743fc8973107e13a2072c7b1011e02840f8880d28921c242f187af0f66039472385d90f064dcc2cc85950ae6136c71c86111c76128408188f911d5040e71c8e3d25be49fc28284c31c62013c0da810281cb02840f8808f01ca25b40bf40e59c4e20343d8873d0e3e023ca24866504620ccc1988db301ca381a118c9351c4e20343d8873d0e3e08c46d9936f01cb00fc17a82e91b3e385c07283530dca09d471c93530a0a01e442388492346215416680a307c207b405242318f62203432f88e30d8107c6050808f01a71dec36c8e46813b1ec4406809b013a034406987251c3a38ec3bf8e470e1629f2050c0a103a30bd47134171997e1c7a050c0a102b7381c1778e2681430504050839d073e0e2c2f1880d0f921ecc14a82fd24a60f8470b8d9f02b638fc03d886d02aa473c0b894832fb905c671f8793191a391c6f9835301da0674956415b873a02840a0829505fa494c70b80651b3e0f840ad87931c8e0d4ca8b88990d221a5c7218df30b0e086c076823482b705c4316817681430e74050879320cd052e3d88f2d00220742050c15b01420e7c0f881d102e205dc31a814b2fb905de0bb802283e305c43d88011125607c43af41778986367c71e92550a2a38c20a5c1770f5e1ed43d994712831028604781d1073e59c40b8880d23e61ebc3d993970a7a4a94050863524aa052c01141d187261f1c3e287c91d1e27b4703415b82821ed4b4b414185d2389a090c80d06821a1a02bc0050629008e01192670046090c002823100ae056c0e88057180a048402b8c170d920504ae683750e762eba0adc72d1865015e0e8873b0d92056c02b8bdb02420ad401187c5049e33a403782b11701093e9ac802280af048402b824f0462314a127c12100ae1ccc674872d194e1d04353873b178a0e9c3ec9593118622f44a290e7124a1c34b5285c90c8a14fc32e86511945015e011805704874d6467440578e76090c4e7872d17ae1a9c3a0823117720e9c02b424380461f1414f806f113e08c41588b5e8463569401141f7853e167a0f4c16703d1015eb56845118f207a44c1898b05460a6c45f88df2636015a0f4d6ad12224b420e7c4511065048639d81cf0046013409097211865048609080232e12073c39b8ce32e42318c5eb941319f5074639b8ce2839f073c7e18ce8839f1e1c384802308625c24a2387e10a82066a090d4c3004700146118ceb004604846718f8f0d025eac0128973107e25b45e88ce70e76036451c8ce8824333ac011812119ce590c6748a45049d0486675808f19d9008e67586c3004610fc09f86c3004633ac090843e82c30124b18821082430ee4012897711be0014671801f18465eac9a2868517a1008e3618ce319d602c43618ceb02c2008c5e886191355008e67586c319c6008c57b859102410586012896d000a338c09b8c22824753b405a40e381d20c9c1bd40bf811e34bc0e880bf288e007a05fc08f1a5e4ee405f8c6d011e34bcbca815b29262c1c0028c2f1a22038c31081671ef62e1a071c005011e) (ReplayFast.packedGroup 6 0x17436f87c70f9238f471c95e3098601d42bb873d09765cd49708e0700725b54423884911d222442728e3b0aba016470e8f07125e4d441534075898614dc011405f8686381c2ae80392daa38ec914921680bb00a471140598e3a0a2201fc029064636a46d183211b4d00562db8015007e367c7038e3f00b2034201fcd9f004600fc00a802900ba0fdc17d97c5005e37ac95b80ca80bb01d402f8d9f0d2e00540148e231c0e37cc18095e31c8e01741a58587015e376a03ac03f1b3e1a5c30e801500520fdc2c780230052388c70382fb00ea032c2b180e7120236ca03ac6f9229a00bc27e405f8d22390a01fcd9f00be00fc03a801500520c0417d82dd0d2e00a47118e29007220346f982df043212040c481c301ca091a04ec7c50c7a1a4426d405f802a381a02ec7c5036e545201fc0151c0e367c02f8e39007201d402f803f1c7e141436f80290f621ebc0698e231c521c0caf180ef069201741b38079013a04244238e4311d239342728e3a81a7017c29c803e813b089c04e40b38376008201fc05f002a008c0598e3f0046005401480d11b1e364c6cb834900ce14246ca85550ac636646c1857d007e03a4193897d0432089c6c486951b39034601180290f8a203428b85111c5a387c2b183431b5e0c9c1508189068902ce6c58dff0a22380a02fcd9f1c7e16dc02cc58b101a008c37396ef00be178c02c80a180f621b203ac015005201d46cf8e231c0e38a472180ef069200e411385b70046028471f809d0dce43fc71c40a18b6e00a47118d9f002a381c1a4880d0d2e37cc05086ef26a6182c71d8ddb0afe02ba050cdf31b3e005470380391c720174050409d8a22160c1d7407780520bea03ac7c7101a07ec34a80291c46367c00a8e0701de38a403a8e31013a37cc0508077109e20dc05982fa80ef01e403b8505270a38fa059c0291c4638a424083490f6a22dc0718e1d1b660d7c07f81590885028610c80291c460d240778e39019601e41d7884f0b0a15f441b8e471c7622dc77b8e1c813b037c6ca80471b1501d687f80151c0e38a471c869500bb367c01c80291c460d246f9821900ba15f42aa8e3a80bb367c0148e2301de0ebc059842a802b00a43e387b10f5e1f1440687c91c4e01d402d805f0aaa0b94381809d1a6e51042c780a1002a0edc392980f063e0c3471c8e3b1b3e388c70b80670afa03bc1a380d1104e38a45138df30432120402e40d19c4e01d417287af0f62016c02f8703013a1f1469b94410f921f1c05080150aaa20341db87251b3e0cd46d980351c2e00a4711834701de38e471d857d24e239dc7218df304360ebca7780b38a22039a050c07500b6017c71382e50f8a1ebc3d88703013a34dca20858f0f6a1decb24877e813b389c03a82e50f5e1ec402d805f0e06155404780d30f62203429a40758b6e008c06a8e27004638c46cf86e71c7e0a543d887af101a0b9403a8e470dfe4d4c9c2871f10461b6203ace17007600a471187c50f920a446ed80750d2e37cc0c889510a8e2c3a03ac0291c46385c1a380ef00c220340c4841d2a3207242178e4b00ea21b46f98e29108e043c10b911510d60a0c721895b0afe178c88f8e3a80bf1f1c290886080630d1c16996d4805307446cf809d00be00c4406911f08ae509c2b480a10052162c78c87b506664da2050c09d00be00c4406911f08ae509c2b4926d013e1f1c3e4893101650276038809d00be008c01887c5019638e426185110ac638fc6d988710c79027602f802300621f1c3d887af0f920c7c04e893105e257e4171962909fe035204ec31f013a02840e88d9f0167017c01880d124da006c7d497750216008c06f80ed03121b9c71f86910d2e36cc7218df3016e16ec10d81ed2ef602ca076c05f00621f14852863d1c7d037e01d80391bf903460e8805f004636cc2b180d4814302746d9805f00460744261805f0062203488f94270ad1027604e831f0142027c02f8031101a115c71c40a180be008c26a80d100e2142c26180a11c6103460e88d9e819f008c3e3880d1c7a367c2838e311fda37ac027842c8143042c1ab802900be1ec43d787b5101a37ac2aa831d0e3e037c56587932e2a0f8c12d9471092a0ba419c409d9c0e0c9470e402980be1f1c406802880bf5f1c04e80a11c4e0bd40688031101a1f246f98d9f00be065c6ed886d284a033a068c2f50f9200c4406815b1be6367c06881ed02aa03960fc886c81a300e46f188ef1bb60854a128de4819f046c15940a19c4e041c04e87b10f6a1f1440682e9092210dc08180a1289217a406840a1813a0ba408187b10f5e095405080cf0e0613c451b40a1813a0ba43e28491086e00c43d78fe301ca0274174810304aa0bd4282815b1b3e028401c87871caa0e2c2e285731c7a03c495040e5813a0ba408182f50a0a00c40ad8d9f01da039434b86931c7a390c2bc968882071f142488437020e1ebc3da90c325761032076c7b1101a5124248808f020e1ed4068ca3701a20f7c1d140e7901a1f246cf8df31c7e065c0c8886d0302376a06fc0dd019a037c3d8880d159605c2068c0dd019a153204ec0310112034404e40e580a638fa068c0dd019a037c2d8863911f6137a04ec0d10f621ebc3da880d2e6618e454f809d01ca26c495f84eb2446489400840e59e320964bc4409d8c722a7cb9980d10f8a02741c18f1904b2))) (q (ReplayFast.packedGroup 6 0x1f24102984a80b3187c03d40219c4e001c4068059004206fc4364021800e20343e48205004221b202cce2700b2017e010805080b30164713800700be06cc0df929a80bf0054003880d007201760ab886c80b3005471380070f92072c02881552ebe046c01c4051901a21b201cce27000e00a43d787b50f0a5f9c16f4035837e3722018ce431c7e38e42f3807a8043001c3e481bf02a900560478e27000e00a440687c90d3e1a74082853103960704179804902c25da41a195b10ade486401f946310d9004e0448006801f001c3e397da800f001c2dd80070052135a003c013018e001c00781c9047a107403a8023002a1f1c0a186990cba008404780a51a623a446364021802a01d46cf80c7000e062400781c900520e5403e884d123618ac71f4013818e001c217801e801f005403a8023246e001e0038029002a367c1ca807500ba004c0078021006e01e442382fb00c21f1c3e287c9052a38f43c48df31c2e065c1a38b0f15ca111404785d3268a2c9a010c00f018e001c01480151b3e0e5403a805d00261f1c3e480590042371c0aa86f5052500863e3880d0f921e246f9886d1c2e391c0aa88b50526473ca74811b066a02a46ed8e1d210a06444738e291446390a007c0151c7a031c6cf80750046017400980290f621ebc40687c9001e1b7c37f870309e20bec70b802110da05548e7825504ca2b0c01a40218f8e1f143e4803700620f8421b82670e31003e02e80070f12031c01480151b3e0e54030807500261f1400780cb00f2211c42791a3106e008470c8e09068e09d413983e1086e5f1c23f848d01c638ac06984392ace11d47228ddd045e23fcc0085e300f63902010c029072a01e44248855108e21f43e480211bea00e40688dbd23ce07b40aa40399bea00a43e2880d2f9a00e40f691e71b4a03ec1018de102220144705833d125e0c843848be9011e1dea028c3631dee06a47088e150442076a01cc7c70f8a1f24a3497cf03be2e22010c029072a01e44278837108e01843e387c50f920d1c010803900a2368c6dd805f28d25f3caef8b8880bf03ec04b91a310fa07b41018ddf0222017c6fb83631dee06a47008e0504424f9202fc7c5231a087c1f08dfb091a10da028c34700520e543e2827307c210dc23f837b063e0c8413387c70f8a20343e487191dce36fc07d8ef7111100e61a38079109e20dc42488550f8a00e413980e307c211fc21b40399b7607f4075402180f2212442a884723461f240aa81ed01d61f240aa82070f8a368c13a827307c210dc24680d2801f20343e48e171c8e003c42394b300f236cc01b802110d9003e1a38061001e390c2bc843923320a0c7148de5044a38d46ed400f91c2468c1a387af101a08bc938859b1c5200d4436803700f2213c41b803907c246341668e1d001e0d8c99a8ef71eaa38ec3848542807308bc1a387c70f8a1f2421b871908fe098c1bd8ecb063e38743a7827b253a56246ed403580521f1c3d787b50f8a20343e48155116a0a4c10391cf02360cfc90a8363026210da003c02900260bfc05787c50f9230d401480151b3e0e5403a805d00261f1c01a8347007211fc20b842f092e0dfc22e844b11720e9c4258899258601e400380370076183c1e587dd117a23241f792051bce36e46f68155028a0a4a01cc05d002a004c03a8d9f015e00d401c92531c7a37cc00f87c9186a0f84139834700c21f1c21284810c4e023ca8193451ae100e603a80af2f12008a01ac029072a384c6f4805100be00ec01a80391c1e36940c4855d00fa38444288575253d017e03c884f10a220dc481896712d2383470a805f083a445490f8e1880bf494c1fc8dd103222c32028c47f085e00e403c884f10a220dc481805f06fd00e63e387c9006e00d401c8dbd1b4a37d40aa8051258a0a4a057c029002a367c1ca807500ba004c3e387c50f92031c057847f082e10bc246845d01aa0c7c06f8e0d06920dfc45c884b296601e401b80d081bf1f1c3e4834706fe22e44258899258652cc03c8007006e034c6dd8dc50e9e0f9c9218db681ab00a41ca880d070222e44258899296601e4003803701a221b4069c7c902aa069c1038da12b1236b2068c7c91b4a00846de40cb8f9200dc01a80391b7602cc6d140af8026385c0638029002a367c1ca807500ba0d1c065837d1172212c44c807d1e7a062405740cb8f8e1f2461a81d30c4d031e014801305fd02be1f0925280ef3b2c19e40759b3e005471e824d00b301dc009c0151c7a00a46cf80590f6a20343e480cb00ea02bc06090d907c2105c1fb841d07f6110c7118e071c52376c19382231b660144063886d0c36004a060c0291c46381c1908e1c815f01d406580291b3e016405790d907ee0fec0148015072a01847118e071c52376c01c834904460e147238ef702ee38ec2828575075d02be0658029002a367c1ca80591c46381c70e80af0a0a130c0bb93531c8e471471d40af8052032c6cf8e07002a0e549618847114200a47118e0704ee387203ac0cb00520c0202fc0c10b4901666cf8029002a016402e86df101a38f40578e470df238e426180751c4e0b9402f40af8f621ebc39e80af0df9016602e80151b3e016437c8e3d1c8e02be0578e0701970b9471340af8f120d2c05785050a2a38c4a1391af1b6502be01c96d510a2240c90f4059805200546cf839505ae) (q (ReplayFast.packedGroup 6 0x18940478d272c8245aca8e83a512da25cc4bb829511be012c09b801f17be09042f0873b29ca122469081532f75012e3128189170a001420384012a3a0a5468e9643150e1cdc36d8d211a46144c68f403fa77200fc0258b930c4200842828189009e1dc45cc84dd21120f5cc2a404f807e492a025c189000a05542658139007e008400f82412772343c3108f691e96107c785849d18d500fe01f804704822e12023c02106e100fe3178ec700420624002862f02aa132c018803f0c3a107c0238877033e059c7364047806222fc140403f8a0a3d0c7848697007e397c887939509ce1c1a01fc50500e24f4cb778e2e806b3ec4620403381e60682010c007007e005c01a802100661ac4012896b21ce25b44a4812b1a4e0ee49bc82f7250e4c5c18180472ec258e46aa404797ea581c6ab403f804204fc6904039800e43ca01ac83b004100cea618020806304e45c24021805200843584029800e49140528d1c80434d9431d800502aa18bc0108b8518d62c142038167086250847984021a6ca18bc7634017800a0f1200ac3e1014a32cc00a83e1014a023c698401587c2004405287d3002a00143fd896b12ee439c05a8b550cb20f7461f4015800a1144c1487d32a064c2432e823d2b620f840528b9f186a07e4845401387e60042007c0f304360682003c7b3101a1ebc00380150c3a003c01085290062003c0038021002614a4af18089002d008600a861d001e001c01480210f9202240aa880d007e1a82014c007001e022400980290f8a20343cd80150066178c1c88e471c461e2471e4033802a20340504021800e003c29280150c3a1ebc40687b3004200c62f1861700f60172010c007001e022400985252bc6005e00a87c51de651041768e26801f005430e8013000e1f1c3d787c50f66389c0078017009e14b426988610366265caf1861705da014ca208d36802f389c003800f1daa008c00a80130f621ebc4068e3110da142403d8e390bc600847d4400f9c4e004c00387b10f5e005c007802185da1bfa00bc023002a38e42868e3c802b004c014880d0f32005471f80071c4e0bcc003852b0a5e14140098e47000e38e47188e0705da0e8470b4015802a004c00380710f8a20343e48e3f036a012431e912b0c16578c7238e391c4e0bcc06791630d2e21b410886fa802b38fc00a80170d2200842828693002600a47238ddb1c4638f471c8df300c6085c1a5921f01ee15dc48182968043004c01480070046391c6ed8e231c7a38e41a5857b00c61e2407b85071c62443c6f982170615005e00a8007101a14ac82b97b90d2215a200ac013000e1ec43e280151c4e005c71f8531013a18f417694730159005e71380070396071434e4015802e1a6400980070f621ebc010801509b6003c27b86ff09f20204062869f05ba0b6c1768a370065003e007880d26a615a2010c0070a5638e200bce2709aa004caf184db000e0bb4a208d131bb617cc7214015800e1f1431e81c70d3d004e0038e2705e6005c003801300522034298879f0a5e14ac71380150f621ebc3e28a7f00422fa40608ef70ad1008600b8007002614c401087c51c4e072c29780150f92537cbe74013802e005400380290f8e1f1440687c9002614a47038c371a5e0a7c5f480870d3261e403b4013804238fc00b8015000e00a43e387c5101a1f240098b0f2f9e066461b8d2f010e381c0188df3053e095403b8be88043008471f8e27004200d400380170a6214bc40680510f92055c0aa8039007f081c2b8403980721a7a01ac007039600d2010c61d002e001c01487c5101a1f240098021068601440aa8797010e011cb918255007e2a8c7658698808f005c00387c9010e389c176975f023600ac0aa91cf2aa6012c014861d0f5e1ed415d8a23081a477492940218f8a00540098b0f000e389c40687c910da02cc0ab8df30326376a009c013002f0084713800700b22034014804706860cf407c81cb002e1ed434e94711d9501661798006808f00543e28be9002e001c7138021085e072c00a873d0f8e1f143e494671a5e128c6a04021802e005471380070f8a1f2410297cf00bd005e00a8e27000e00a43e2880d02020714179808b00920064027834317d200fc1b1831d0e3a15ba00ace27000e00a4406808f002a07141798017004201241a18db31c46381c1938bea8043001c7138015038a005c04182ed0042023c01487b10f5e203472180590f3e57ac71f80470a5638a438192650ef6443c04a4059811e001c3d787b3223614a471f86111e2d005e71380150e7a01641639181002e011e113800705e600a41768e3f1c46381c70b910f0a6214ac1a4806504ea38c471e8e39008e03dc2bc813509360a2c8ca82992ace545c0868ddb07c206ba00bc73d1c4e01648c0844b000e005417981c50202022c024801705da01840d780291b66388c7038e172fbe376a030c00700521ebc3da83e10816103202cc0211c4e001c00a81c50e7a203430e91e512e620fc34c80611daa008c02c886c80c3187400387af0f8a1ecc34c859d0b8214a4308878b0721008639e865d0ba600a44068e27000e00541798101045e3b2c19e80c1011e2faa00ac08f0e7a1f2400a865d004204bc2e980613096082c01c94250c0e178c03d8e3e80c3004c010802300b2005432e808f1c4e1cf400385d300c2072c71f4061800e) (ReplayFast.packedGroup 6 0x237c41a4003808a00140014045814a00944b69305029a087200ec6c9003a00140358003029a084a001c0a507721b2402280712f5630d41098125000630c2038c0a5008a0ee43648be7024a084c0018be280d7029436481790425007612880b1011e007413086ad00b2007c0f68189004a0ee484e897312ee20fc46f804500d62ec45f39345024a0a545f1814905aa0b743f894ad1baa1024038870280d71f34b038c3513e25aac7df968521b60d543a48092808b023c1ec4009a6ca008c1339029057e011499091bd081e0814004835b14d1017e13c83b4805f420483d86491fb9002634f862f0c761414003802f10ce279c00288012f7249cc2cb84b12aa601ac30d8ae52b4a01d4004984b06da017c0e68451086209a202fc23b087649a2017c50523f200b40404009876646ccaa9946f0415001e003802f00121f847f04007805e52dc03e8637000e1a4c011863b000a017c10289e70be24e1202fd4b7000e1a4c31d800500f100bea5b807d0c6e49bc00386930cfa19fc31d8009000a0384017805f00f30234933405f815615ac108811d2aa61cb488e402fa91a52dc31d8005010a01f431b926f000e19fc33e80e10d2618bc4ce80092b4a1c9c03f872d00be012417a82f3005e37ac18e8082805f523400287e100122674a5b863b0c6e18bc03e80070cfa1a4c04280912b4a1c9c937867f01c201fc396805f05da0bcc17a804902aa008c0ba911f0aa6557caa3802f22aa07bc381831d104201e478383d300f62d1439f8b4280ff1a4c02f804900fe12a42b84085a96e001c349807d0c6e18bc31d80090e6e5234ad28727010a01241798fbb09690216002805f82aa0f42003d3170fc20244a4695a52c8e56843f0882700fa52dc31b80230c5e18ec4ce8009000a02147cb926f0d3e1014874910f00be0b942b080071bd607d4bfd97a3289e0c74a318a411e0d017e82c82fb0866017a042d4b70c7656843f0882700fa18dc011862f000a022c34f8265239e0214a278049100e279a045d4b72b4201f431b80230c5e26743f08005011646e44f386c72c4e1be400d893101fa02da045d4b700fa18dc317866d291a1f84413807d029e475434f4085958659a42b5407d80fa52dc31d800502aa1a44b2387e1104e1a5c23b93f714d101f63f094b70d2201f4b2388270d2e021404b92e4810b0824a67809914d101f63f094b70d22209c34b862f0c7652344db80850c3601f4a5b4085a96e18ec3f08691104e56842c796470c6e0314082847701c1020e783844880b7016c7f6873b085901ae0358e68810349cc4f3407d8c7612aa03dcb9516d2029c5d0407986762b9403c80bb098901e6a34836d1712504ca314077af5a344a003c007028d01b6003806c80eb001c2a84071800e0ffa030c0071e1d017e003828680bb001c4e84059800e4d52029c007157d01460039456809b001c9434047800e203a009c7df30110036058800c80230e9c228896d12d625dc45f90e71192237c05a954d228611a41b084850eae1d648f0822506e6121a006c00d000a007c61780110026001c0478c6d1a622f849aa87d308a25a146964013811e31b4009813c801b008c026800d0d8204ac0238d308097527c00b40478d821ae4095804712da22fc025804f800e1b04133880f250e1cb469694351a55012ea34846a808f45ac7c64045800e203c133808c801b0034360804502ca1382022c0450d8204ac698897f089610bc2dc4045808a011c3e9800d0d8200e4095865d009655cc3fe8d3112e625ac41f88c91a5a09b40b2869f1a22167433486672c56045c500878b06961cf44098f492cfe2fe413a83770349012e0a6800c808f1b04636400d82a24ffc21787f726424c1c44a800d03e616b41f14045809a1b046174017800e005c4e893171a3900fe3148022806b03cc214403185ba1fc41dc881e80270a540094029800e486a010c8550515005e00b86b1205e00847554017806243c401f8017005200940478d2712e620fc4b6960717be348401a873b01b2130201fc0170052011c0128005006225dc46f90f1268a084c14a85f4806b001c0478d272c0e53945ef40318052590c00b8d23006253045ef811f1f7500c60238025011e349cb218d2312d6439c4b9883f12da252469081532d561124b9b91f71a3d00860188021007e02140118d1d14c6590ca9c8d2304d6347a018c005078a001c01080a5007e0214b038035168200944bb88df12e620fc4b688bf008e00c41e683c90e760a541d294e50bc22e7406c8b9a806b0084052803f010a581c012897711be25b445f80470046090409c8489079a0dac14a8bdf0e7605b44c98d2310563482010c021003e00d463595a51a4900d60258045048200fc0118d252f5a021400288c108a200d2025c04504823494025803f004618dc04280051886106c2e08c0b26da1a62025c03f010a011469288c12b4a31aa022c0451a4a00fc0428023004200145a98b711682012c5ce9643083618cc5cb8b6303ee2e4a025c03f010a008cbd68b990faa00845b8874706ea24b420d8b62808b2674692403f800a0f140c48b85000a101c010804b097600fc2008625011e349cb20916b1f9e54743d483a912da25dc49a888311be007c63582410912121422586cb008a07fc0eb9486807f00fc358404b807e1ac40038189170a001420380210802)))) (q (q (ReplayFast.packedGroup 6 0x10d400140c7809e2d82062c04f15a50306c008f0b0d3d02fe9dc8002816f002400f8451180d0286001841f086a0834c0080a0815700244ea8772810f013c5a840758e5a01d203cd3f3000501be7f78002809f00240018071009e007c003801b18ee001461c806f1a8601e44058435162220b41ba803917d501e60018007000a30e463b902f0012178c00f8b11051e1062037c0090006006c0038005187201c463b804f0bc6007c817806f1622020420c401b800640bc0048003000a01c402785e3003e006cbd6806f015601e46038ae50ea630c203cc003001201c4002804f0bc6006c03780ab2f5a007c03c8241118231bc7d8844b010d024e00186372f5a03342e1927c810f000c004900d0f7618dc22193f904be572478480871d4d01e657380b7161101be00180090c6e5eb418385c10c19006e004800502aa01c4027801f0036590c037807915ce2c1c252829f18f2024ca854079801201c402785e3003e230409c906700f24e64637807f1ee901e600183f518e201e451c8bba80f3590c03c8c6c80df002400287d7003e301c572845102ce090404080a52876199c33488db11ae21e4466890f21ce068c1f783eb00fe01ba00dc009000a013c3eb801f00e202ac00d8c0715ca11440b3824101020294a1d8fb10cce19a446d88d710f2233487381a307de0fac037d54d00e60eb41a981a4803700240018071000a02ac00f804f0bc6006c57380b716121f8c402915b008a01bcb718b07037a2c2a05bc009003e23941ba804580722b5a00dc00900e20014055804f003e09044608139000a05542f1801b18de01fc3a3872e8037000c004800502aa178c3f1915b1e9a3c2c78486930d2e270400ad6ef223e13ec00d84b1272a005402240ab8012007c0558c3480e35694001404f8006196402795a50012000c0038d1b003e31a403888c1050901c6001902f1605013e001800927e618bc3f2804f00e206c2055cb0d118231ca051c41f0005002600180a30011025e3598096805b00ac3a78358802b447c27d8015005a02aa04fc0b71da2022c76b4089a17e022476e4015813e1e440418014816f020c04290a8812f025c84640b380a2110a058c6b31f5241c4041907480eb01d4c07402f805e020c2d94097812e3b02057c051001902b61d387d922cd02ae1149776802b3fa486686492191000e0018015008d02a634e97a700f9005601c872d0029029e33e859309e902861fe800c80af3ccc72d80851e6900268098431000a015c004804680d702248008de31f49015e218800500ae01860aa8f6c80af3f0c0508005014e09b4030805706da4d94003984b2e122e24317843100d61bec37680a908964bb4a31926709260dac3c6895512ae22fc49b80ab28d21cac0cd40ab8d4a564c15c8f148153028400280a704da0184b848b8900d61bb4003984b0df61f5402b836d086209bc40b8987107e1e341b58991058a17f2053c0a1014e10c4b84800701460014c258b890faa4c6424c84950df61bb41b5844b12b1015e0508005014627149b2862f00ad029e050800280d70014050812f202601ac03040a583d6455a051c63b26c9028602380a10c0a00a400a40a1800a10c48098008813f3b844cc8e7e813b243c4c24099800a307204bc0852125025631e887f1009024e39e836b2799008e28d802281231474011408f8a3e008a045c507004502262858022810b143c01140838a2a008a039c07300450206310802280ff1374011407d8c7e1a3a00bc655002d01ee32b801680eb153c00b40718cde005a028c1e1002d013e2eb8016804b123c09440218b164ad200ec0bf1a61004603184b2800700e402893170006004403a8071029a008400e801f00de0092008c051262e000c03a829f0052004498b800300a250440274051800a014203cc29f2082563425d88c321da22c404f81e5065d000e0018d2e80eb000c5f4407180061ac2030c0032f9d01460018c36809f000c63a402580062e3a010c0031a8100560018251262e34ba008c0031a7900363298016800700e498b8051011e000c5f08d3114ce1f340068cb3004231b400a81ed00221fea010c02512e620fc001800d1966023c6988be1000a0084109814d1a5a0dd4b5584612d7a1cf469498571a550086012897711be000c0068cb317c2023c698802121d6120cb27873d00630dac9e68d2c804301440018be1004a25b445f8031025e0f3414e83c90f560034659808f1a6225dc46f896b21ce0ee40f68973107e247c45687cd14ce112c2298455202e110c220801703ae0c0c02690ef1a5a3efc86d930301ea00840514031801a00940018cb3011e34c44bb88df17c20ee44b9883f14da013469683752c9e3efcb5584612d7a112c11e873d1a5234ac01897170d7a0184257400d8006013c00e800d18da000c028800527b251a4845404f811e000c69890f7009d01ae044863903a901460028003262e30ba001c0390005011632880168007000c360801d882e117c2dc82368007017404780030d9208e2001c003014a00944b68949126a0ee496480510a7e1a8c0a693410d9a00740228b4b168a3e545a34045814a00944b6813700d2155c1958308803b0074052802512da24d40228ad70a322c2a022c0a5004a25b400f897711be25241208489008a01ac5f3813700d101ae1ba8f9517c90116052802512ee) (q (ReplayFast.packedGroup 6 0x204c3728fc72ee24352005c0d72b21000636f88110002002c1d388bd22a6232401891388017590cac882951f761b62000c001074e1d5c3a387590faa1cf400580650dc20b2401192d10062454c4a1959122c20a7402194a7009e17bc1128119002217440af404fa94e19742e488c1170e1904057404380021cf43ea87590e8e1d5c005803122a6564414e80650dc20b2401192d1074e250c08c85c922c20dac1b980431d22197411285ef0c820b0405788c1279a2e7a021c21723c2105422740318faa1d643ab800100ca1b84164802325a2114446d8985090a120c8a1837304360e9c0189161117a24942f78641085100c60c581f9090d008e22883a711960a3446688bf12c2262c46d959122c2044c8a1848509060a7410d837306d20ed449485cd0ba219aa005c451074e44e446688db0062120a000c74d0e8e1cf4000800b01da248c069400bac86037c45580d080030e9c3a387590faa114401180630002002c05c8e592246233415388db112640f424140238e7a1d1c3a68055009e03e422883a70eae1d643ea800f22724b4437082c90dca057402d865d044a00cc46c88db117e258447983c92b2217240898043054e1854447861d0c5a21ac14183051d1201cc24f802280671214019848280ab0e9c3a687570e8e1d643ea873d00aa015a02dce910066529a02ad64308a200dc4918ad913ba015202bc451006e015c02d88ab15ba27a402a405b806e114455880551645015e01b8451165a2b1402ac00f22bd013e0278d5317e222ac6a6404fac86248c5f74049a8261d1c39e8d1712462f72019c2170065003e14688cd1316236c40c8485001e120a01fc3a7130626144c588bf119a237c1e496af25a100f604d8009094e0d8c0d485d90d31005e050801680770eac00b401581fa005a004c029002e028c08581c9007a047400180410d2e03dc08d803b001249bc7f6910f023e040c3498015011203040248fb52cca00fc02a8dd4807f001401f805b2e69012600b80f70216072401e803b02361a5c08f81030d260054001811d05d2041c380870301d249dc3de86bf035a428201fc0170006028c0028fb50f0200e40aa831d007e00ac05d8f7700ae2b7c05e80851ee9010611680ea807f055478294631ee1002600b80f70216072401e811b0d2e047c0818693002a047400482ed23aa04044d08ea7088500f601480170076013408581c90206005c051805d003e34b400e88a31a2234ac58381e918d900ee35a86130216040c39b84c9025500de0658016805b1a9401b829b054603cc016829f08a20e9c3ec803b00ca39640c388cb0e8e25841be88370c82242201dc0f3006e086c1d381a1018653b44468983130a092445f88cd0d7500b610d83a70fb2161caa68983130a22fc4b088cd22c24b440c5802c806f1a9422883a70fb25bfc8a1915727e23a4414d82a31306085c07988bf22c24784016c41511160922004c09f0011005e03780168037013c5c840178212033c0848105006e04a4b2180170212001406a80f9003606140c1802d01b60e4c3be40378212040c0848105002e061406e818301aa03dc06d973f019200dc3be81e3024900de03c8109002e033c00dc1b52eb1005e094803b00f2042408280cf0006005c3a88501024202c47594017821204140028017007e000cc25803b00f2033c01e80410092092c75b9073006e045c09690010036378a024c0050212041400b8155000659bc0ec81170259010601e803f0076005c0848079020a033c00180051f4a3e841258117025a59ba01ec109020a001400b803f06da000cc25803b00f2033c020903b007a01847d6403d802e042408280cf000600f47d240418092001486c82e705d605ac19d9462807b01248398f1b022e00f4096900103160102030cb89049601fc372818b0cb603c201fc0050212041400b8060807700140848017020a05540018f6d0057612c1b6802788a2007a00bc02b002e0424013869702120414002808d008d005e0948079021200ac0f68017012a03543db93a90212033c01f85bb0212033c01f8691013e022c760803b00d5025606780211369022e03c8109020a033c0018fff1f4641e484085f30e2e344c58a8eaf163100be0908500802f042434b90930d2600ac03c80cf0116080c01f911f005e005a045c1090d2e00ac03c80cf0cda00fa015c109019e041402480050056443c3cb402b8212033c082807902521d4402480050f2e1a5c849908301164232013c10900f204140678095012d006601580270032138c18d8720811303dcb4c4009811242c2003c0090131000e0038002825b002495d412bac76000a094d42d0005049e0048e56824b00244d841218012275208fc0091e11047600495c8823740340014117801224ea08ad7a100050446bd68002821f549c001410da992000a085d24b000504268848002820b18ec00141038c5e000a07fd15b000503f6400800281f71f9c00140f98fca000a07bc7e3000503d60048cca81e30024657401f8012007a077c009147903b60048ccc81d7002423e40e9801209c2073c00915e103960048af281c7002460e40e18012307a06fc00919ad03660048c0281ab201400140d380122f2a068c009179901de00193b900ed033e31b8002819b002400f8c73019a2eec4e390da819b01b463883bb018d006e0f6801a8197) (ReplayFast.packedGroup 5 0x1c08d8c350f760f840498019001200b40908025008204b41168a5124ca0d9405580cf03120f84785800921a23f2c869906b20be41142c381670042058c418837906ea0d32016c007019e062400c801707c202fc785823d00063ecc0b38021187a30ec011cfb100ed006608a8007800630e400b802302ce02fc00c8007001604bc05286610096021a011c0bf1855006e102822b0c3500660408c2a800f062405f801707c23c2c0048003000e313c61e816700fe3edc0178fc6800f000c00b80bf0012006c0038029062d001e004823d00325ec4003401983120f84785823d00323ec4078401982ce006200dcc51189a30ec000807f02ce02749ee401780e2301a005c039002e001400d800b000630e45d8801f0236008c07d81b9180d008e08d80cf022203ec62780e3181e16dcc27401b80e2000c00d8125024e00140c480bf030a000c00580bf180e30e405b85eb1855006e002807100160624001801f180e2ec461c80b700361f640dc83752c6630cc618873d20ca3d7c35e80bf0242554c27d810e8043001403880d902ce03c200dcc072dc62ec200cc6df000201fc7e993991f8d005e005806880271cb4001811b0222043408a87b7014e095403e80748017002c0388011818e011c39b805d18d9003e0c4811b051d002e00f800f0c3a458445f88d9117a23241d383e10312000c00880bf003603fc00583990f76059c8af844b088602cc0ee80a904023ce2008d2d108a20a92007d161118a210445e88c9074e0f0c0c48003017e002c0b3915f25a23dec0cf844b172208f400785cb00a20be4059400fa2c223144208167033e09141d388bd1192457c226816900261f7c48588c704fe1eb40ca85f90b061b8c0d2400ba2c222fc46c88bd1192439c68d8d1714ba4b4448287d9228655342289145273a002c0b186630c820d4c13f81a48017458445f88d9117a232487392d1120a450caa6845102c6161c1a98483006a1212000c00100e21d1c639807100021d3402c8c708003001400580010e8e03843a680591865002e05f8001000a00dc572800b08a21d1c36f92c11876059c040807f014a243c32e866111b6121411e869d0d3e005c0108fc68017000400287470e7a233c61a4001803e0044032800b00021a941d387570e8e1d643ea8451001e4b4402d803311b225842f780bf0091004600083a70eb2007c2289139120a02b446588cd117e236cac8848303f200b2005d41300031d343a38001001603b402c80f4801700043a3874d2c86037c39e872b001622f400c88c90d6e429c07783a72a7a079c01b80e5002203c407c805280230f8436f873d0bc6457c0b380130a06))) (q (ReplayFast.packedGroup 4 0x1c00f800d002231cc000944b017e345a000c00b000e007c01f954d000234d400480b512260624376812f119a236c2428199017e345c25b804a80230034003800b003e04cc09d8019017e00840c58197047e06641228011074e00fcb56954d0fb24b448b4912302461d2c2c388cd11ea236c24183750f120244047802700ce17b424d805f0f590086003801f001a02fc2428fb111b6237446b88cd107e439c0108009004a197434f859d0046436c00f80270056512c0664023803e4d7cb5680228057007c013802b28962eea015d73700da34aa013cd1500da2f72012c81922d2008e3eb8c688043007c637944b1a25006600680070016007c05f8111019e024c00c83a7007e53b40e78d128033007c0c48a1118de00047d88399047a062c0cc869d1f66288c7e6400d803e11440084007800e000c0058189001a01c4015805d262e303200bc18900fe00ec7e386970ea21acc7e48e7901063f02006c003000e009c61c40078006002c00b8007003208f405f811b0f9630d40108c39003e003439e9030801b30e40c7811b0f76033c0c483e11e160034004808718620954000869901563ee2006cc3902361ee40c483e101263c2c004823d0d2a0034012802301e100360c4800d045202bc07440258cc230c40008fd08043000c0c48017017e) (q (ReplayFast.packedGroup 3 0xe4022960500522b64b718b20801300045864007818a00060028071000e002c001812f03120004c2580bf001e00340048111003500360058003025e34e4466828d18ee0e9c46d8d1b003e011c00685cb2ffa4c5c00e400d80964bec006400f8016001c001800118ee02fc68d8167074e0624c25812f22be112c023822b001a0044220844303ba003c08880cf015200f47e980130db1003e001800118ee02fc68d816703120a3c00780150075003e005800303120004c2580bf025e08ac0074011831208ac3dd811b001f003c102861a801f046c68d800f18ee059c00480171a71003605980510f82083c2af807a8003) (ReplayFast.packedGroup 1 0x4d006e4c5c003800300020024002805d164d002602e80e6800b00040028ae5000e0024005805d000201c4574400b88a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39677 : (runProg 6 (evenMask 217) (s39677,get4 s39677 0) p39677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h84 h93 h94 h102 h106 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3107,(R Z7446 u28 28),(R u1 Z3 1)⟩,⟨Z679,Z4308,Z679,Z679⟩,⟨Z1384,Z5312,Z1384,Z1384⟩,⟨Z2219,Z6378,Z2219,Z2219⟩⟩,⟨⟨(R u84 Z181 84),Z3445,(R Z7745 u28 28),(R u84 Z181 84)⟩,⟨(R u65 Z840 65),(R (R Z4578 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,Z5480,Z1614,Z1614⟩,⟨Z2438,Z6780,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z365 71),Z3691,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4848,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1816,Z5701,Z1816,Z1816⟩,⟨(R Z2662 u116 116),(R (R Z6944 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z541,Z3881,Z541,Z541⟩,⟨(R Z1208 u20 20),Z5001,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1993 7),Z5872,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2875,(R Z7192 u28 28),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3257,(R Z7502 u28 28),(R u65 Z26 65)⟩,⟨(R u7 Z720 7),Z4355,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1430,Z5351,Z1430,Z1430⟩,⟨Z2251,Z6514,Z2251,Z2251⟩⟩,⟨⟨Z268,Z3517,(R (R Z7796 u52 52) u116 116),Z268⟩,⟨Z883,Z4614,Z883,Z883⟩,⟨(R u1 Z1672 1),(R (R Z5588 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z6815,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z3737,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1077,Z4890,Z1077,Z1077⟩,⟨Z1845,(R (R Z5764 u42 42) u106 106),Z1845,Z1845⟩,⟨(R Z2767 u125 125),(R (R Z7014 u52 52) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4009 u42 42) u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1228,Z5048,Z1228,Z1228⟩,⟨Z2049,Z6034,Z2049,Z2049⟩,⟨(R u57 Z2939 57),(R Z7248 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3337,(R (R Z7616 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z770,Z4462,Z770,Z770⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5392,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u46 Z2296 46),Z6698,(R u46 Z2296 46),(R u46 Z2296 46)⟩⟩,⟨⟨(R u7 Z316 7),Z3566,(R (R Z7828 u52 52) u116 116),(R u7 Z316 7)⟩,⟨Z909,Z4702,Z909,Z909⟩,⟨(R (R Z1734 u38 38) u42 42),Z5619,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u121 Z2548 121),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z465 u42 42),Z3786,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1127 u94 94),Z4929,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1893 u38 38),(R (R Z5786 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2827,Z7069,Z2827,Z2827⟩⟩,⟨⟨Z587,(R (R Z4082 u42 42) u106 106),Z587,Z587⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5220,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u112 Z2073 112),Z6126,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2963 121),(R (R Z7270 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u112 Z797 112),(R (R Z4555 u42 42) u106 106),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨(R u93 Z1581 93),Z5446,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2413,Z6739,Z2413,Z2413⟩⟩,⟨⟨(R u71 Z333 71),Z3620,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z969,Z4784,Z969,Z969⟩,⟨Z1782,(R (R Z5664 u42 42) u106 106),Z1782,Z1782⟩,⟨Z2626,(R (R Z6881 u52 52) u116 116),Z2626,Z2626⟩⟩,⟨⟨Z497,Z3835,Z497,Z497⟩,⟨(R u71 Z1169 71),(R (R Z4956 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1962 102),Z5837,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2855,(R Z7128 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u93 Z635 93),Z4231,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1341,(R (R Z5271 u42 42) u106 106),Z1341,Z1341⟩,⟨(R Z2131 u106 106),Z6242,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3045 121),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3121 u116 116),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R Z700 u110 110),Z4322,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1391,Z5318,Z1391,Z1391⟩,⟨Z2223,Z6398,Z2223,Z2223⟩⟩,⟨⟨(R u84 Z187 84),Z3470,(R Z7750 u28 28),(R u84 Z187 84)⟩,⟨(R u65 Z849 65),(R (R Z4582 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5486,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2443,Z6789,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z369 71),Z3706,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1049 u29 29),(R (R Z4863 u42 42) u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1820,Z5705,Z1820,Z1820⟩,⟨Z2719,Z6964,Z2719,Z2719⟩⟩,⟨⟨Z546,Z3885,Z546,Z546⟩,⟨(R u84 Z1213 84),(R (R Z5016 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2007 71),Z5970,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2888,(R (R Z7200 u52 52) u116 116),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3261 u125 125) u128 128),Z7513,(R u65 Z30 65)⟩,⟨(R u71 Z733 71),Z4366,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1434 84),Z5362,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z6594 u52 52) u116 116),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩⟩,⟨⟨Z287,Z3524,(R (R Z7801 u52 52) u116 116),Z287⟩,⟨(R u84 Z891 84),Z4636,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),Z5595,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),(R (R Z6827 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3747,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4896,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1851,(R (R Z5774 u42 42) u106 106),Z1851,Z1851⟩,⟨(R u126 Z2800 126),(R (R Z7036 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z574,Z4014,Z574,Z574⟩,⟨(R u57 Z1244 57),Z5054,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2055 u48 48),Z6058,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2946 57),(R Z7253 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R Z7633 u28 28),(R u65 Z62 65)⟩,⟨(R Z780 u48 48),(R (R Z4476 u42 42) u106 106),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5405,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2310,Z6713,Z2310,Z2310⟩⟩,⟨⟨(R u71 Z320 71),Z3572,(R (R Z7835 u52 52) u116 116),(R u71 Z320 71)⟩,⟨Z932,Z4719,Z932,Z932⟩,⟨(R u102 Z1744 102),Z5630,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2560,Z6857,Z2560,Z2560⟩⟩,⟨⟨Z477,Z3803,Z477,Z477⟩,⟨(R u7 Z1137 7),Z4935,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1900 102),Z5792,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2833,Z7077,Z2833,Z2833⟩⟩,⟨⟨Z591,Z4114,Z591,Z591⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5238,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2083,Z6154,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7285 u52 52) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3417,(R (R Z7716 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z801,(R (R Z4566 u42 42) u106 106),Z801,Z801⟩,⟨Z1586,(R (R Z5464 u42 42) u106 106),Z1586,Z1586⟩,⟨Z2420,(R (R Z6746 u52 52) u116 116),Z2420,Z2420⟩⟩,⟨⟨(R u7 Z337 7),Z3642,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1001 84),Z4807,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1792,(R (R Z5669 u42 42) u106 106),Z1792,Z1792⟩,⟨(R Z2634 u52 52),Z6903,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨(R u71 Z1175 71),Z4963,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5857,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2859,(R Z7133 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u93 Z644 93),Z4241,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1361,(R (R Z5275 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2196,Z6298,Z2196,Z2196⟩,⟨(R u121 Z3055 121),(R (R Z7390 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3211,Z7463,(R u1 Z18 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z4332 u42 42) u106 106),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u84 Z1422 84),Z5324,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2236,Z6426,Z2236,Z2236⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3489,(R Z7759 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z4588 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1649,Z5497,Z1649,Z1649⟩,⟨(R u112 Z2485 112),Z6795,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3722,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1056,(R (R Z4867 u42 42) u106 106),Z1056,Z1056⟩,⟨Z1827,(R (R Z5755 u42 42) u106 106),Z1827,Z1827⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6980 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z551,Z3951,Z551,Z551⟩,⟨(R u84 Z1220 84),(R (R Z5020 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2016 71),(R Z5990 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7213 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,Z7541,(R u65 Z34 65)⟩,⟨(R u71 Z742 71),(R (R Z4430 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1438 84),(R (R Z5377 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u112 Z2275 112),(R (R Z6622 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R u102 Z291 102),Z3531,(R (R Z7810 u52 52) u116 116),(R u102 Z291 102)⟩,⟨Z899,Z4681,Z899,Z899⟩,⟨(R u65 Z1700 65),(R (R Z5609 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2524 57),(R (R Z6837 u52 52) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z441,Z3763,Z441,Z441⟩,⟨Z1103,Z4900,Z1103,Z1103⟩,⟨Z1862,(R (R Z5778 u42 42) u106 106),Z1862,Z1862⟩,⟨(R u126 Z2809 126),(R Z7043 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z578,Z4034,Z578,Z578⟩,⟨(R u121 Z1265 121),(R (R Z5198 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2061 112),Z6078,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2951 121),Z7258,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R Z7645 u28 28),(R u65 Z66 65)⟩,⟨Z785,Z4498,Z785,Z785⟩,⟨Z1560,Z5416,Z1560,Z1560⟩,⟨(R (R Z2342 u110 110) u125 125),Z6719,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z3610,(R (R Z7849 u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R Z941 u20 20),Z4731,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1757 102),Z5642,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6861 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z487,Z3823,Z487,Z487⟩,⟨(R u7 Z1146 7),(R (R Z4942 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1914,Z5810,Z1914,Z1914⟩,⟨Z2838,Z7084,Z2838,Z2838⟩⟩,⟨⟨Z596,Z4206,Z596,Z596⟩,⟨Z1317,(R (R Z5248 u42 42) u106 106),Z1317,Z1317⟩,⟨(R u57 Z2100 57),Z6182,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3021 57),Z7291,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z141,Z3427,(R Z7733 u28 28),Z141⟩,⟨Z805,(R (R Z4570 u42 42) u106 106),Z805,Z805⟩,⟨(R u93 Z1591 93),(R (R Z5469 u42 42) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u112 Z2429 112),(R Z6754 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u7 Z341 7),Z3651,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1008 84),Z4832,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1797,Z5682,Z1797,Z1797⟩,⟨Z2652,Z6924,Z2652,Z2652⟩⟩,⟨⟨Z519,Z3861,Z519,Z519⟩,⟨Z1191,Z4983,Z1191,Z1191⟩,⟨(R (R u102 Z1976 102) u110 110),Z5861,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2864,(R (R Z7143 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z654,(R (R Z4273 u42 42) u106 106),Z654,Z654⟩,⟨(R Z1365 u28 28),Z5282,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2204,Z6326,Z2204,Z2204⟩,⟨(R u121 Z3059 121),Z7416,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3234 u61 61) u64 64),Z7471,(R u65 Z22 65)⟩,⟨(R u7 Z713 7),Z4339,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1426,(R (R Z5342 u42 42) u106 106),Z1426,Z1426⟩,⟨Z2240,Z6446,Z2240,Z2240⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3501,(R (R Z7774 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z871,Z4599,Z871,Z871⟩,⟨(R (R Z1658 u94 94) u128 128),Z5505,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z6810,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z3727,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1064 93),Z4873,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1836,(R (R Z5759 u42 42) u106 106),Z1836,Z1836⟩,⟨Z2755,(R (R Z6990 u52 52) u116 116),Z2755,Z2755⟩⟩,⟨⟨Z559,Z3982,Z559,Z559⟩,⟨Z1224,Z5031,Z1224,Z1224⟩,⟨(R u71 Z2022 71),Z6006,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7231,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,(R (R Z7576 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),Z4440,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1484 93),(R (R Z5381 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u112 Z2286 112),(R (R Z6646 u52 52) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨(R u7 Z303 7),Z3547,(R (R Z7821 u52 52) u116 116),(R u7 Z303 7)⟩,⟨(R u84 Z904 84),Z4688,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1706,(R (R Z5614 u42 42) u106 106),Z1706,Z1706⟩,⟨(R u121 Z2541 121),(R Z6842 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z452,Z3780,Z452,Z452⟩,⟨Z1121,Z4922,Z1121,Z1121⟩,⟨(R Z1868 u116 116),(R (R Z5782 u42 42) u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2816 126),(R (R Z7051 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z583,Z4055,Z583,Z583⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5210,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u102 Z2068 102),Z6110,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2956 121),Z7264,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,Z7668,(R u65 Z70 65)⟩,⟨(R u112 Z791 112),Z4506,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1572,Z5437,Z1572,Z1572⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6729 u52 52) u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z3615,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z948 84),Z4778,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1768,Z5648,Z1768,Z1768⟩,⟨(R Z2610 u116 116),(R (R Z6872 u52 52) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R Z491 u106 106),Z3829,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u71 Z1161 71),Z4949,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1954 102),Z5826,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2843,Z7107,Z2843,Z2843⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4216 u42 42) u106 106),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1337 u94 94),Z5256,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2123 121),Z6210,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),Z7302,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3434,(R Z7741 u28 28),(R Z164 u20 20)⟩,⟨(R u1 Z821 1),(R (R Z4574 u42 42) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1597,Z5473,Z1597,Z1597⟩,⟨(R u112 Z2433 112),(R (R Z6762 u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u71 Z361 71),Z3663,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4843,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1808,Z5696,Z1808,Z1808⟩,⟨Z2658,Z6938,Z2658,Z2658⟩⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,⟨Z1202,Z4997,Z1202,Z1202⟩,⟨(R u7 Z1986 7),Z5868,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2869,(R (R Z7168 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u46 Z665 46),Z4278,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1373,Z5299,Z1373,Z1373⟩,⟨Z2213,Z6358,Z2213,Z2213⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7432 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3118 u116 116) u128 128),(R Z7448 u28 28),(R u1 Z4 1)⟩,⟨Z680,Z4311,Z680,Z680⟩,⟨Z1388,Z5314,Z1388,Z1388⟩,⟨Z2220,Z6386,Z2220,Z2220⟩⟩,⟨⟨(R u84 Z183 84),Z3452,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u84 Z183 84)⟩,⟨(R u65 Z843 65),(R (R Z4579 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2439,(R Z6783 u28 28),Z2439,Z2439⟩⟩,⟨⟨(R u71 Z366 71),Z3696,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1023,(R (R Z4859 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1817,Z5702,Z1817,Z1817⟩,⟨(R Z2663 u116 116),(R Z6949 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z543,Z3882,Z543,Z543⟩,⟨(R u84 Z1209 84),(R (R Z5012 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1995 7),Z5954,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2876,Z7193,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3258 u125 125) u128 128),Z7503,(R u65 Z27 65)⟩,⟨(R u7 Z722 7),Z4358,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1431 84),(R (R Z5353 u42 42) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2252,(R (R Z6526 u52 52) u116 116),Z2252,Z2252⟩⟩,⟨⟨(R Z269 u38 38),Z3519,Z7798,(R Z269 u38 38)⟩,⟨Z884,Z4618,Z884,Z884⟩,⟨(R u1 Z1674 1),Z5590,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,(R (R Z6816 u52 52) u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z424 65),Z3738,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1079,Z4891,Z1079,Z1079⟩,⟨Z1846,(R (R Z5765 u42 42) u106 106),Z1846,Z1846⟩,⟨(R Z2769 u125 125),Z7017,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4010 u42 42) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1232,Z5051,Z1232,Z1232⟩,⟨(R (R Z2052 u38 38) u48 48),Z6046,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z2940 57),(R Z7249 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,Z7624,(R u1 Z43 1)⟩,⟨Z772,Z4463,Z772,Z772⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5394,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u46 Z2297 46),(R (R Z6702 u52 52) u116 116),(R u46 Z2297 46),(R u46 Z2297 46)⟩⟩,⟨⟨(R u7 Z317 7),Z3568,(R (R Z7830 u52 52) u116 116),(R u7 Z317 7)⟩,⟨Z915,Z4706,Z915,Z915⟩,⟨(R Z1736 u42 42),Z5623,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2550 121),(R Z6847 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z467,Z3787,Z467,Z467⟩,⟨(R Z1128 u94 94),Z4932,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1894 u38 38),(R (R Z5787 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2828,(R Z7072 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z588,(R (R Z4083 u42 42) u106 106),Z588,Z588⟩,⟨Z1288,Z5221,Z1288,Z1288⟩,⟨(R u112 Z2074 112),(R Z6130 u28 28),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7273,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3388,Z7698,(R u7 (R u1 Z99 1) 7)⟩,⟨Z798,(R (R Z4557 u42 42) u106 106),Z798,Z798⟩,⟨(R u93 Z1582 93),Z5450,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2415,Z6741,Z2415,Z2415⟩⟩,⟨⟨Z334,Z3632,Z334,Z334⟩,⟨(R u84 Z997 84),Z4786,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1787,(R (R Z5666 u42 42) u106 106),Z1787,Z1787⟩,⟨Z2629,(R (R Z6883 u52 52) u116 116),Z2629,Z2629⟩⟩,⟨⟨Z499,Z3837,Z499,Z499⟩,⟨(R u71 Z1171 71),Z4958,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1963 102),Z5853,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2856,(R Z7129 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u93 Z637 93),Z4237,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1352,(R (R Z5272 u42 42) u106 106),Z1352,Z1352⟩,⟨Z2189,Z6266,Z2189,Z2189⟩,⟨(R u121 Z3046 121),(R (R Z7375 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3123 u116 116) u128 128),(R Z7452 u28 28),(R u1 Z10 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z4329 u42 42) u106 106),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1392,Z5319,Z1392,Z1392⟩,⟨Z2224,Z6402,Z2224,Z2224⟩⟩,⟨⟨Z189,Z3471,(R Z7751 u28 28),Z189⟩,⟨(R u65 Z851 65),(R (R Z4583 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1637,Z5487,Z1637,Z1637⟩,⟨Z2444,Z6790,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z370 71),Z3716,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1051 93),(R (R Z4864 u42 42) u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1822,Z5706,Z1822,Z1822⟩,⟨Z2735,Z6968,Z2735,Z2735⟩⟩,⟨⟨Z547,Z3886,Z547,Z547⟩,⟨(R u84 Z1215 84),(R (R Z5017 u42 42) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2010 71),Z5974,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7203,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3263 u125 125),(R (R Z7520 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u71 Z736 71),Z4367,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1435 84),(R (R Z5373 u42 42) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6598,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩⟩,⟨⟨(R u102 Z288 102),Z3527,(R (R Z7806 u52 52) u116 116),(R u102 Z288 102)⟩,⟨(R u84 Z892 84),Z4641,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),Z5596,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6831,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3754,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4897,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1853,(R (R Z5775 u42 42) u106 106),Z1853,Z1853⟩,⟨(R u126 Z2803 126),Z7038,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z575,Z4026,Z575,Z575⟩,⟨(R u57 Z1245 57),Z5056,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z6062 u28 28),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u57 Z2947 57),(R Z7254 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,Z7634,(R u65 Z63 65)⟩,⟨(R Z781 u48 48),Z4478,(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨(R Z2321 u61 61),Z6716,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z3574,(R (R Z7844 u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z935,Z4722,Z935,Z935⟩,⟨(R u102 Z1750 102),Z5639,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6858,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z478,Z3805,Z478,Z478⟩,⟨(R u7 Z1139 7),Z4936,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1902 102),Z5794,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2834,Z7078,Z2834,Z2834⟩⟩,⟨⟨Z592,Z4191,Z592,Z592⟩,⟨(R (R Z1312 u28 28) u58 58),Z5241,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2095 57),(R (R Z6162 u52 52) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R (R Z7288 u52 52) u116 116),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3422,(R (R Z7728 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u112 Z802 112),(R (R Z4567 u42 42) u106 106),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨Z1588,(R (R Z5465 u42 42) u106 106),Z1588,Z1588⟩,⟨(R Z2423 u48 48),Z6747,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u7 Z338 7),Z3644,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1002 84),Z4809,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1793,(R (R Z5670 u42 42) u106 106),Z1793,Z1793⟩,⟨(R Z2635 u52 52),Z6905,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z514,Z3858,Z514,Z514⟩,⟨Z1182,Z4964,Z1182,Z1182⟩,⟨(R (R u102 Z1972 102) u110 110),Z5858,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2860,(R Z7134 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z647,Z4246,Z647,Z647⟩,⟨(R Z1362 u28 28),(R (R Z5276 u42 42) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2198,Z6314,Z2198,Z2198⟩,⟨(R u121 Z3056 121),Z7398,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3231,Z7465,(R u65 Z19 65)⟩,⟨Z705,Z4334,Z705,Z705⟩,⟨Z1423,Z5325,Z1423,Z1423⟩,⟨Z2237,Z6430,Z2237,Z2237⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3491,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z859,Z4590,Z859,Z859⟩,⟨(R (R Z1654 u94 94) u128 128),Z5498,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u112 Z2487 112),(R (R Z6804 u52 52) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u1 Z396 1),Z3724,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1058 93),Z4868,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1829,(R (R Z5756 u42 42) u106 106),Z1829,Z1829⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6982 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z553,Z3955,Z553,Z553⟩,⟨(R u84 Z1221 84),Z5021,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2018 71),Z5994,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2914,(R Z7217 u28 28),Z2914,Z2914⟩⟩⟩,⟨⟨⟨Z35,Z3323,Z7547,Z35⟩,⟨(R u71 Z745 71),(R (R Z4431 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1439,(R (R Z5378 u42 42) u106 106),Z1439,Z1439⟩,⟨Z2276,Z6634,Z2276,Z2276⟩⟩,⟨⟨(R u102 Z292 102),Z3534,(R (R Z7813 u52 52) u116 116),(R u102 Z292 102)⟩,⟨(R u84 Z901 84),Z4682,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1701 65),(R (R Z5611 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2525 57),(R Z6839 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z443,Z3775,Z443,Z443⟩,⟨Z1105,Z4901,Z1105,Z1105⟩,⟨(R Z1865 u116 116),(R (R Z5779 u42 42) u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7046,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z580,Z4038,Z580,Z580⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5200,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2062,(R (R Z6094 u52 52) u116 116),Z2062,Z2062⟩,⟨(R u121 Z2952 121),Z7261,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z787,Z4501,Z787,Z787⟩,⟨Z1562,Z5431,Z1562,Z1562⟩,⟨(R (R Z2344 u110 110) u125 125),Z6720,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z3611,(R (R Z7851 u52 52) u116 116),(R u71 Z326 71)⟩,⟨(R Z942 u20 20),(R (R Z4741 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1762 u106 106),Z5645,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6864,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z488 u106 106),Z3826,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u7 Z1148 7),Z4944,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1923,Z5811,Z1923,Z1923⟩,⟨Z2839,(R Z7097 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z597,(R (R Z4213 u42 42) u106 106),Z597,Z597⟩,⟨Z1322,Z5252,Z1322,Z1322⟩,⟨(R u57 Z2102 57),(R Z6194 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3022 57),(R (R Z7292 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨Z159,Z3428,(R Z7734 u28 28),Z159⟩,⟨Z811,(R (R Z4571 u42 42) u106 106),Z811,Z811⟩,⟨(R u93 Z1592 93),(R (R Z5470 u42 42) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u112 Z2430 112),Z6755,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u7 Z342 7),Z3654,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1010 84),Z4835,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1799,Z5693,Z1799,Z1799⟩,⟨Z2655,Z6925,Z2655,Z2655⟩⟩,⟨⟨Z522,Z3862,Z522,Z522⟩,⟨Z1196,Z4986,Z1196,Z1196⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨Z2865,(R (R Z7150 u52 52) u116 116),Z2865,Z2865⟩⟩,⟨⟨Z657,(R (R Z4274 u42 42) u106 106),Z657,Z657⟩,⟨(R Z1366 u28 28),Z5284,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2207,(R (R Z6342 u52 52) u116 116),Z2207,Z2207⟩,⟨(R u121 Z3060 121),Z7418,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3235 u61 61) u64 64),(R (R Z7472 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u7 Z714 7),Z4340,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1427,Z5343,Z1427,Z1427⟩,⟨Z2241,Z6450,Z2241,Z2241⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3503,Z7776,(R u71 (R u65 Z232 65) 71)⟩,⟨Z873,Z4602,Z873,Z873⟩,⟨(R u1 Z1663 1),Z5506,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6811,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3729,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1067 93),Z4875,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1842 u52 52),(R (R Z5760 u42 42) u106 106),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2758,(R Z6994 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z561,Z3986,Z561,Z561⟩,⟨(R u84 Z1225 84),Z5032,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2023 71),Z6014,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2928 u128 128),(R Z7238 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u71 Z751 71),Z4449,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1485 93),Z5387,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u112 Z2287 112),(R (R Z6666 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨(R u7 Z304 7),Z3550,Z7823,(R u7 Z304 7)⟩,⟨(R u84 Z905 84),Z4690,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,(R (R Z5615 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R Z6843 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z454,Z3782,Z454,Z454⟩,⟨(R Z1123 u94 94),Z4924,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1869 u116 116),(R (R Z5783 u42 42) u106 106),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7060,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z584,Z4064,Z584,Z584⟩,⟨(R u121 Z1276 121),(R (R Z5212 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 (R u102 Z2070 102) 112),Z6114,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨(R u121 Z2957 121),Z7265,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R (R Z7671 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R u112 Z794 112),Z4510,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R Z1574 u29 29),Z5439,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z6731,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩⟩,⟨⟨(R u71 Z330 71),Z3616,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z950 84),Z4780,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1770,Z5650,Z1770,Z1770⟩,⟨Z2611,Z6874,Z2611,Z2611⟩⟩,⟨⟨(R Z492 u106 106),Z3830,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u71 Z1163 71),Z4951,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1956 102),Z5832,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2852,(R Z7108 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z621,Z4218,Z621,Z621⟩,⟨Z1338,Z5257,Z1338,Z1338⟩,⟨(R u121 Z2125 121),(R (R Z6226 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R (R Z7305 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3437,(R Z7742 u28 28),(R Z165 u20 20)⟩,⟨(R u1 Z823 1),(R (R Z4575 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1598,Z5476,Z1598,Z1598⟩,⟨(R u112 Z2434 112),(R Z6769 u28 28),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u71 Z362 71),Z3665,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4844,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1813,Z5698,Z1813,Z1813⟩,⟨Z2659,Z6939,Z2659,Z2659⟩⟩,⟨⟨Z535,Z3868,Z535,Z535⟩,⟨(R Z1203 u20 20),Z4998,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1987 7),Z5869,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2872,(R (R Z7170 u52 52) u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u46 Z667 46),Z4291,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1375,Z5301,Z1375,Z1375⟩,⟨Z2214,Z6366,Z2214,Z2214⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7442 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3119 u116 116) u128 128),(R Z7449 u28 28),(R u1 Z5 1)⟩,⟨Z683,Z4312,Z683,Z683⟩,⟨Z1389,Z5315,Z1389,Z1389⟩,⟨Z2221,Z6390,Z2221,Z2221⟩⟩,⟨⟨(R u84 Z184 84),Z3454,(R Z7748 u28 28),(R u84 Z184 84)⟩,⟨(R u65 Z845 65),(R (R Z4580 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5483,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2440,Z6786,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z367 71),Z3699,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1044 u29 29),(R (R Z4860 u42 42) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1818,Z5703,Z1818,Z1818⟩,⟨(R Z2664 u116 116),Z6950,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z544,Z3883,Z544,Z544⟩,⟨Z1210,(R (R Z5013 u42 42) u106 106),Z1210,Z1210⟩,⟨(R u7 Z1996 7),Z5958,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2877,Z7195,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3259 u125 125) u128 128),(R (R Z7510 u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R u7 Z723 7),Z4359,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1432,Z5358,Z1432,Z1432⟩,⟨Z2262,(R Z6554 u28 28),Z2262,Z2262⟩⟩,⟨⟨(R Z270 u38 38),Z3521,Z7799,(R Z270 u38 38)⟩,⟨(R Z885 u20 20),Z4625,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1677 1),Z5592,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2509 57),Z6818,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3742,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1082,Z4892,Z1082,Z1082⟩,⟨Z1848,(R (R Z5766 u42 42) u106 106),Z1848,Z1848⟩,⟨(R Z2770 u125 125),(R (R Z7020 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4011 u42 42) u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1235,Z5052,Z1235,Z1235⟩,⟨(R Z2053 u38 38),Z6050,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2941 57),(R Z7250 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3341,(R (R Z7628 u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z775,(R (R Z4473 u42 42) u106 106),Z775,Z775⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5395,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u46 Z2300 46),Z6706,(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨(R u71 Z318 71),Z3569,Z7831,(R u71 Z318 71)⟩,⟨Z917,Z4709,Z917,Z917⟩,⟨(R u102 Z1739 102),Z5624,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2551 121),(R (R Z6854 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z469,Z3789,Z469,Z469⟩,⟨(R u7 Z1132 7),Z4933,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1898 102),(R (R Z5788 u42 42) u106 106),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2829,Z7074,Z2829,Z2829⟩⟩,⟨⟨Z589,(R (R Z4084 u42 42) u106 106),Z589,Z589⟩,⟨Z1296,Z5235,Z1296,Z1296⟩,⟨Z2075,Z6134,Z2075,Z2075⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7275,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3390,(R (R Z7703 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u112 Z799 112),(R (R Z4558 u42 42) u106 106),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u93 Z1583 93),Z5452,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2417,Z6744,Z2417,Z2417⟩⟩,⟨⟨(R u7 Z335 7),Z3635,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z998 84),(R (R Z4789 u42 42) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,(R (R Z5667 u42 42) u106 106),Z1788,Z1788⟩,⟨Z2632,Z6894,Z2632,Z2632⟩⟩,⟨⟨Z500,Z3840,Z500,Z500⟩,⟨(R u71 Z1172 71),Z4960,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z1966 102),Z5855,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2857,(R Z7130 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z638,Z4239,Z638,Z638⟩,⟨Z1355,(R (R Z5273 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2190,(R (R Z6286 u52 52) u116 116),Z2190,Z2190⟩,⟨(R u121 Z3047 121),Z7378,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z3204 126),(R (R Z7459 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z4330 u42 42) u106 106),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1393,Z5321,Z1393,Z1393⟩,⟨Z2232,Z6414,Z2232,Z2232⟩⟩,⟨⟨Z194,Z3472,(R (R (R Z7752 u28 28) u52 52) u116 116),Z194⟩,⟨(R u65 Z853 65),(R (R Z4586 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1638,Z5495,Z1638,Z1638⟩,⟨Z2446,(R (R Z6791 u52 52) u116 116),Z2446,Z2446⟩⟩,⟨⟨Z387,Z3718,Z387,Z387⟩,⟨Z1053,(R (R Z4865 u42 42) u106 106),Z1053,Z1053⟩,⟨Z1823,Z5707,Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6972 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z548,Z3895,Z548,Z548⟩,⟨Z1217,(R (R Z5018 u42 42) u106 106),Z1217,Z1217⟩,⟨(R u71 Z2012 71),Z5978,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7204,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R u71 Z739 71),Z4368,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1436,(R (R Z5374 u42 42) u106 106),Z1436,Z1436⟩,⟨(R u112 Z2273 112),Z6602,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u102 Z289 102),Z3528,Z7808,(R u102 Z289 102)⟩,⟨(R u84 Z894 84),Z4644,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1695 65),Z5597,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),Z6833,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z436,Z3756,Z436,Z436⟩,⟨(R (R Z1101 u30 30) u54 54),Z4898,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1857,(R (R Z5776 u42 42) u106 106),Z1857,Z1857⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7039,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z576,Z4027,Z576,Z576⟩,⟨(R u57 Z1250 57),Z5193,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u112 (R u102 Z2058 102) 112),Z6066,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,Z7636,(R u65 Z64 65)⟩,⟨(R Z783 u48 48),Z4490,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1558,Z5409,Z1558,Z1558⟩,⟨Z2334,Z6717,Z2334,Z2334⟩⟩,⟨⟨(R u71 Z322 71),Z3575,(R (R Z7846 u52 52) u116 116),(R u71 Z322 71)⟩,⟨(R Z938 u20 20),Z4729,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1751 102),Z5640,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6859,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z480,Z3806,Z480,Z480⟩,⟨(R u7 Z1141 7),Z4937,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1903 102),Z5804,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2836,(R (R Z7080 u52 52) u116 116),Z2836,Z2836⟩⟩,⟨⟨Z593,Z4195,Z593,Z593⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5244,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z6166,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),Z7289,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3424,Z7729,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u112 Z803 112),(R (R Z4568 u42 42) u106 106),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1589,(R (R Z5467 u42 42) u106 106),Z1589,Z1589⟩,⟨(R Z2426 u48 48),Z6749,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u7 Z339 7),Z3645,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1004 84),Z4811,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1794,(R (R Z5671 u42 42) u106 106),Z1794,Z1794⟩,⟨(R Z2637 u52 52),Z6906,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z515,Z3859,Z515,Z515⟩,⟨Z1184,Z4965,Z1184,Z1184⟩,⟨(R (R u102 Z1974 102) u110 110),Z5859,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2862,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨Z652,Z4248,Z652,Z652⟩,⟨(R Z1363 u28 28),Z5277,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2200,Z6318,Z2200,Z2200⟩,⟨(R u121 Z3057 121),(R (R Z7409 u52 52) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3232 u61 61) u64 64),(R (R Z7466 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u7 Z707 7),Z4335,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1424,Z5326,Z1424,Z1424⟩,⟨Z2238,Z6438,Z2238,Z2238⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3498,(R (R (R Z7764 u28 28) u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z864,Z4592,Z864,Z864⟩,⟨(R (R Z1655 u94 94) u128 128),Z5501,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u112 Z2489 112),Z6807,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u1 Z398 1),Z3725,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1060 93),Z4870,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1831,(R (R Z5757 u42 42) u106 106),Z1831,Z1831⟩,⟨(R Z2745 u61 61),Z6983,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z555,Z3959,Z555,Z555⟩,⟨Z1222,Z5026,Z1222,Z1222⟩,⟨(R u71 Z2019 71),Z5998,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2920,(R (R Z7225 u52 52) u116 116),Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,(R (R Z7550 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R u71 Z746 71),(R (R Z4432 u42 42) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1440 84),(R (R Z5379 u42 42) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2277,Z6638,Z2277,Z2277⟩⟩,⟨⟨(R u102 Z293 102),Z3545,(R (R Z7815 u52 52) u116 116),(R u102 Z293 102)⟩,⟨(R u84 Z902 84),Z4683,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),(R (R Z5612 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R Z6840 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z446,Z3776,Z446,Z446⟩,⟨Z1108,Z4903,Z1108,Z1108⟩,⟨Z1866,(R (R Z5780 u42 42) u106 106),Z1866,Z1866⟩,⟨(R u126 Z2813 126),Z7048,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z581,Z4042,Z581,Z581⟩,⟨(R u121 Z1270 121),Z5207,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2064 112),Z6098,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2953 121),Z7262,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,(R (R Z7665 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u112 Z788 112),Z4502,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1563,(R (R Z5433 u42 42) u106 106),Z1563,Z1563⟩,⟨(R (R Z2345 u110 110) u125 125),Z6723,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z3613,(R (R Z7852 u52 52) u116 116),(R u71 Z327 71)⟩,⟨(R u84 Z945 84),Z4771,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1765,Z5646,Z1765,Z1765⟩,⟨(R Z2607 u116 116),Z6865,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z489 u106 106),Z3827,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u7 Z1149 7),Z4946,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1951 102),Z5823,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2840,Z7100,Z2840,Z2840⟩⟩,⟨⟨Z598,(R (R Z4214 u42 42) u106 106),Z598,Z598⟩,⟨Z1328,Z5253,Z1328,Z1328⟩,⟨(R Z2105 u42 42),Z6198,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z3029 57),Z7299,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3430,(R Z7736 u28 28),(R Z162 u20 20)⟩,⟨(R u1 Z814 1),(R (R Z4572 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1594 93),(R (R Z5471 u42 42) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u112 Z2431 112),Z6757,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u7 Z343 7),Z3660,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1013 84),Z4836,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1803,Z5694,Z1803,Z1803⟩,⟨Z2656,Z6927,Z2656,Z2656⟩⟩,⟨⟨Z523,Z3863,Z523,Z523⟩,⟨Z1197,Z4990,Z1197,Z1197⟩,⟨(R u7 Z1981 7),Z5864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2866,(R (R Z7156 u52 52) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4275 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1370,Z5289,Z1370,Z1370⟩,⟨Z2210,Z6350,Z2210,Z2210⟩,⟨Z3069,Z7420,Z3069,Z3069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3255,(R (R Z7484 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u7 Z716 7),Z4347,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1428 84),Z5347,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2242,(R (R Z6486 u52 52) u116 116),Z2242,Z2242⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3505,Z7777,(R u71 (R u65 Z233 65) 71)⟩,⟨Z881,Z4606,Z881,Z881⟩,⟨(R u1 Z1666 1),Z5507,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z6812,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z3733,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1072,Z4877,Z1072,Z1072⟩,⟨(R Z1843 u52 52),(R (R Z5762 u42 42) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2761,(R Z6997 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z564,Z3990,Z564,Z564⟩,⟨(R u84 Z1226 84),Z5033,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2030,Z6018,Z2030,Z2030⟩,⟨(R (R Z2929 u116 116) u128 128),Z7241,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3333,Z7613,(R u1 Z40 1)⟩,⟨Z758,Z4460,Z758,Z758⟩,⟨(R u93 Z1487 93),Z5389,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2292 u106 106),(R (R Z6682 u52 52) u116 116),(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R u7 Z306 7),Z3563,Z7824,(R u7 Z306 7)⟩,⟨(R u84 Z906 84),Z4691,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1715,(R (R Z5616 u42 42) u106 106),Z1715,Z1715⟩,⟨(R u121 Z2544 121),(R Z6844 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z457,Z3783,Z457,Z457⟩,⟨(R Z1124 u94 94),Z4925,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1870 u116 116),(R (R Z5784 u42 42) u106 106),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2825,Z7061,Z2825,Z2825⟩⟩,⟨⟨Z585,Z4075,Z585,Z585⟩,⟨(R u121 Z1277 121),Z5216,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u102 Z2071 102) 112),Z6118,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨(R u121 Z2961 121),Z7267,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨Z87,Z3384,(R (R Z7676 u52 52) u116 116),Z87⟩,⟨Z795,(R (R Z4553 u42 42) u106 106),Z795,Z795⟩,⟨(R Z1579 u29 29),Z5441,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2401,Z6733,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z331 71),Z3617,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z952 84),Z4781,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1773,Z5652,Z1773,Z1773⟩,⟨(R Z2612 u116 116),(R (R Z6876 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z493,Z3832,Z493,Z493⟩,⟨(R u71 Z1165 71),Z4953,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1957 102),Z5833,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2853,(R Z7118 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u93 Z628 93),Z4229,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1339 u94 94),(R (R Z5268 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2126 121),Z6230,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R Z7354 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3441,(R Z7743 u28 28),(R Z166 u20 20)⟩,⟨(R u1 Z825 1),(R (R Z4576 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1604,Z5478,Z1604,Z1604⟩,⟨(R u112 Z2435 112),Z6773,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u71 Z363 71),Z3670,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4846,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1814,Z5699,Z1814,Z1814⟩,⟨(R Z2660 u116 116),Z6941,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z538,Z3875,Z538,Z538⟩,⟨(R Z1205 u20 20),Z4999,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1990 7),Z5870,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2873,(R (R Z7172 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u46 Z670 46),Z4292,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1377,Z5302,Z1377,Z1377⟩,⟨Z2216,Z6370,Z2216,Z2216⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7444 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3120 u128 128),(R Z7450 u28 28),(R u1 Z6 1)⟩,⟨Z689,Z4320,Z689,Z689⟩,⟨Z1390,(R (R Z5317 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2222,(R (R Z6394 u52 52) u116 116),Z2222,Z2222⟩⟩,⟨⟨(R u84 Z186 84),Z3469,(R Z7749 u28 28),(R u84 Z186 84)⟩,⟨(R u65 Z847 65),(R (R Z4581 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5484,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2441,Z6787,Z2441,Z2441⟩⟩,⟨⟨(R u71 Z368 71),Z3703,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1046,(R (R Z4862 u42 42) u106 106),Z1046,Z1046⟩,⟨Z1819,Z5704,Z1819,Z1819⟩,⟨Z2665,(R (R Z6957 u52 52) u116 116),Z2665,Z2665⟩⟩,⟨⟨Z545,Z3884,Z545,Z545⟩,⟨Z1212,(R (R Z5015 u42 42) u106 106),Z1212,Z1212⟩,⟨(R u7 Z1997 7),Z5962,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,Z7198,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3260 u125 125) u128 128),(R Z7512 u28 28),(R u65 Z29 65)⟩,⟨(R u7 Z725 7),Z4362,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1433,Z5360,Z1433,Z1433⟩,⟨(R (R Z2263 u42 42) u48 48),(R (R (R Z6562 u28 28) u52 52) u116 116),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩⟩,⟨⟨(R u102 Z286 102),Z3522,Z7800,(R u102 Z286 102)⟩,⟨(R Z887 u20 20),Z4635,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1689 65),Z5594,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6823,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3746,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1088,Z4893,Z1088,Z1088⟩,⟨Z1849,(R (R Z5767 u42 42) u106 106),Z1849,Z1849⟩,⟨(R Z2771 u125 125),(R (R Z7034 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z573,(R (R Z4012 u42 42) u106 106),Z573,Z573⟩,⟨(R u57 Z1239 57),Z5053,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6054,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u57 Z2945 57),(R Z7252 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R (R Z7632 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z779,(R (R Z4474 u42 42) u106 106),Z779,Z779⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5396,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2306,(R (R Z6710 u52 52) u116 116),Z2306,Z2306⟩⟩,⟨⟨(R u71 Z319 71),Z3570,(R (R Z7832 u52 52) u116 116),(R u71 Z319 71)⟩,⟨Z928,Z4711,Z928,Z928⟩,⟨Z1741,Z5626,Z1741,Z1741⟩,⟨Z2556,Z6856,Z2556,Z2556⟩⟩,⟨⟨Z472,Z3801,Z472,Z472⟩,⟨(R u7 Z1135 7),Z4934,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1899 102),Z5790,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2830,Z7075,Z2830,Z2830⟩⟩,⟨⟨Z590,Z4086,Z590,Z590⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5237 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2076 112),Z6150,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7276 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3413,Z7713,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u112 Z800 112),(R (R Z4565 u42 42) u106 106),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1585,Z5453,Z1585,Z1585⟩,⟨Z2418,Z6745,Z2418,Z2418⟩⟩,⟨⟨(R u7 Z336 7),Z3641,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z999 84),(R (R Z4803 u42 42) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1791,(R (R Z5668 u42 42) u106 106),Z1791,Z1791⟩,⟨Z2633,(R (R Z6899 u52 52) u116 116),Z2633,Z2633⟩⟩,⟨⟨Z503,Z3841,Z503,Z503⟩,⟨(R u71 Z1174 71),Z4962,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1969 102),Z5856,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2858,(R Z7132 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u93 Z641 93),Z4240,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1358,(R (R Z5274 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2194,Z6294,Z2194,Z2194⟩,⟨(R u121 Z3048 121),(R (R Z7381 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7461,(R u1 Z17 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z4331 u42 42) u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1421,Z5322,Z1421,Z1421⟩,⟨Z2233,Z6418,Z2233,Z2233⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3488,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z4587 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1640,Z5496,Z1640,Z1640⟩,⟨Z2453,Z6794,Z2453,Z2453⟩⟩,⟨⟨(R u1 Z389 1),Z3719,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1054 93),(R (R Z4866 u42 42) u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1825,(R (R Z5753 u42 42) u106 106),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),Z6973,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z550,(R (R Z3935 u42 42) u106 106),Z550,Z550⟩,⟨(R u84 Z1219 84),(R (R Z5019 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2013 71),Z5986,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7208,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3319,Z7539,(R u65 Z33 65)⟩,⟨(R u71 Z740 71),(R (R Z4429 u42 42) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1437 84),(R (R Z5376 u42 42) u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u112 Z2274 112),Z6614,(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨Z290,Z3530,Z7809,Z290⟩,⟨Z897,Z4679,Z897,Z897⟩,⟨(R u65 Z1698 65),(R (R Z5608 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),Z6835,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z440,Z3757,Z440,Z440⟩,⟨(R (R Z1102 u30 30) u54 54),Z4899,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1859,(R (R Z5777 u42 42) u106 106),Z1859,Z1859⟩,⟨(R u126 Z2807 126),Z7042,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z577,Z4030,Z577,Z577⟩,⟨(R u57 Z1251 57),Z5196,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u102 Z2059 102),Z6074,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2949 121),(R Z7256 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,(R (R Z7641 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R Z784 u48 48),Z4494,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1559,Z5411,Z1559,Z1559⟩,⟨Z2336,Z6718,Z2336,Z2336⟩⟩,⟨⟨(R u71 Z324 71),Z3579,(R (R Z7848 u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R Z940 u20 20),Z4730,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1754,Z5641,Z1754,Z1754⟩,⟨(R (R Z2584 u52 52) u58 58),Z6860,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z483,Z3809,Z483,Z483⟩,⟨(R u7 Z1145 7),Z4939,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1905 102),Z5806,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2837,Z7083,Z2837,Z2837⟩⟩,⟨⟨Z594,Z4205,Z594,Z594⟩,⟨Z1316,Z5245,Z1316,Z1316⟩,⟨(R u57 Z2099 57),Z6174,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),(R (R Z7290 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3425,(R (R Z7732 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u112 Z804 112),(R (R Z4569 u42 42) u106 106),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u93 Z1590 93),(R (R Z5468 u42 42) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u112 Z2428 112),Z6753,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u7 Z340 7),Z3649,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1007 84),(R (R Z4828 u42 42) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1796,Z5672,Z1796,Z1796⟩,⟨Z2651,(R (R Z6915 u52 52) u116 116),Z2651,Z2651⟩⟩,⟨⟨Z518,Z3860,Z518,Z518⟩,⟨Z1186,(R (R Z4981 u42 42) u106 106),Z1186,Z1186⟩,⟨(R (R u102 Z1975 102) u110 110),Z5860,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2863,(R Z7136 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z653,Z4266,Z653,Z653⟩,⟨(R Z1364 u28 28),Z5279,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2202,Z6322,Z2202,Z2202⟩,⟨(R u121 Z3058 121),(R Z7413 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3233 u61 61) u64 64),Z7469,(R u65 Z21 65)⟩,⟨(R u7 Z710 7),Z4338,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1425 84),Z5340,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2239,(R (R Z6442 u52 52) u116 116),Z2239,Z2239⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3500,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z869,Z4598,Z869,Z869⟩,⟨(R (R Z1656 u94 94) u128 128),Z5502,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u112 Z2498 112),(R Z6808 u28 28),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u1 Z401 1),Z3726,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1062,Z4872,Z1062,Z1062⟩,⟨Z1833,(R (R Z5758 u42 42) u106 106),Z1833,Z1833⟩,⟨Z2752,Z6985,Z2752,Z2752⟩⟩,⟨⟨Z557,Z3967,Z557,Z557⟩,⟨Z1223,Z5030,Z1223,Z1223⟩,⟨(R u71 Z2021 71),Z6002,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7227,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,(R (R Z7566 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u71 Z748 71),Z4434,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1443,(R (R Z5380 u42 42) u106 106),Z1443,Z1443⟩,⟨(R u112 Z2285 112),Z6642,(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨Z294,Z3546,(R (R Z7817 u52 52) u116 116),Z294⟩,⟨(R u84 Z903 84),Z4686,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),(R (R Z5613 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),(R Z6841 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z451,Z3778,Z451,Z451⟩,⟨Z1114,Z4921,Z1114,Z1114⟩,⟨(R Z1867 u116 116),(R (R Z5781 u42 42) u106 106),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7049,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z582,Z4046,Z582,Z582⟩,⟨(R u121 Z1271 121),Z5209,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u102 Z2067 102) 112),Z6102,(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,⟨(R u121 Z2955 121),(R (R Z7263 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,Z7667,(R u65 Z69 65)⟩,⟨Z790,Z4503,Z790,Z790⟩,⟨Z1571,Z5435,Z1571,Z1571⟩,⟨(R (R Z2346 u110 110) u125 125),Z6728,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z3614,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z947 84),(R (R Z4774 u42 42) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1767,Z5647,Z1767,Z1767⟩,⟨(R Z2608 u116 116),(R (R Z6867 u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z490 u106 106),Z3828,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u71 Z1158 71),Z4947,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1953 102),Z5825,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2842,Z7104,Z2842,Z2842⟩⟩,⟨⟨Z599,(R (R Z4215 u42 42) u106 106),Z599,Z599⟩,⟨(R Z1336 u94 94),Z5254,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2121 121),Z6206,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),Z7300,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨Z163,Z3433,(R (R (R Z7739 u28 28) u52 52) u116 116),Z163⟩,⟨(R u1 Z817 1),(R (R Z4573 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u93 Z1595 93),(R (R Z5472 u42 42) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u112 Z2432 112),Z6760,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u7 Z344 7),Z3661,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1017 84),(R (R Z4839 u42 42) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1805,Z5695,Z1805,Z1805⟩,⟨Z2657,Z6935,Z2657,Z2657⟩⟩,⟨⟨Z526,Z3864,Z526,Z526⟩,⟨Z1198,(R (R Z4992 u42 42) u106 106),Z1198,Z1198⟩,⟨(R u7 Z1984 7),Z5866,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2868,(R (R Z7165 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨Z663,(R (R Z4276 u42 42) u106 106),Z663,Z663⟩,⟨Z1372,Z5290,Z1372,Z1372⟩,⟨Z2212,Z6354,Z2212,Z2212⟩,⟨Z3071,(R (R Z7421 u52 52) u116 116),Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3256,(R (R Z7488 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u7 Z719 7),Z4350,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1429 84),Z5349,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2250,Z6506,Z2250,Z2250⟩⟩,⟨⟨Z247,Z3506,(R (R Z7789 u52 52) u116 116),Z247⟩,⟨Z882,Z4610,Z882,Z882⟩,⟨(R u1 Z1668 1),Z5508,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z6813,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3735,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1076,Z4889,Z1076,Z1076⟩,⟨(R Z1844 u52 52),(R (R Z5763 u42 42) u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2766 u125 125),(R (R (R Z6999 u28 28) u52 52) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z569 u28 28),Z4002,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1227 84),Z5044,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2036,(R (R Z6022 u52 52) u116 116),Z2036,Z2036⟩,⟨(R (R Z2930 u116 116) u128 128),Z7244,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3335,Z7615,(R u1 Z41 1)⟩,⟨Z764,Z4461,Z764,Z764⟩,⟨(R u93 Z1490 93),Z5391,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2295,(R (R Z6694 u52 52) u116 116),Z2295,Z2295⟩⟩,⟨⟨(R u7 Z314 7),Z3564,(R (R Z7825 u52 52) u116 116),(R u7 Z314 7)⟩,⟨Z907,Z4694,Z907,Z907⟩,⟨Z1728,Z5617,Z1728,Z1728⟩,⟨(R u121 Z2547 121),(R Z6845 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z462 u42 42),Z3784,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1126 u94 94),(R (R Z4927 u42 42) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1871,(R (R Z5785 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2826,Z7063,Z2826,Z2826⟩⟩,⟨⟨Z586,(R (R Z4081 u42 42) u106 106),Z586,Z586⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5218,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u102 Z2072 102),Z6122,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2962 121),Z7269,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z88,Z3385,(R (R Z7683 u52 52) u116 116),Z88⟩,⟨Z796,(R (R Z4554 u42 42) u106 106),Z796,Z796⟩,⟨(R u93 Z1580 93),(R (R Z5444 u42 42) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2412,(R Z6738 u28 28),Z2412,Z2412⟩⟩,⟨⟨(R u71 Z332 71),Z3619,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z958,Z4783,Z958,Z958⟩,⟨Z1779,(R (R Z5663 u42 42) u106 106),Z1779,Z1779⟩,⟨Z2613,(R (R Z6879 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨Z496,Z3833,Z496,Z496⟩,⟨(R u71 Z1167 71),Z4954,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1960 102),Z5835,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2854,(R (R Z7126 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u93 Z631 93),Z4230,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1340 u94 94),(R (R Z5269 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 Z2128 121),Z6238,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R Z7358 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3443,(R Z7744 u28 28),(R u84 Z179 84)⟩,⟨(R u1 Z827 1),(R (R Z4577 u42 42) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨(R u112 Z2437 112),(R (R Z6777 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u71 Z364 71),Z3689,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4847,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1815,Z5700,Z1815,Z1815⟩,⟨(R Z2661 u116 116),Z6943,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z540,Z3880,Z540,Z540⟩,⟨(R Z1207 u20 20),Z5000,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1992 7),Z5871,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2874,Z7181,Z2874,Z2874⟩⟩,⟨⟨(R Z673 u30 30),Z4306,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1379,Z5309,Z1379,Z1379⟩,⟨Z2217,Z6374,Z2217,Z2217⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7445 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39677 ok39677)
