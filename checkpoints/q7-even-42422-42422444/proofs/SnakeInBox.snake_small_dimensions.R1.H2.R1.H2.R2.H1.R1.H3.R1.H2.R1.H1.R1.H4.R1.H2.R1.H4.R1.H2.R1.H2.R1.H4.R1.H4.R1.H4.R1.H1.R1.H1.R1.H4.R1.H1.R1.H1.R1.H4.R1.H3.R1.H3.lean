import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s37139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 7969930269934786052116) (lf 57349)) (node (lf 12013838499) (lf 819738699897421848) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 8486367065097252634678) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859683) (lf 8855464099248444571744) (lf 1859683) (lf 1859683))) (node (node (lf 9740205143287027277830) (lf 3473785) (lf 7305793448880598712356) (lf 9740205143287027277830)) (node (lf 1417261) (lf 1008889887871205400) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 981896874993221690) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857723052202) (lf 1103489672657010736) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1812111379) (lf 1008905279020367879) (lf 999906881764573252) (lf 1812111379)) (node (lf 12148170915) (lf 8486421102795223040044) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 1026926274868330560) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7969687068957837836296) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 1080976069815566412) (lf 14563877013) (lf 14563877013)) (node (lf 69823350956091) (lf 1116991671688036404) (lf 69823350956091) (lf 69823350956091)) (node (lf 123159866671256) (lf 8855392030659290234956) (lf 123159866671256) (lf 123159866671256)) (node (lf 3293461) (lf 8781316788803793485836) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597573) (lf 3178841) (lf 7305703369191469744150) (lf 1597573)) (node (lf 99517413499043) (lf 1080947480969297944) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 918834387998048310) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603336999258325028) (lf 1103478674856214536) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887797105876965343236) (lf 9060401163) (lf 999900283486847014) (lf 9887797105876965343236)) (node (lf 792728653582860428) (lf 8412526040109193527340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 131948912230458) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574799) (lf 1103503967650562116) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 83418980840614172431630340) (lf 1035927978913873974) (lf 7674728344649111994430) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 9150593961442522431532) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237781) (lf 8855473088855513284672) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130777) (lf 7231916385199915925512) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269909) (lf 1035947767908483083) (lf 1269909) (lf 1269909)) (node (lf 1581121) (lf 9150539922645040398388) (lf 1581121) (lf 1581121)) (node (lf 999920078253867162) (lf 1080976069211586636) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326235) (lf 936849886958714892) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 8781532967083465801750) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1080947480969412632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893214411) (lf 8855446061760190873654) (lf 13893214411) (lf 13893214411)) (node (lf 15504007367) (lf 1103490769752735756) (lf 15504007367) (lf 15504007367))) (node (node (lf 1302673) (lf 1035911484024225803) (lf 936849888971980842) (lf 1302673)) (node (lf 11879702699) (lf 954857684640153644) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434569) (lf 1117018059967332410) (lf 62127843434569) (lf 62127843434569)) (node (lf 202317723467824) (lf 7305541231908302716936) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 30238650343447) (lf 125351036928011) (lf 8781623064364780814404) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 819754096684089396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 1008922871206674504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 8191210127429340741640) (lf 3227907) (lf 3227907))) (node (node (lf 1302683) (lf 1117019160485757030) (lf 1302683) (lf 1302683)) (node (lf 15235326147) (lf 8486511179185817124916) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701915) (lf 9150611997831264501844) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 7305604288900155785236) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3342703) (lf 828753601907441700) (lf 1105927)) (node (lf 1368201) (lf 954846692342661144) (lf 1368201) (lf 1368201)) (node (lf 1495237412451287052) (lf 1035933474257109050) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974503) (lf 1103478676735262756) (lf 1974503) (lf 1974503))) (node (node (lf 5435957261) (lf 1026915279751708683) (lf 7674737344151785357360) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 8855301941074556616748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556881) (lf 1116998268757803072) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 8191020976244990836744) (lf 2007267) (lf 2007267))) (node (node (lf 48929945346069) (lf 116557292929096) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526425) (lf 864790090273521716) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332377) (lf 1026943867054456904) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 8191327221019652587528) (lf 3178765) (lf 3178765))) (node (node (lf 1581209) (lf 6715425574329711493144) (lf 1581209) (lf 1581209)) (node (lf 97926681115943859833552900) (lf 954863182198292534) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 123153758814294) (lf 1843297) (lf 1843297)) (node (lf 3293509) (lf 891813891221798932) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548869) (lf 3244369) (lf 828752501456273430) (lf 548869)) (node (lf 15235080355) (lf 8486322012608304431128) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 918834384642572342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789635) (lf 9150666047623862812768) (lf 15369789635) (lf 15369789635))) (node (node (lf 684626317392527492) (lf 3219847) (lf 7969885242734605287460) (lf 684626317392527492)) (node (lf 3020251173) (lf 8855473066865280729112) (lf 3020251173) (lf 3020251173)) (node (lf 8707800064226900869260) (lf 1080976068271767610) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941733) (lf 1103512762401538096) (lf 1941733) (lf 1941733))) (node (node (lf 10134659219) (lf 1035926877187244043) (lf 972886383511928902) (lf 10134659219)) (node (lf 819754100241744018) (lf 8412670155297269645356) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1744981) (lf 8265123235300205346880) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 7305649318299359805448) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393353) (lf 1035944471588290644) (lf 12416393353) (lf 12416393353)) (node (lf 69823216705591) (lf 8043699249423435006004) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117015867454554264) (lf 1026932871938097228) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227927) (lf 7010501415318493364236) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3391835) (lf 882806692101259286) (lf 1204363)) (node (lf 15369347237) (lf 864774697110732824) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 8855392018564662329398) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676901) (lf 1103490769484300296) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 810731504870522904) (lf 7305793449980110340134) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 810742499382820908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 1026940568519524410) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332299202606) (lf 1103500669518282826) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12147957909) (lf 9060286522) (lf 8191246185913173721150) (lf 12147957909)) (node (lf 105015777091735) (lf 1116987274044571692) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 1116998269160849472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521802424) (lf 855785093397463048) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220749) (lf 1035951066443415563) (lf 1220749) (lf 1220749)) (node (lf 12953575609) (lf 1026919677798563892) (lf 12953575609) (lf 12953575609)) (node (lf 15101305051) (lf 1035944469373567060) (lf 15101305051) (lf 15101305051)) (node (lf 3309861) (lf 7969876222341210996748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 7969930271034297679894) (lf 4630683653)) (node (lf 12282290339) (lf 8043699234030272217112) (lf 12282290339) (lf 12282290339)) (node (lf 14698537163) (lf 8855464076158700388406) (lf 14698537163) (lf 14698537163)) (node (lf 15503777959) (lf 1103478675661520916) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433739) (lf 83572212875288) (lf 7969876238833885413418) (lf 1433739)) (node (lf 11745452199) (lf 1026915279751823404) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 126452293746746) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 8190984947447971807240) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517438318590189256710) (lf 136347495383051) (lf 7969930297422576746566) (lf 84023517438318590189256710)) (node (lf 136901614297269) (lf 954862082686664756) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348821) (lf 116556688949320) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 7969876220142187741192) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 6641602569237720039448) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 8855464075059188760628) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701855) (lf 1035944470984310868) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522869) (lf 7969732111551181389844) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3457393) (lf 7305676355290286866468) (lf 581639)) (node (lf 1515685) (lf 1035911484024733720) (lf 1515685) (lf 1515685)) (node (lf 130306155323595) (lf 112155286896698) (lf 130306155323595) (lf 130306155323595)) (node (lf 2040037) (lf 1103496268921569316) (lf 2040037) (lf 2040037))) (node (node (lf 9731940489) (lf 98959939239947) (lf 8191291214212866113584) (lf 9731940489)) (node (lf 16174686383) (lf 954857684640268332) (lf 16174686383) (lf 16174686383)) (node (lf 1008921229322190992) (lf 8265060184905422045248) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 6493929528659879837704) (lf 2023635) (lf 2023635))) (node (node (lf 1261056275853262856) (lf 123154362794056) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9150449853405433594008) (lf 8486367063997741006900) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 66526963769417) (lf 1035953265466703944) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 6051198665889813790732) (lf 3293453) (lf 3293453))) (node (node (lf 1843393) (lf 7527082313574408159256) (lf 1843393) (lf 1843393)) (node (lf 125908377247941) (lf 1026920777309962294) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520556818512) (lf 1080990361923141718) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227975) (lf 1071957876316946452) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 828753600967917590) (lf 286739)) (node (lf 55528894275619) (lf 83567716024344) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486173379) (lf 1008906378532159542) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504007331) (lf 1035953267077333092) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3408255) (lf 828759099599880230) (lf 352267)) (node (lf 3288702989) (lf 810742494819418156) (lf 3288702989) (lf 3288702989)) (node (lf 1695823) (lf 1008922871206674490) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 134704134553680) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 1116991671687872523) (lf 972888582535184458) (lf 12013723795)) (node (lf 101716973740181) (lf 1008900880974135340) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531272257522515988) (lf 981890280339488832) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 7231871349203642138632) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 123154362794070) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 8855355988668131672116) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558297154224275530) (lf 8412724216084984234060) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424537) (lf 828755799320117260) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3162463) (lf 999900282413105174) (lf 1597587)) (node (lf 99517413499013) (lf 9150449835259330035736) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039095364) (lf 1080963973643943990) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61029808365639) (lf 1103503963624030216) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7527046280383705464964) (lf 864774700399067160) (lf 7674737338654227218470) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 7822239236948668891180) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 119855223881786) (lf 14966972619) (lf 14966972619)) (node (lf 16175194287) (lf 5460866824533992112136) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925125) (lf 116553870163979) (lf 8191327250706466537534) (lf 12147925125)) (node (lf 100617327796375) (lf 7527091336166825705524) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 1008918473160097864) (lf 48934106587207) (lf 48934106587207)) (node (lf 16376496348) (lf 936849886690279432) (lf 16376496348) (lf 16376496348))) (node (node (lf 120956615032972) (lf 123154363039840) (lf 120956615032972) (lf 120956615032972)) (node (lf 1597507) (lf 98964502921268) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 8265123246295321624660) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 8191246158425383026700) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3359079) (lf 828753601236353050) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 8855355973274968883224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 1116992771602710582) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941383) (lf 1103496267847827476) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 819749699241558060) (lf 972878686393663536) (lf 1695879)) (node (lf 16040452263) (lf 94566456180780) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 918839882200711232) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919390896) (lf 6493920521460625080328) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 100615582834835) (lf 105562176667712) (lf 8781650087062056714310) (lf 100615582834835)) (node (lf 12416639129) (lf 1026919677798334516) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348809) (lf 131948912230472) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 7969885227341442498568) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 7527046284777389129752) (lf 14966579351) (lf 14966579351)) (node (lf 55530236715075) (lf 9150620987438333214772) (lf 55530236715075) (lf 55530236715075)) (node (lf 105785658228184424395685918) (lf 1026940568519524438) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391803) (lf 7674593213570546450452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3391859) (lf 882806693040783396) (lf 1630343)) (node (lf 1515657) (lf 8265123213309972791320) (lf 1515657) (lf 1515657)) (node (lf 112713566560397) (lf 123151745351738) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960171) (lf 1103478676869480486) (lf 16040960171) (lf 16040960171))) (node (node (lf 1187977) (lf 98960878764043) (lf 936853188446388286) (lf 1187977)) (node (lf 132504104607917) (lf 1026915279751938092) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653840) (lf 954868679890862144) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1728691) (lf 7305586267904576503816) (lf 1728691) (lf 1728691))) (node (node (lf 10268893321) (lf 126450682888203) (lf 10268893321) (lf 10268893321)) (node (lf 532539) (lf 918833285130944564) (lf 532539) (lf 532539)) (node (lf 103971162662587912732344344) (lf 1117019159478976584) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244303) (lf 828743704692031500) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880251703440) (lf 8264952076524132401176) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1026937276964839618) (lf 100064014319670) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123710025179345) (lf 8412724223781565628506) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457353) (lf 7305793440084505690132) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 7969741119849947774998) (lf 1106053)) (node (lf 10773348927598900822020) (lf 981868287690752024) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 126457663250566) (lf 100064014434358) (lf 126457663250566) (lf 126457663250566)) (node (lf 55531981545509) (lf 1103463281693196296) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1400971) (lf 83571943604235) (lf 891813892429758502) (lf 1400971)) (node (lf 130303739125901) (lf 7822230229749414133804) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 116556688949306) (lf 7449747535) (lf 7449747535)) (node (lf 15906480301) (lf 1103500668712976446) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 100064618414134) (lf 999917876880851032) (lf 1220629)) (node (lf 1098979476296319124) (lf 8265123224305089069100) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311307530437) (lf 1008911878103760960) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161176) (lf 7231889363602151653384) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590957989897410068490) (lf 131950455947350) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550622) (lf 8265096207105371308084) (lf 105565935550622) (lf 105565935550622)) (node (lf 12765570287405265141786) (lf 9150611993433217990732) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 7305703363693911605260) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3342687) (lf 8191210135125922136086) (lf 872488965)) (node (lf 1368103) (lf 83568655663128) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8486484158687564480566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 65427854647335) (lf 1103473177566429196) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 647199) (lf 83571944112152) (lf 8191291208715307974694) (lf 647199)) (node (lf 7449468971) (lf 819749698637578284) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 1117015860944044090) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 6272523563778688778248) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 119856096297018) (lf 8191246189211708604484) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 8412535051706494795828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641470487) (lf 1117004865827602504) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563509310) (lf 7231979435594699227144) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596059) (lf 1117018060974129252) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 8855419039062914973748) (lf 5570617411) (lf 5570617411)) (node (lf 1810645) (lf 9150593983432754987092) (lf 1810645) (lf 1810645)) (node (lf 3195179) (lf 7010438369321756573716) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 936849887898239002) (lf 11074183301)) (node (lf 12416589991) (lf 8412670144302153367576) (lf 12416589991) (lf 12416589991)) (node (lf 1495239061920104516) (lf 105558888153146) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175128805) (lf 1103490770423824406) (lf 16175128805) (lf 16175128805))) (node (node (lf 7600842271574581133446) (lf 94567328596012) (lf 7969849220534656024624) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 864785692227010604) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573325) (lf 1008911876090298432) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 7305577260705321746440) (lf 811059) (lf 811059))) (node (node (lf 819742003801809030) (lf 1116998269764829248) (lf 8191327260602071187536) (lf 819742003801809030)) (node (lf 136902151184565) (lf 98964502691892) (lf 136902151184565) (lf 136902151184565)) (node (lf 48934106505241) (lf 1026940568519524424) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 7969903241739952013320) (lf 3227913) (lf 3227913))) (node (node (lf 1843359) (lf 8486276976612030644248) (lf 1843359) (lf 1843359)) (node (lf 55531042086981) (lf 1116991672091082804) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160269373598) (lf 1026943867054456918) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178821) (lf 7674638249566820237332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 999900283352629284) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 8412724187497681911832) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306155323589) (lf 136347495497786) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040878251) (lf 1103496269055787046) (lf 16040878251) (lf 16040878251))) (node (node (lf 1712273) (lf 98965106901044) (lf 891820490707484740) (lf 1712273)) (node (lf 3691421747) (lf 7822338316140471222316) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 9150539929242110165056) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 828747002958528520) (lf 2007253) (lf 2007253))) (node (node (lf 119307280507017) (lf 112159246434380) (lf 119307280507017) (lf 119307280507017)) (node (lf 532525) (lf 1008905279020531764) (lf 532525) (lf 532525)) (node (lf 123709622493337) (lf 136347898544200) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178773) (lf 7453151215494289850380) (lf 3178773) (lf 3178773))) (node (node (lf 2886000675) (lf 9150395792063801491480) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 864791189785149494) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305049) (lf 1026940570264436826) (lf 15101305049) (lf 15101305049)) (node (lf 3244363) (lf 7674737328758622568468) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 8191291198819703324692) (lf 90117)) (node (lf 15235063971) (lf 819738700836945944) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 8855301946572114755638) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913040483) (lf 9150612004428334268512) (lf 6913040483) (lf 6913040483))) (node (node (lf 9731907717) (lf 3506553) (lf 7674728330355460833316) (lf 9731907717)) (node (lf 26941055131685) (lf 8486529178191163850776) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1008918473160097850) (lf 130305886822541) (lf 130305886822541)) (node (lf 129757540335786) (lf 1103490772168654896) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1812127763) (lf 1008905279020367883) (lf 1071964475802632260) (lf 1812127763)) (node (lf 12148170899) (lf 8855355984270085161004) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1080969471202082880) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094446217) (lf 116557292945492) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356211743) (lf 98964502806580) (lf 35738356211743) (lf 35738356211743)) (node (lf 1117015867454554264) (lf 9150539935839179931724) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326229) (lf 7305586270103599759372) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3277145) (lf 7674638250666331865110) (lf 1204359)) (node (lf 125906229436579) (lf 1116976278525132824) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852103) (lf 954863182332723254) (lf 48933703852103) (lf 48933703852103)) (node (lf 195719848296484) (lf 134702523547656) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 81000834017446539126980612) (lf 123154362793995) (lf 1071957877524906022) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 8486313016404165951532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731143) (lf 136347495612474) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 1103496271203270726) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147925139) (lf 1035927976698888203) (lf 7969876249829001691198) (lf 12147925139)) (node (lf 11437512784544503578662) (lf 8855473077860397006892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 1035933475868033088) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130745) (lf 7305703361494888349704) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269901) (lf 119856096591962) (lf 1269901) (lf 1269901)) (node (lf 4362592305) (lf 954862085505450036) (lf 4362592305) (lf 4362592305)) (node (lf 999920078253801626) (lf 981901273039814740) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178789) (lf 972878683977744396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 7453376400973216923670) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 1116976278525247512) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980291) (lf 9150593966940080570422) (lf 13758980291) (lf 13758980291)) (node (lf 16040911047) (lf 1103496267310956556) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433745) (lf 1080947482513244184) (lf 972878685991010346) (lf 1433745)) (node (lf 11879702695) (lf 94563771826220) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 125352782102586) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194349) (lf 7453115184498247565320) (lf 16175194349) (lf 16175194349))) (node (node (lf 47830836387863) (lf 126450682773515) (lf 7674755370644922777670) (lf 47830836387863)) (node (lf 106115288719541) (lf 864790088797077556) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151126) (lf 1035944469373550664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 7305793433487435923464) (lf 3260675) (lf 3260675))) (node (node (lf 1302679) (lf 1117019159478976523) (lf 1302679) (lf 1302679)) (node (lf 13624729795) (lf 8855446060660679245876) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701911) (lf 1026937271729553492) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 828752501322055700) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3375473) (lf 7305658340891777351716) (lf 73735)) (node (lf 12416589989) (lf 981868287690981400) (lf 12416589989) (lf 12416589989)) (node (lf 1495239061920055308) (lf 1080969471201902650) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2040039) (lf 134702523777060) (lf 2040039) (lf 2040039))) (node (node (lf 3288473609) (lf 1035922479140667403) (lf 7969885249331675054128) (lf 3288473609)) (node (lf 11216124835161333678096) (lf 9150449846254446313516) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178579089) (lf 105561572573248) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 8781316786604770230280) (lf 2007251) (lf 2007251))) (node (node (lf 48929945346057) (lf 116553870278667) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711688377) (lf 8043645206227906461748) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865737) (lf 1080987063388209224) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 8781623031379431981064) (lf 3195149) (lf 3195149))) (node (node (lf 1843353) (lf 810731499703140376) (lf 1843353) (lf 1843353)) (node (lf 117111747289283) (lf 100061329965110) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018385) (lf 1080989262411497558) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342661) (lf 936849887495585812) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 7305649325995941199894) (lf 155659)) (node (lf 12013887651) (lf 8855256894083166552088) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 954863182198407222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 1080987064327864416) (lf 15369789603) (lf 15369789603))) (node (node (lf 1138699) (lf 3416479) (lf 7969930278730879074340) (lf 1138699)) (node (lf 24741897609229) (lf 9150620972045170425880) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 1117004865827602490) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 134703329247300) (lf 1941709) (lf 1941709))) (node (node (lf 12013707411) (lf 1080962874132037643) (lf 999907981276201030) (lf 12013707411)) (node (lf 1482805) (lf 8486457131592242069548) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 8412697187890150195264) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 7674584199774221926408) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877001) (lf 1035944469373550603) (lf 14563877001) (lf 14563877001)) (node (lf 69823216705583) (lf 8265060178308352278580) (lf 69823216705583) (lf 69823216705583)) (node (lf 1794139) (lf 1080976068271849548) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7969732107153134878732) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3440987) (lf 891813891356016662) (lf 1335435)) (node (lf 12148056197) (lf 8265006119719660945432) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 9150539923744552026166) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1103492968507588616) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988677) (lf 810731505138958360) (lf 7674728331454972461094) (lf 11610988677)) (node (lf 1433647) (lf 819749694074175532) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 1035947767908483130) (lf 14966989007) (lf 14966989007)) (node (lf 13503584176538181550126) (lf 1103500669920936016) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14295441557) (lf 4832313355) (lf 7969903271426765963326) (lf 14295441557)) (node (lf 101717107859607) (lf 819754092120686644) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 954875276826345544) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 882806691161735176) (lf 2007277) (lf 2007277))) (node (node (lf 1810581) (lf 1080987064931844192) (lf 1810581) (lf 1810581)) (node (lf 12953575601) (lf 1035926877187522612) (lf 12953575601) (lf 12953575601)) (node (lf 14832853205) (lf 1080980466318360660) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 7453376395475658784780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 8191291199919214952470) (lf 9463472261)) (node (lf 12282355879) (lf 8265060162915189489688) (lf 12282355879) (lf 12282355879)) (node (lf 14698504387) (lf 1026920779055136822) (lf 14698504387) (lf 14698504387)) (node (lf 131407143526599) (lf 134702523645972) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695883) (lf 810742494416699399) (lf 882806693846089776) (lf 1695883)) (node (lf 12819226795) (lf 1035922479140782124) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 1117024657037197370) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177937) (lf 5534689829625983565832) (lf 16175177937) (lf 16175177937))) (node (node (lf 84023517546404981246148614) (lf 136348770959418) (lf 8191291226307494019142) (lf 84023517546404981246148614)) (node (lf 12953526455) (lf 98961818337332) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 119852807929928) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 8191237149027105013768) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 6715389545532692463640) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 9150611980239078457396) (lf 15235375299) (lf 15235375299)) (node (lf 69825364451415) (lf 9150666041026793046100) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359031) (lf 828753600833699860) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3482023) (lf 828759099465662500) (lf 1122439)) (node (lf 1351817) (lf 1080947480969527320) (lf 1351817) (lf 1351817)) (node (lf 114912724082829) (lf 116553870278714) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040049) (lf 1103500666968145956) (lf 2040049) (lf 2040049))) (node (node (lf 1187981) (lf 98965375107124) (lf 8781623053369664536624) (lf 1187981)) (node (lf 12953460909) (lf 94563771940908) (lf 12953460909) (lf 12953460909)) (node (lf 1080978823360118928) (lf 8412634137495366893632) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023603) (lf 828744803935240200) (lf 2023603) (lf 2023603))) (node (node (lf 1261056275853246472) (lf 125353386082376) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4228341787) (lf 8855301945472603127860) (lf 4228341787) (lf 4228341787)) (node (lf 53332287234073) (lf 1080989262411497544) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326221) (lf 6124985642184786214924) (lf 3326221) (lf 3326221))) (node (node (lf 15100747921) (lf 7822230218754297856024) (lf 15100747921) (lf 15100747921)) (node (lf 117111747289221) (lf 1035927976698921014) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 126452293746774) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260743) (lf 7305766418486741418004) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 7231871356900223533078) (lf 548883)) (node (lf 55528894341157) (lf 918817891968040984) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263053914246) (lf 1026920777310076982) (lf 113263053914246) (lf 113263053914246)) (node (lf 1859779) (lf 1080989263351119972) (lf 1859779) (lf 1859779))) (node (node (lf 614411) (lf 3441023) (lf 7305703377987562766374) (lf 614411)) (node (lf 97318390292645) (lf 7084360466799689891884) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1035944469373550650) (lf 5436465227) (lf 5436465227)) (node (lf 16175177901) (lf 134704671424600) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 1116991672963498036) (lf 972891881070067792) (lf 14161207443)) (node (lf 99517816152213) (lf 1026915279752052780) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544182333624451366932) (lf 8412724209487914467392) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130743) (lf 7305658325498614562824) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738740763) (lf 125353386082390) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 9150503893848021368884) (lf 106115691372703) (lf 106115691372703)) (node (lf 1558297154224275482) (lf 9150593979034708475980) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490073) (lf 7010528436916257636364) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597603) (lf 3211615) (lf 1071957876451164182) (lf 1597603)) (node (lf 125906229502117) (lf 864774699795087384) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460473106039095304) (lf 1116992771199778870) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 56631493189671) (lf 1103512759717183496) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 253969) (lf 83571943997464) (lf 7969885243834116915238) (lf 253969)) (node (lf 7449485359) (lf 819749695953223724) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1026943867054456890) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 5534653800828964536328) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 5771837451) (lf 8781623061066245931070) (lf 14295408773)) (node (lf 105015642742935) (lf 7822239241346715402292) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 1026932871938015304) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 972878683709308936) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302559) (lf 123154631475296) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 8265123228703135580212) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 8855419056655101018196) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 7969930265536739541004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 828755800259641370) (lf 10000375941)) (node (lf 12416508069) (lf 918817895323631640) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 105557948629050) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 1103472078725873686) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433759) (lf 819749699509993516) (lf 999900284157935664) (lf 1433759)) (node (lf 16040583343) (lf 864785691287486508) (lf 16040583343) (lf 16040583343)) (node (lf 101553901283135817486237712) (lf 954868679756546112) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 828743704423596040) (lf 974947) (lf 974947))) (node (node (lf 6715326495144419672198) (lf 1035933474257109003) (lf 8191291228506517274698) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 1035926877187293236) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 136347495612488) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 8191246156226359771144) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 7822194189957278826520) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 1035926878798266420) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195727) (lf 1035947767908483158) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 828759098391920660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3424627) (lf 891813892295540772) (lf 1122313)) (node (lf 828759099600830600) (lf 8412697165899917639704) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 121509793849485) (lf 125351037042746) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906660555) (lf 134702523793446) (lf 15906660555) (lf 15906660555))) (node (node (lf 11879456905) (lf 918833285130780683) (lf 972881985465417790) (lf 11879456905)) (node (lf 16174817457) (lf 1080958476085690412) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 8265096213702441074752) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 7674521149379438624776) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416393367) (lf 131950455947336) (lf 12416393367) (lf 12416393367)) (node (lf 483381) (lf 954862082686779444) (lf 483381) (lf 483381)) (node (lf 103972048137830297584173080) (lf 126452293746760) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3260687) (lf 7010429357724455305228) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 8412526029114077249560) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 864791188845625398) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101321433) (lf 8486511200076538052698) (lf 15101321433) (lf 15101321433)) (node (lf 3490121) (lf 7674728321559367811092) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 7305676347593705472022) (lf 1138821)) (node (lf 11611185315) (lf 1008889885857628184) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 7822338321638029361206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 195719848542276) (lf 1103464381204840456) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1663115) (lf 100064618266635) (lf 909828290939273254) (lf 1663115)) (node (lf 97318390243469) (lf 810742496698466348) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 123151745466426) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 1103490773510832196) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 100064886849590) (lf 1071975470918910040) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 8412697176895033917484) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307530389) (lf 8486529200181396406336) (lf 119311307530389) (lf 119311307530389)) (node (lf 25233924214) (lf 7305676339897124077576) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698143899) (lf 136348502523990) (lf 14698143899) (lf 14698143899)) (node (lf 105565935485086) (lf 8412670159695316156468) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610379350219) (lf 1026932873683042380) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 882806691430170636) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 7305793441184017317910) (lf 1409359877)) (node (lf 56628540137507) (lf 1008889885857742872) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175202411205714526218) (lf 8855419040162426601526) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13208400242012121219142) (lf 1103478675124649996) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81605370723245044590002182) (lf 83568655269899) (lf 828759099868315690) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 864785690750566444) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 123153758814266) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 6493884492663606050824) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 123151745236999) (lf 7969930296323065118788) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8486322028001467220020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 112158642372680) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7305766411889671651336) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 125352782102539) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 9150566944242804670516) (lf 13356277955) (lf 13356277955)) (node (lf 1810637) (lf 1008922873220038740) (lf 1810637) (lf 1810637)) (node (lf 3244331) (lf 7231799298206673846292) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3260783) (lf 999900282681540634) (lf 13221666949)) (node (lf 1450151) (lf 8486457120597125791768) (lf 1450151) (lf 1450151)) (node (lf 12248998395249496195084) (lf 981890277923356730) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16711999717) (lf 1103496267982045206) (lf 16711999717) (lf 16711999717))) (node (node (lf 1187857) (lf 94567060275244) (lf 7305793455477668479024) (lf 1187857)) (node (lf 62125695672337) (lf 8265006130714777223212) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595533) (lf 1026926274868215872) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 7453151213295266594824) (lf 679987) (lf 679987))) (node (node (lf 819742003734659206) (lf 112159246352456) (lf 8781623070961850581072) (lf 819742003734659206)) (node (lf 12416622745) (lf 864790089333997620) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882073) (lf 1080983764853276744) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 7969930263337716285448) (lf 3260681) (lf 3260681))) (node (node (lf 15100797081) (lf 8855211858086892765208) (lf 15100797081) (lf 15100797081)) (node (lf 55531042021381) (lf 864791188308705334) (lf 55531042021381) (lf 55531042021381)) (node (lf 1008928926708908190) (lf 1035951066443415638) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195205) (lf 7969786154746709934100) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 1071957877390688292) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 8486511163792654336024) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 8456306746) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040681643) (lf 1103500667102363686) (lf 16040681643) (lf 16040681643))) (node (node (lf 14027202705) (lf 98961818288139) (lf 909834889216999492) (lf 14027202705)) (node (lf 3557187619) (lf 918828887755554860) (lf 3557187619) (lf 3557187619)) (node (lf 5839151171) (lf 954868682575216704) (lf 5839151171) (lf 5839151171)) (node (lf 2007221) (lf 7231817306008113594376) (lf 2007221) (lf 2007221))) (node (node (lf 119309428007063) (lf 1008918475777507404) (lf 119309428007063) (lf 119309428007063)) (node (lf 434221) (lf 1026919677798449204) (lf 434221) (lf 434221)) (node (lf 136903762026649) (lf 954875276960628812) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195157) (lf 7674512144379207122956) (lf 3195157) (lf 3195157))) (node (node (lf 3422871587) (lf 810731504266543128) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276964839556) (lf 8043645207327418089526) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15101305041) (lf 1035947769519194202) (lf 15101305041) (lf 15101305041)) (node (lf 3342667) (lf 7969885233938512265236) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 8191327227616722354196) (lf 155653)) (node (lf 11476983971) (lf 8264961083723387158552) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 9150449851752004452406) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913024067) (lf 1026943868799320160) (lf 6913024067) (lf 6913024067))) (node (node (lf 10268778629) (lf 3539321) (lf 7969876235535350530084) (lf 10268778629)) (node (lf 3288703019) (lf 8855464059666025971736) (lf 3288703019) (lf 3288703019)) (node (lf 8707854109071898132676) (lf 1026932871938015290) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857051963562) (lf 1103496269726875696) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3422740499) (lf 1008905281906409524) (lf 909835988728627270) (lf 3422740499)) (node (lf 12282388643) (lf 954857684774584364) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1116998268757917760) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 828752500516749320) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 116554004594699) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823350956087) (lf 7822338320538517733428) (lf 69823350956087) (lf 69823350956087)) (node (lf 136354006204568) (lf 954875279644983372) (lf 136354006204568) (lf 136354006204568)) (node (lf 3162391) (lf 7674521151578461880332) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3342681) (lf 7969786155846221561878) (lf 1335431)) (node (lf 12148121765) (lf 83571339903000) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 8265096208204882935862) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789637) (lf 1103486371437723656) (lf 15369789637) (lf 15369789637))) (node (node (lf 11611021453) (lf 125353386082315) (lf 7305766428382346068006) (lf 11611021453)) (node (lf 1062946280693907596) (lf 8855247897879028072492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 8456421434) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143398363182) (lf 1103500669249847366) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408787) (lf 1080963975187660854) (lf 7674737351848366751806) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 1035922480751755308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 9150666030031676768320) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775325369) (lf 7674638242969750470664) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1810587) (lf 1026943869403299936) (lf 1810587) (lf 1810587)) (node (lf 175926223028272) (lf 981883680853770292) (lf 175926223028272) (lf 175926223028272)) (node (lf 990912328639266970) (lf 1008922871206690900) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195173) (lf 7305793435686459179020) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 7674737329858134196246) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 83571340017688) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698520779) (lf 1008906380545622070) (lf 14698520779) (lf 14698520779)) (node (lf 16040911015) (lf 1103500665357533196) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695889) (lf 1116976279532273688) (lf 999900283755282474) (lf 1695889)) (node (lf 12819243183) (lf 981879282807029804) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 1080990361923141690) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107185) (lf 7674476113383164837896) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47832447000599) (lf 131948912001035) (lf 7969903275824812474438) (lf 47832447000599)) (node (lf 12416639157) (lf 98960878813236) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038389123694614) (lf 1080980466318344264) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293443) (lf 7453367386077380771848) (lf 3293443) (lf 3293443))) (node (node (lf 1564831) (lf 126452293746699) (lf 1564831) (lf 1564831)) (node (lf 14161600707) (lf 9150593965840568942644) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001951) (lf 8855473099850629562452) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309873) (lf 7305649324896429572116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3408241) (lf 828755800930730020) (lf 188423)) (node (lf 1450149) (lf 1008889885857857560) (lf 1450149) (lf 1450149)) (node (lf 114912724082885) (lf 1116998268757737530) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712081637) (lf 1103489671851704356) (lf 16712081637) (lf 16712081637))) (node (node (lf 5435957257) (lf 1116987274648551468) (lf 8191246178216592326704) (lf 5435957257)) (node (lf 11216124835161333661712) (lf 864785694911365164) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132506252353681) (lf 7822338327135587500096) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 6051207670890045292552) (lf 2007219) (lf 2007219))) (node (node (lf 48929945329673) (lf 116557561364552) (lf 48929945329673) (lf 48929945329673)) (node (lf 136902151184537) (lf 8265006135112823734324) (lf 136902151184537) (lf 136902151184537)) (node (lf 48933972287513) (lf 1117015860944044104) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301))) (node (node (lf 1581201) (lf 7084360455804573614104) (lf 1581201) (lf 1581201)) (node (lf 125907840311491) (lf 981884780365168694) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315920) (lf 1117018059967332438) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162439) (lf 972878684514615316) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 7674584207470803320854) (lf 286731)) (node (lf 15235113123) (lf 819738703521300504) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 100061330079798) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892579) (lf 1117015861346893920) (lf 1892579) (lf 1892579))) (node (node (lf 106507) (lf 3359103) (lf 8191291207615796346916) (lf 106507)) (node (lf 3288703013) (lf 1035911485635477528) (lf 3288703013) (lf 3288703013)) (node (lf 8707854107422429315212) (lf 112158642372666) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 134703463465030) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 1080962875944468532) (lf 1071965575314260038) (lf 14161191059)) (node (lf 3557072917) (lf 9150539918246993887276) (lf 3557072917) (lf 3557072917)) (node (lf 48933972254741) (lf 8486484164185122619456) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 7969732104954111623176) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139161) (lf 1117009264881107028) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705567) (lf 8412634130898297126964) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909840411) (lf 112158642454604) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 828753600296828940) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3473755) (lf 936849887629803542) (lf 1597579)) (node (lf 15369412773) (lf 8486367048604578218008) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 954863185017077814) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074083391570215076) (lf 1103496267042521096) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13758472325) (lf 819738704125280280) (lf 7969876236634862157862) (lf 13758472325)) (node (lf 3288719403) (lf 7084369473998944649260) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1080983764853276730) (lf 16040730831) (lf 16040730831)) (node (lf 16175194343) (lf 1103503968992739416) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190661) (lf 9328721978) (lf 7969930293024530235454) (lf 99516071190661)) (node (lf 105015642841255) (lf 7084369478396991160372) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 112155958018120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 891813890416492552) (lf 2007261) (lf 2007261))) (node (node (lf 1810573) (lf 1117015861950873696) (lf 1810573) (lf 1810573)) (node (lf 12953526449) (lf 1080962874132316212) (lf 12953526449) (lf 12953526449)) (node (lf 14832853197) (lf 1117009263874195540) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 7674737324360576057356) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 8781623039076013375510) (lf 10000343173)) (node (lf 15503581351) (lf 8412634115505134338072) (lf 15503581351) (lf 15503581351)) (node (lf 8043708269824413548682) (lf 8855473083357955145782) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143526567) (lf 1103489670777962516) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 810742494416699403) (lf 891813893100847152) (lf 1302663)) (node (lf 16040452267) (lf 1080958476085575724) (lf 16040452267) (lf 16040452267)) (node (lf 62127843385361) (lf 131949851967546) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057660081) (lf 6051198663690790535176) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517546408279848181766) (lf 8456192011) (lf 8781587036667273412678) (lf 84023517546408279848181766)) (node (lf 106115288719513) (lf 981883680853540916) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426882133) (lf 123151745466440) (lf 66526426882133) (lf 66526426882133)) (node (lf 3482023) (lf 7453376393276635529224) (lf 3482023) (lf 3482023))) (node (node (lf 14966579355) (lf 774702702684110872) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 1026919679543509044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658228184424664186958) (lf 1117009264277127252) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3424567) (lf 7231871355800711905300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3506545) (lf 7010555471708161441828) (lf 1237127)) (node (lf 1515697) (lf 1116976278525362200) (lf 1515697) (lf 1515697)) (node (lf 121509793849541) (lf 5771952186) (lf 121509793849541) (lf 121509793849541)) (node (lf 136355549855972) (lf 1103503965503078436) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 11879456909) (lf 864790088797028363) (lf 882809992917844030) (lf 11879456909)) (node (lf 11879686289) (lf 981879282807144492) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906966672) (lf 8855355995265201438784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859795) (lf 7010438362724686807048) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 125353654517832) (lf 10268893333) (lf 10268893333)) (node (lf 34638576050203) (lf 9150449850652492824628) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769369) (lf 1117018059967332424) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 6272559594774731063308) (lf 3162383) (lf 3162383))) (node (node (lf 15101075609) (lf 810731501582188568) (lf 15101075609) (lf 15101075609)) (node (lf 125907840311429) (lf 1080963973643714614) (lf 125907840311429) (lf 125907840311429)) (node (lf 193520556769360) (lf 131949851967574) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293511) (lf 7674701299961603538964) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 7305658333195195957270) (lf 548899)) (node (lf 10773132750418740527108) (lf 954846689523875864) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035941177349128326) (lf 1035927976699035702) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859747) (lf 1080990362862747750) (lf 1859747) (lf 1859747))) (node (node (lf 1155211) (lf 3473791) (lf 855785095410728998) (lf 1155211)) (node (lf 97318390292621) (lf 810742495758942252) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1080980466318344250) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 134705074077790) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 98964502642699) (lf 999913478834339920) (lf 12013756563)) (node (lf 101716973625493) (lf 1080958476085805100) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531270608053633044) (lf 8486511185782886891584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 7674593206973476683784) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404224882845061103626) (lf 126452897726550) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 864796144030826654) (lf 918833288486420532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1558297154224209946) (lf 8486529206778466173004) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522841) (lf 828759097855049740) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 7305766419586253045782) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 918817891968155672) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101460473106039078920) (lf 100064014549046) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 65428391780423) (lf 1103463281961631756) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 253963) (lf 918817895927611416) (lf 8191246172719034187814) (lf 253963)) (node (lf 3154468903) (lf 8043600165833586163756) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 1035951066443415610) (lf 14966972615) (lf 14966972615)) (node (lf 16040911023) (lf 6051162634893771505672) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295670933) (lf 9328836666) (lf 7674737355146901635140) (lf 14295670933)) (node (lf 135802505322647) (lf 819754093999734836) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775720983) (lf 1035940071326974024) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640414) (lf 999900281473581064) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2080595991) (lf 1035953267681312868) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 8412697181293080428596) (lf 5033730115) (lf 5033730115)) (node (lf 1843421) (lf 981901275455766612) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 8191327223218675843084) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 891813891624452122) (lf 11074117765)) (node (lf 11208532105) (lf 954846689658306584) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 918839882200645690) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 134702523662358) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 94561892663303) (lf 1071957878195994672) (lf 1695903)) (node (lf 8781505959783715651750) (lf 7527136367765052981292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298487312) (lf 105558888218688) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974931) (lf 7010429355525432049672) (lf 974931) (lf 974931))) (node (node (lf 711652314142883974) (lf 1080969471201902599) (lf 8781587038866296668234) (lf 711652314142883974)) (node (lf 136901614297241) (lf 1080962874132086836) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287348761) (lf 8456421448) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 8781541966586139164680) (lf 3178761) (lf 3178761))) (node (node (lf 1302681) (lf 774702704563159064) (lf 1302681) (lf 1302681)) (node (lf 55530505183301) (lf 9150666023434607001652) (lf 55530505183301) (lf 55530505183301)) (node (lf 123160269373646) (lf 1080983764853276758) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522881) (lf 7231916391796985692180) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852209157) (lf 3506547) (lf 936849888569327652) (lf 40133852209157)) (node (lf 1400875) (lf 8486484142194890063896) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 126450682888250) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906463915) (lf 1103489671985922086) (lf 15906463915) (lf 15906463915))) (node (node (lf 14026940553) (lf 954862082686615563) (lf 999903583229689918) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 1116987273641525292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839167571) (lf 8486457142587358347328) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 7969669054559328321544) (lf 2040053) (lf 2040053))) (node (node (lf 14563877015) (lf 136348502523976) (lf 14563877015) (lf 14563877015)) (node (lf 483373) (lf 98961818452020) (lf 483373) (lf 483373)) (node (lf 103972048137830297584074776) (lf 1117024657037197384) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293455) (lf 7231790286609372577804) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 8486313005409049673752) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 7527136373262611120182) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101321425) (lf 8855446081551400173658) (lf 15101321425) (lf 15101321425)) (node (lf 3162443) (lf 7969876226739257507860) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 8191120063133374562326) (lf 1204357)) (node (lf 12148056227) (lf 1026904284635545624) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 8043699250522946633782) (lf 44535120453701) (lf 44535120453701)) (node (lf 195719848542244) (lf 1103472077786349576) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1155085) (lf 9060286475) (lf 936849888703545382) (lf 1155085)) (node (lf 130304007577741) (lf 8043591158634331406380) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 125351037157434) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 1103496271069052996) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182836929063844724740) (lf 1008906381149601846) (lf 1071978769453793374) (lf 10182836929063844724740)) (node (lf 1098979476296204436) (lf 8855419034664868462636) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 117112149942421) (lf 8855464081656258527296) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 828759097586614280) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698111123) (lf 8456421387) (lf 14698111123) (lf 14698111123)) (node (lf 864796144030826654) (lf 8486457135990288580660) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245001371) (lf 1035940072937799756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 891813890684928012) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 7674728322658879438870) (lf 2483101701)) (node (lf 56628540203047) (lf 1026904284635660312) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500821782538) (lf 8412724203990356328502) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13208400242012121219110) (lf 134702523580428) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187979) (lf 1008889888475185176) (lf 7010555475006696325162) (lf 1187979)) (node (lf 7449468967) (lf 94562832302124) (lf 7449468967) (lf 7449468967)) (node (lf 44535523156041) (lf 1035953265466703930) (lf 44535523156041) (lf 44535523156041)) (node (lf 202317723713616) (lf 828739306377019400) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 30238247673875) (lf 123151745237003) (lf 8191291225207982391364) (lf 30238247673875)) (node (lf 9076626847213796245654) (lf 8855256909476329340980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907479) (lf 116554004594760) (lf 65427317907479) (lf 65427317907479)) (node (lf 3187075) (lf 7674701293364533772296) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 1080990363466727526) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 981883683269722164) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 8486529211176512684116) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 7305586274501646270484) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 7969849208440028119066) (lf 13221798021)) (node (lf 12416508041) (lf 8855392002071987912728) (lf 12416508041) (lf 12416508041)) (node (lf 12248998395249496195084) (lf 1008911876090232890) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1892581) (lf 1103500666028621846) (lf 1892581) (lf 1892581))) (node (node (lf 1140957193) (lf 94567060389932) (lf 7674728336952530599984) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 8412580083304722071596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353743) (lf 1035933474257174592) (lf 132506252353743) (lf 132506252353743)) (node (lf 1666396739890462770) (lf 7674512142180183867400) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1253401) (lf 112159514787912) (lf 8781650096957661364312) (lf 1253401)) (node (lf 16711622837) (lf 7527136372163099492404) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 1117012562409111624) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 8191291192222633558024) (lf 3293449) (lf 3293449))) (node (node (lf 15101075615) (lf 9150359763266782461976) (lf 15101075615) (lf 15101075615)) (node (lf 97926090784102505085681668) (lf 100060390441014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123160269275294) (lf 1080987063388209238) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227973) (lf 855785094202769428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 7305766427282834440228) (lf 9740205138888510980100)) (node (lf 11611234467) (lf 8855446045267516456984) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 954875276826345530) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857723248842) (lf 1103512761730449446) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1204243) (lf 981883680853491723) (lf 936856486981271620) (lf 1204243)) (node (lf 3959873587) (lf 8043699245025388494892) (lf 3959873587) (lf 3959873587)) (node (lf 5839151123) (lf 981890277923536960) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 7305604282303086018568) (lf 2023543) (lf 2023543))) (node (node (lf 10268876937) (lf 1035940073541779532) (lf 10268876937) (lf 10268876937)) (node (lf 1564735) (lf 1035926877187407924) (lf 1564735) (lf 1564735)) (node (lf 136904298930329) (lf 8265096220299510841420) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227925) (lf 7969660049559096819724) (lf 3227925) (lf 3227925))) (node (node (lf 6644097059) (lf 819738698957897752) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 15101272273) (lf 1080983765792981082) (lf 15101272273) (lf 15101272273)) (node (lf 3391821) (lf 8191246162823429537812) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 7305604289999667413014) (lf 286725)) (node (lf 12013854883) (lf 8412535036313332006936) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 864791192469504054) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 1035951068054077536) (lf 1876195) (lf 1876195))) (node (node (lf 10268844169) (lf 3187075) (lf 7674737337554715590692) (lf 10268844169)) (node (lf 26941055131661) (lf 1026904286380720152) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 1035940071326974010) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974509) (lf 1103500667773452336) (lf 1974509) (lf 1974509))) (node (node (lf 5570224147) (lf 1026919677798285323) (lf 936857586492899398) (lf 5570224147)) (node (lf 12282388627) (lf 8265096202707324796972) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 105561572687936) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 7231862342004387381256) (lf 8523800679) (lf 8523800679))) (node (node (lf 119309428007061) (lf 1008922873824018516) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576148527) (lf 918833285802065972) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354476007576) (lf 981896874993303628) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211543) (lf 7969669056758351577100) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3359067) (lf 855785094336987158) (lf 1597575)) (node (lf 11611185285) (lf 7822284261949826400280) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 8486457137089800208438) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 1103489669972656136) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758505101) (lf 774702707851493400) (lf 7969849215037097885734) (lf 13758505101)) (node (lf 1062944631225090188) (lf 9150395803058917769260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 1008926169741606970) (lf 14027448523) (lf 14027448523)) (node (lf 13503584177088541343790) (lf 1103503967784779846) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 117110136283283) (lf 105557411708939) (lf 7969885257028256448574) (lf 117110136283283)) (node (lf 105015777091751) (lf 1080958477025542188) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 1080969472141819968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16711884985) (lf 7969786148149640167432) (lf 16711884985) (lf 16711884985))) (node (node (lf 10403094669) (lf 1035951068658057312) (lf 10403094669) (lf 10403094669)) (node (lf 106115691389105) (lf 1008905279020646452) (lf 106115691389105) (lf 106115691389105)) (node (lf 999919527894007962) (lf 1026937269984608340) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227941) (lf 7674728317161321299980) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3375461) (lf 7969885235038023893014) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 7822338305145354944536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198019) (lf 8486529194683838267446) (lf 13893198019) (lf 13893198019)) (node (lf 16577781959) (lf 1103472078591655956) (lf 16577781959) (lf 16577781959))) (node (node (lf 1302667) (lf 83571944439832) (lf 7969849217236121141290) (lf 1302667)) (node (lf 16040468655) (lf 1008900880973905964) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 1117019159478976570) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194321) (lf 7969624018563054534664) (lf 16175194321) (lf 16175194321))) (node (node (lf 84022336846697872777953286) (lf 131950724382778) (lf 8191264204709729747014) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 918833285130829876) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777753) (lf 1117009263874179144) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 7674728314962298044424) (lf 3318163) (lf 3318163))) (node (node (lf 1826975) (lf 1117024658043895920) (lf 1826975) (lf 1826975)) (node (lf 15235342531) (lf 1008905281033994292) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701903) (lf 9150621005030519259220) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391797) (lf 7674584206371291693076) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3441009) (lf 7010528450110397169700) (lf 319495)) (node (lf 12416491657) (lf 1026904284635775000) (lf 12416491657) (lf 12416491657)) (node (lf 121510062301387) (lf 105561572507706) (lf 121510062301387) (lf 121510062301387)) (node (lf 1974501) (lf 1103490771363348516) (lf 1974501) (lf 1974501))) (node (node (lf 5436219409) (lf 819754091852234763) (lf 7969930285327948841008) (lf 5436219409)) (node (lf 11879702701) (lf 918828887084433452) (lf 11879702701) (lf 11879702701)) (node (lf 1080987069898670284) (lf 918839882871832640) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023651) (lf 6124994647185017716744) (lf 2023651) (lf 2023651))) (node (node (lf 1261056275853262868) (lf 9060401224) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 16711622809) (lf 8412580087702768582708) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865689) (lf 123153758814280) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260685) (lf 5682263784414951669772) (lf 3260685) (lf 3260685))) (node (node (lf 1843345) (lf 810731500642664472) (lf 1843345) (lf 1843345)) (node (lf 125908377182403) (lf 1008906378532044854) (lf 125908377182403) (lf 125908377182403)) (node (lf 193520556818520) (lf 125352782102614) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211591) (lf 999900282278887444) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 7969732112650693017622) (lf 548875)) (node (lf 1351717) (lf 864774695634288664) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 981884780365283382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007363) (lf 8855473108646722584676) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 3383707) (lf 828755801064947750) (lf 221195)) (node (lf 26941055082509) (lf 6715425585324827770924) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 116554004594746) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 134703731900490) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 1116991672695062580) (lf 936859785516154954) (lf 10403111059)) (node (lf 1387137825643986964) (lf 981879282807259180) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522516036) (lf 8855419045659984740416) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986667575) (lf 828753600028393480) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822186296669536392) (lf 119855827861590) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823216672815) (lf 8486421107193269551156) (lf 69823216672815) (lf 69823216672815)) (node (lf 50033349713947) (lf 8265123241897275113548) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 7305658327697637818380) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3490139) (lf 972878684648833046) (lf 1335443)) (node (lf 15369281669) (lf 8855301930079440338968) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 1026920777310191670) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 1103500665089097736) (lf 1892455) (lf 1892455))) (node (node (lf 13758734477) (lf 83572212318232) (lf 7453376409769309945894) (lf 13758734477)) (node (lf 3288719399) (lf 819749695013699628) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1117012562409111610) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 1103512765085892696) (lf 16175194319) (lf 16175194319))) (node (node (lf 117110136316053) (lf 112155286781963) (lf 8781587032269226901566) (lf 117110136316053)) (node (lf 105015642841239) (lf 819754093060210740) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834291348) (lf 981896874993221704) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 909828288926007304) (lf 1941725) (lf 1941725))) (node (node (lf 14832279693) (lf 1117015860944044043) (lf 14832279693) (lf 14832279693)) (node (lf 106115624272048) (lf 1116991671688151092) (lf 106115624272048) (lf 106115624272048)) (node (lf 1810651) (lf 116556688965716) (lf 1810651) (lf 1810651)) (node (lf 3227943) (lf 7969885229540465754124) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3506533) (lf 8781650060673777647638) (lf 11074084997)) (node (lf 15503646887) (lf 8486421091800106762264) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 1035927978309894198) (lf 1679437) (lf 1679437)) (node (lf 127008828350631) (lf 1103490770289606676) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 810742500255236140) (lf 936849889374634032) (lf 1433735)) (node (lf 12819226791) (lf 1116987273641410604) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192721) (lf 136347898544186) (lf 62128917192721) (lf 62128917192721)) (node (lf 16174948529) (lf 6124985639985762959368) (lf 16174948529) (lf 16174948529))) (node (node (lf 84023517546408279781031942) (lf 105562176553024) (lf 8191327255104513048646) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 1008905279020417076) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603545) (lf 125351037157448) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 7674737322161552801800) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 7084324427007554584600) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 8855473082258443518004) (lf 1613893) (lf 1613893)) (node (lf 105784551419033653416149022) (lf 1008926169741606998) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 7305658332095684329492) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1368199) (lf 3359091) (lf 855785095276511268) (lf 1368199)) (node (lf 1450121) (lf 83571340132376) (lf 1450121) (lf 1450121)) (node (lf 130305886871749) (lf 119852807815226) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960203) (lf 1103512761596231716) (lf 16040960203) (lf 16040960203))) (node (node (lf 14026940557) (lf 98965106786356) (lf 891817192172601406) (lf 14026940557)) (node (lf 16174686381) (lf 1008900880974020652) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898670224) (lf 918839885556187200) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859763) (lf 7231799291609604079624) (lf 1859763) (lf 1859763))) (node (node (lf 84122774184073) (lf 126452897726536) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834533905444192282) (lf 864790092957876276) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426767385) (lf 125352782102600) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211535) (lf 6493920523659648335884) (lf 3211535) (lf 3211535))) (node (node (lf 15101075601) (lf 8043591147639215128600) (lf 15101075601) (lf 15101075601)) (node (lf 125908377182341) (lf 1116992771199549494) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212113) (lf 136347898544214) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342663) (lf 7969849205141493235732) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 7674593214670058078230) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 83568655548440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126457193447558) (lf 1116992771199664182) (lf 126457193447558) (lf 126457193447558)) (node (lf 1876069) (lf 1103458883646619656) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 3506559) (lf 882806693175001126) (lf 1269899)) (node (lf 95119232770189) (lf 7527082324569524437036) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1117009263874179130) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 134706147819630) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 100064886734902) (lf 1071971072872398928) (lf 14161240211)) (node (lf 1098979476296319140) (lf 94566456410156) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531272257522401300) (lf 9150593972437638709312) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2039929) (lf 7969741112153366380552) (lf 2039929) (lf 2039929))) (node (node (lf 10404368998033136959498) (lf 126450683002891) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105565935550638) (lf 954862082821095476) (lf 105565935550638) (lf 105565935550638)) (node (lf 1558295504352788506) (lf 8855464088253328293964) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 7010555458514021908492) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3318163) (lf 7969849206241004863510) (lf 1089541)) (node (lf 8412526040113556504708) (lf 954846689523990552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 8265123229802647207990) (lf 1663051) (lf 1663051)) (node (lf 61029808136231) (lf 1103472078054785036) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 954846692946640920) (lf 7969930279830390702118) (lf 385055)) (node (lf 4228243499) (lf 9150404810258172526636) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1080987063388209210) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317645164718) (lf 6124949611188743929864) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117110136283269) (lf 119852807700491) (lf 7969885260326791331908) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 8264961099116549947444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 1080976068271767624) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640382) (lf 1071957875511640072) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112411) (lf 1035953265466703883) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 8486484157588052852788) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 8412724220483030745172) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 828744804740546580) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 909828290133966874) (lf 13221601413)) (node (lf 1368229) (lf 8265096191712208519192) (lf 1368229) (lf 1368229)) (node (lf 44535388872717) (lf 954868679756480570) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 1103489670912180246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 94561892663307) (lf 7305766433879904206896) (lf 1695919)) (node (lf 1450033) (lf 7822284272944942678060) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 981890277923422272) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 7231790284410349322248) (lf 811091) (lf 811091))) (node (node (lf 819738705199775878) (lf 1080969471201902603) (lf 8191327257303536304202) (lf 819738705199775878)) (node (lf 12953526453) (lf 1116991671687921716) (lf 12953526453) (lf 12953526453)) (node (lf 66526426882121) (lf 1008926169741606984) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 7674755336560062316552) (lf 3211529) (lf 3211529))) (node (node (lf 1581215) (lf 8264916047727113371672) (lf 1581215) (lf 1581215)) (node (lf 55531042054213) (lf 1080962875072053300) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708908190) (lf 1117012562409111638) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3547567) (lf 7305703368091958116372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 972878685588357156) (lf 40133852274697)) (node (lf 10994466657705893576714) (lf 981868290106933272) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301381) (lf 131948912115770) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040878283) (lf 1103490771497566246) (lf 16040878283) (lf 16040878283))) (node (node (lf 1450129) (lf 98961818288135) (lf 1071961177267748926) (lf 1450129)) (node (lf 1466419) (lf 94566456295468) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 8855392024062220468288) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 8191029983444245594120) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462601) (lf 9060728904) (lf 101715094462601) (lf 101715094462601)) (node (lf 532533) (lf 981883680853655604) (lf 532533) (lf 532533)) (node (lf 136904298930389) (lf 131949851967560) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 7305577262904345001996) (lf 3326223) (lf 3326223))) (node (node (lf 2885984291) (lf 8855247886883911794712) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 7822284278442500816950) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709890961617) (lf 9150593986731289870426) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195211) (lf 7453376399873705295892) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 828759098526138390) (lf 1335429)) (node (lf 15369281699) (lf 1035911484024504344) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964805) (lf 8855355989767643299894) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603336999258325028) (lf 1103473177297993736) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887652990688889487364) (lf 112159246352395) (lf 972878685722574886) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 8264952087519248678956) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 126450683002938) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897071) (lf 1103500669115629636) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981044251920580612) (lf 1026920777309929483) (lf 7305793463174249873470) (lf 10182981044251920580612)) (node (lf 1499191) (lf 8855446056262632734764) (lf 1499191) (lf 1499191)) (node (lf 121510599237829) (lf 1026926276613275712) (lf 121510599237829) (lf 121510599237829)) (node (lf 25233924184) (lf 7010555456314998652936) (lf 25233924184) (lf 25233924184))) (node (node (lf 981871590588432522) (lf 1008926172627337306) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015575691422) (lf 8855392017465150701620) (lf 105015575691422) (lf 105015575691422)) (node (lf 999920078253867210) (lf 9150666036628746534988) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293467) (lf 909828289194442764) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 7969876227838769135638) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 1035911484024619032) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175256455500754599946) (lf 8486511180285328752694) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13208400242012120989734) (lf 1103489670241091596) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1187975) (lf 1035911486239457304) (lf 891813892698193962) (lf 1187975)) (node (lf 7449600047) (lf 918828887084318764) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412361) (lf 1080989262411497530) (lf 53331750412361) (lf 53331750412361)) (node (lf 202317723713584) (lf 7231754255613330292744) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47830433718291) (lf 123154631229498) (lf 8191327254005001420868) (lf 47830433718291)) (node (lf 9076653869361651826838) (lf 9150404814656219037748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 981901273039798344) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 7969849198544423469064) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 1080990361923141643) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 8412724202890844700724) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034775) (lf 8855464092651374805076) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 7674521155976508391444) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 7969885237237047148570) (lf 7231862348606289805445)) (node (lf 1515687) (lf 9150539907251877609496) (lf 1515687) (lf 1515687)) (node (lf 1495239061920104460) (lf 1026926274868150330) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712081639) (lf 1103473179177041956) (lf 16712081639) (lf 16712081639))) (node (node (lf 3288473613) (lf 94567328825388) (lf 7969876242132420296752) (lf 3288473613)) (node (lf 11216124835161333678124) (lf 8486367059599694495788) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132506252353741) (lf 1080969471201968192) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 7969660047360073564168) (lf 2023669) (lf 2023669))) (node (node (lf 13745439023113) (lf 116553870278663) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614280857) (lf 7822284277342989189172) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526963769429) (lf 119855223881800) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 8781587002582412951560) (lf 3326217) (lf 3326217))) (node (node (lf 1253521) (lf 774702707247513624) (lf 1253521) (lf 1253521)) (node (lf 97926681079912863791333380) (lf 918834384642457654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610177917086) (lf 1117015860944044118) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260741) (lf 882806691967041556) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 7969849213937586257956) (lf 9740205143286557491204)) (node (lf 783720904639398026) (lf 9150593950447406153752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 112155958018106) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723248810) (lf 134702523875376) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1543675923) (lf 981883684142137396) (lf 972885284000301124) (lf 1543675923)) (node (lf 12282405043) (lf 8412634126500250615852) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 1008911876090413120) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 7674539163777948139528) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 1035940071326973963) (lf 12416393365) (lf 12416393365)) (node (lf 35738356244535) (lf 1080962874132201524) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354476007636) (lf 8486457149184428113996) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277077) (lf 8191020978444014092300) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 7084369463003828371480) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 8412580088802280210486) (lf 47833655337027) (lf 47833655337027)) (node (lf 1013431976714764496) (lf 1117012562812010586) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440973) (lf 7674755343157132083220) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p37139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5e44387968f67005c93587b2a593025c0e692bca58f00c400e83f6a58b070c06c47b98f7209e23dfc051230d02ee05d86bb0f7d09060338240811301ac04447738ee602ea961c04b258303c403581e301114afe29a8c34a57b03ec95dc4ab01b14a3e00b928f0ec94ae692380a28eff21743bf52b7884a4ad635d84d2a567024492c52b18fca1d52948c06f25214abe1db843ea45b48b405d5203856a480a956c7e70fef22243fb52a781320b0406c522f81ee03623b6c06301761db4443875500fa001c90247e9817648bc0a4477181761db43b8888710ee1d543f492a708114aae03782c301b14aa621584d0a54306dc04792a0a54f002403e52a5842a0ddc16e52a38642485a950c103253f0c8492c529d815e123a94dc03901454a5e2498063076e4a5a94cc063252f10942055295900a134a905d20b01754a4e07580d8a523192420c47778eee02ea947c8770e814a362918580a51702ec3b688870eaa01f2944c75910114a1e3b680ba8f7f1efc1715205a40a0902438c88b10e21b72936d26d0f654a0e0319282a50b1d643e1408180c60202941c03d00f148ee03191fca42f018c91d88370f6608fc0088007242d48ee031875d0f1a48ea916d22d04892f961c08be4a443005c05d92210e7d1ef641b87bca503042493e527f81ae13ba93ec06d03a205523eec8770fb949ee0ff82a48fdf1f4c3f75247a48e02ea3b7c76f0175488e1b680bb2446065293cc06301ba027c03d92778eb21d9293ac4f90b7e164a939c5bf1c0949c6162839a8fa3222c3e8526f901a1f4c3b5526d906e1da23a3c747101949ae41b87448e9f1d3c40b526989e2179a414c88b105121f643f887c8eeb1dd405d51bb903e211444b4811911620423dbc7b723760b72933c1c50735499638485c30e7147b60e5839e911b223c44691ec8ef71dec4448756a4c712b406c52618972176a92fc2770f7302ec91087b8a4bb221c3db525b83f218dc12347af90ee1eba3acc8770eb1494e0339252a4b3019405d922f029d495e07c85fd03e1495606a839ea46b1ee491a82e0a4a700ec03c476391121d8a8ffd1ff05c149468b68846a49f1874907c6dd241e211a906c06d00964832920c09100ce07e492082770f5a493644487b8a45b48b43d7524b80ce4902924c0bb0142491e3b688870ec148a62fe84e8a41b03a490647ab81be0a3c1704749809601340d8474781761d243bb473d8f561ecc39e87470eaa1fb491452458ee202ea914d22900f9490e43b87e8a48307e4120523f876e14ec207523d81b200a40aa51b9809a46e291dc079000a051a91cc09f05ba48de3b1923591121f02919c09b2463129c06c522ba45602ea3c4c8770f1148be3c4922d90ee1dc2915c773236a051a3e2c7470f8948a6004840a8f0b221c3c251fd80f202ec8fe87548f3b21743ce5213a4261eaa913c1b5028d489644387aa8f3322243cc47e5910e1f92911c799244322243b7521f838a4876162921b87560e6a905d20b0ee9486608481528f171e2c42e87b0a42f051c03c92158f0a484e4438754a42322243bd520f911e21ba906c1710111482e11f92098e8e1eca903c1e9073548163d980bb0e8e1dd2901c1f9047d480616e91ff81761efe3df91fd910e1db2434c0c101860e7a3a6c74d10d147ee07480888ea71bfc3a98736833f025c0cf516f8dfe45ba1ccc6ff0e350e5e1cc80d3072d47e606a839a8f9f15a426491ca8ea31d443e74209840e082437951f7899217928fac8170e3a1d3e3a78882a3e747743a9c753111947c6053848ea3df1c0438c51ed8dfe1ce23e3c88b0f8d47a637d91e88ea71d4c43c871ca3d71c342028540a3d30bfc18c51e783a60e6c8f2c0d70bb92b7656e83711591478e38986f5069e1ca28ecd1d90bcd478637f871ca3bf204c28851dd8e161ce23e5c88f0f95476e2f291d99022222c41e48738dea0d8c394482790e61b72409c87f10251e4e3a787928f9b209c44788788e971d2c3e68324a3af1504407881b911e206a8eac70f0aaa474e0a28542a3a30b2c13f51cf8d1616b42228484a39b1cd435e888d111e218a8e5c71923931794278c87d10fe20fa273c4e7018a13c28e3c54b238b13d428751c3803a00c41f951c1896a468a8c7c3c3231d46fe37d8357062d46f63d591bb910e1efa209c071082546e603580f102fa0222000c009000a000424a84230a6e10240a491b78fd646d642e878aa36710548d8c6410c8e1bca8d7c0cb01a200d2101c20104061bca8d6c071095e104a8d5c727235306342c4519b80d603e48cd51a7897203628d2c5b30915468e0e385d6a343124c26a45e98b8217a28cfc0f1233b01ac8cdc18b011146660c085889063221c41851978d321cc28cac5f5232712ac277519181ee0bd28c7c09b095e11328c6c5fb0e61461604d83bd2309176603883bb082917562ec80d50ba9462e0e391898bea12ac2ed518780d603d4044518588ca129c22651838952104a8c0c235044600d28bfc7050ada1c728bec69922f71b8c8bcc5bb0e610816102827ea2ef1c6c30e917590f621264458848a2e71b8c34c91718b661cc28b7c71b0e6e21e48b6c88f111945ae381855b0e3945a637486e306aa15f439451678e0a1c728b2c5010a0600d28b1c205059209428b0c5bf09f216428afc5510986457a6c9c4c50992364a8afc4050861) (ReplayFast.packedGroup 6 0x3629e8c13506354f3e0958528a79b08b418b53cb811e024c2d485b1279326849d5898aa787024c04685ad278625fa9e3c7310df64f16484837312854f0e22f84c312e14f0617886d0a77f024c04693b4a77b1a6447193bb86ea250a9dcc35706394ede17583aea76b131c22f53b38b5e1cc29d8c87d0e394ebe09a8528a75b0bf41c4836ea75713dc2cb51ed859647b29d4c0670fda490c9049245001a09029d3c093093e2112949c09525254e962d685a4a7471d8c3f353a188164ac403e52bb838e03e495d486f80ca14ec43791b7029d4e7e306867ca73b037c22a804501454e6e9cc90e3085a436a9ccc421084e437a970c10f25c14e5e34c848ca72b06ec1908146a7270384022845701454d063449340a46b0a0c0fb9234a417023c03382bb036e482a9c8c1c503e14e3e0e78154a71b17dc398538b807a01f2975c6c909dd454e30a92eaa28f162c2eb514389561772328c651092e12848a14651a2a612548a3464b8c96194437953898c5e1062362c6c505e94e1e2db93858df21cc29c1c5b90e614e061e383c50de54dfe04882b724451ee604882b706da1ee2909d21304814df619080ff24061e2c0a3537b835a1cc2980c29d26014de627b8590a6ef0c3408e537583ea4a0c909823ea6e70bfc18b53718776460a9b7c06d039e03629b6c0390856115c03d936ba4ee02829b4c68b0d050e9e1d38394a58b01b49625367889e0282366c6cd0e614d9606e803900f14d8e15c9244a6c306bc398535f8d221cc29aec18d0bfa4d6e3938588a6b30db40db8194a57b0b140e992bca34f074c8d353578d6e4d563068682a6a70ecc20453518d5e03629a7c7d30f694d360aa934b8062104a9a4d2a107ed4d1e25c931ca68b12d420d51a785a6469a9a1c4b508314d063038682a67f04240aa533da65a13ba99dc3bb267312d420953378f2e065a990d32102394cd622b80a0a66716dc294533182e605623a1c149236a1d0a19fd32d067d4cbe25484e8867f03ac19f532d8d961cc2995c3bb08254ca601983f4a64f1c9c2c253258dea1cc2991c14926431e143bc531f8a76053a94ac84525294c7616986b6a63700bc11b53198246087401a53178a1a047a353c8370d4d4c560fc9225047e4c4e18f8394a623073c0ac530f8b6e1cc2101c203046d4c363ac807ca61712dc2ec528781c610bc9435309853e1cc2983c04f01114c161d9840aa60712a420d530188fe02c297fc68d05454bf60f885b5036148d6156923504ed4bee3458730a5f30b4c1ce52f78c560fda97ac81f0db94bce1d08394a5cf1d6403c52b981de11ec05852b78c564abe1dd83f68f6f0a1c15680912472001c3db52a981220a0c0fb87b6a5430f041df86f2853f015414f848301614a6e0dc8844a53301e490a9226a50f1aec24c84d2a4f3210c2f2525b855e490606f8043051e48e291fc0f909d10cfe27792e709d50cde19b86eb067d1ede15687b6a473023491c522d811a4ae2902c067240946ce033922c911f01c48d9488b809a0222444c0e7256d1cf6034873c910f0394954487f81264aba43bc2bb254121d6034925a90df127491f486b811a49e2430c4952531217e046929a90bb0ad4920407d80c601f203cc06300f101fe031807e80f7018c03d4195811e065211fc067047d028e04680a284ef024413b4197811e065a0ccc08f0331102e034840a813f023404f443b812610ea204c0690811103e034840e881b01a4206424380ce090a123c067048d09160338244829f01940a7414980ca05220a5c06502950536032814c828f01940a34439812610e221ec0930879028604680a090af131c22c4279812209e221fc093087d209e43f882690a721fc429481d90fe20723c8c87f0f21212e43f884a8ffb222c3fe474190ee1d023d3c8770f4d1df643b877c908b221c943473b910e1cea3fac88710ad1f5e44387f48fab1f5c3ea47c98fae1f223cac7d70f29210e4228842905f2114417481f908a207a40bc845102d200e42288028fe721143f9485590d62152400c86b10011fc643587f0909b21ac4264745911e1d12428c88f10a11f4e3e9886090731f4c41c48258fa62092406c7d310191f8e3e987e2906f20dc42f47a9906e1ea2411c85d10451cfe444873e8fb722243ed47a591121e9236ec8750db91d1643786dc802f1d1400b47438e86005a3a0c741002d1cfe39f80168e771cec00b520380ce480a913c10300ca489a948c4a92521474604c91d0a30701c48c1519581f24652226c09b089902c604a80b086371bec18d425180de094213fc09904fd081604c82048a531be4294415380da054a0adc06d02b5055603681548c5b1bdc316452f8df214ba295c6f90a55149e37c85268a5b1be429643198df60c6218ec6fb06390c5e37d83168e531bd4394441780e2105a20cc071083146b61e191aca5e301448cf516380de458a3dbc7b704ed4bbe34a8730a5db01b40e1817302a54866036816d24314bae3098034a5d304240abc06d02ad494e0719252a5cf11fc8c652e58e621a541ab8236a5c7070c0acc06d02b14b8603681c302e2054a96fc15d23f7012c03591faa5bb18ac1fa4415804600c420a52db8d8e4b662fe84eea5af17e4398441b80e2106a96ac0f909dd4b4e3938586a5a317cc967c1c70bb94b3634682a4a59703e4275526b8376485a3fdc7d30ff5)) (q (ReplayFast.packedGroup 6 0x2d3a9f3ccbd249e07849ec812f02321c4c37e86df06f60ddc55d8bdb18b204ac34982f918ae1cc427a85af0b6a316c62e85bf190e1524407916d10361d1439a86318c6215029eccc6727af0ddc5ac53d596b20dec56853c38d261a645aa8b4727771a749d7c4c72399493e65e81e106e60dc408c8713165a2dbc5b0838902562d7c39291d983c62d92662c69d239932f637589be9927180c30e4c8789ea152428849c58c7a270e42888468e4b13d439249a189ea15242e191d90a21265e44886031092187240cc603249d04be38886eb025e26fc40c498b8bce20be421889690330dcc1b881e116d11c962a492650a22204c449412f8e221c943888819025e324a392cb5306ee0784630416782ce262c5a98377132e20bc630416782ce324c392897f0af6287a0b3c71317d6327c40c8b5306ee31840b3882f83c2287a0b3c11b02cd2066375881906ba0c6240cc98b193e13d43898beb19921bf408c8511101e20448b6881b107a20642a191dd028a0e1450f8c6103da179c65a4819993e332437485bd0b96170c6558cb50b521e560d085a08e4b1e545a981350dd60c64392897e8f2b327c66486df06f61e54565897f0b721c942bb8731196a1a4c34c8cc5105e321a3cac9970e262fac64f814506ee31840ae837b15961b7c08c8167192616e409289a10e62055c39285230d2e1a648148c75197a0f546434167828a13d428888190f2a059a4d0c713024a055c1b1902e932f327c2ac8c749317265c66385470dd626fc50f898b1342324a4dfc35f136f04a418c4997932e324c2b18c749353089418b49978a8e1ba42dc85290256265a4d0c6e90b724eba4cbca1f0ade31d24c5c54f193d25fe37489718b7214a24a9c5b10e61250e2d88526905f170c26385e5108220ec3a6916d0d82499416b837d07460ebc63043fb87f64f9c4d089c5011e024c2a3882f12a626a2417d3e713424f5c9e189c3138a023c0498971135215dc4cb898b0e12172c9d5882f112e1ce41c0894292e327142a3808f0126254e2e08595105220f42f3492389fe149a484c5772789238e3438730918312e435b482d86ca1ca222dc3c308350fee4b889c5011e024c046882d13520fec22d898b0b6e16ac4bf892313410fee1fd88c12786270c471898b0a4e2424374887312a5238e41689a92776238c1fd89712786270c37a855d0e621a6434b869312fe139c4db89bf07aa131489d482da7b225c441693c313864f1e37a93e2905b16c422d898a87f70fec416898b118214949dd88e30d324f1a9e5c0f903e120b61fd93bb11c61a644b8845b278d0fee46083fb0a4a4f0c4e186f5105a4f8c471482d86f620b2484c377105b04d448443fb92fe0f3c4b88093011a20b44c543f187e200841fd53bd88e20fea8b4c0ef01613ed602b8471077a0fca460c9711182262c22d93c313861bd47da8730a2af1bbc3164fb592e223044c58093011a4ef44bf83d3105b455c230445b88b626a49e585b3105625fc40983d31f69116e0478093011a20b49d589a10b5a25fc26183d308b6455e3ff88131f6b471c4cb482d8126023441688011f6a26842d6897f09860f4c22d4fb5905220f441588130aba27149e189c309ee170428785e507ae13249f789b6918327140478093011a4f144d088c10b6e16c44bf89a91247130c2ca882d1002117a460d3c513422714049808d0a5e14a427993d5132e20ac41788290e12172c40e8897107a4fb42a18739118226a42ea85e522ae3ed4261847112fd230637493c313861ca49e189c322d223040a2835312454fbe33289bea2d34f0c4e189c522d20d949fc8922a7db271438486e92786270c2a88559135223048b4872912460d944a983850e714f262e085e6a78b16ac27f8528a7874f0c43d93eca7874f143438829011e024c9e189a927961cc437c940127914f0e9e28687278e20a43fe89c5011e024c9e193eea78b4f1438b866ca8132044424861b0dae143aa03c3d908c116662e58598a80b13fc29653c58d124fb443d8829278a26a49e594038dee1cc29edc23306354f169f6887b10521ff49e29403131650149ed897f07a625c29edd405079e024c9f6887b1052023c9e287fd2806262c9d589a10d12157c44188430b5a4eec47180af27b5501604993ed10f620a404793c50ffa500c4c593ab13421a242af887922da20444e2850f09e650144bf93fd8b5a1bfc30384450b3e4ff433e5405a7da21ec3fe8093011a1182a01c9c5011e024c04693d50b2a26842d5852d079e0fa44b8897f0986116a9fec69b0b7a1cd29f6c9c50dfe25c438e8557132d4fa61f4862ca78b4f149f689a1023204d4094898b1182159c9f453eda7fa4fb44d49401928616a41b9890927ff1bec39853fda7fa200c049808d0d161a24346897f136e238c230837b07b2242409a898aa7fb271437f88830e354fee303867ca7f30e144a953f78b5a11142cf53f59022170c9f9c83d0bc94fc6278871ca7db4fb44c5813527894fbe4d085958b8216529eac08f012613cc27f93d4a7db04642af93e927ce26829f5c8830e394fa604780932756477e27b91df10554f9e2d7894306ea0dcc471890927cb1bec9f1c68d0e614f863ed8806a7bf21ec38e52ef8dee4bba9eec1330a591826305860900694f6e24784bb0bd94f66471837927af07a44a953d58b2e26829e9c1e703b2) (q (ReplayFast.packedGroup 6 0x33405f94db117e197c27785dd2229536e39380d1019a15ec2ee80d1017e009c00c911509de197c332896f131226d41fb83d722014fb69f6883aa9b301c488554d78e7249e693c8896a9ab1cc4a69c019004a1a5434c8236915322c41bb88a8a9a31a44987477b823e1dec03c54cf88ee1cc2a66c7310b7216ec1f954cb917e22cc20288b8a9931a5c1199157062d531e037806d05fe0cf2a62c66907ed530ea4293f2a9831c3497a91eaa97f034405f9472a97b0abc9d454bb855e481239ec73d048152e60e4817902a952de1d9841f081152d60fa94b3857a0902a58c5b90a4d4c36268930d101152be249845108720f74a56c7dd0ff152ae8d7841aa95312dc20d54a788e252961de844ca94704040cb54a18566037c922549f836a040c0a7549d80ca06f43ba43cb87961bcaa4dc0bf017a0ef402d8034a93305b40aa5497856a091aa4ac05b07e9524e089815aa9231bec8cb523d80da48f2a47c87b1092186aa46c71306a61ca2a45c6d9061d0d1e1a391e8a9130f5430d5487838a4fe2a42c55d29070f5ca045481888a1232a3fc303024e0c6aa3ec5c10b2151ee34c80af054951e62bc93c4a6ab026c04c9354a8a70ebc16b86bea8a3440c79b84212219484e7879097084242624a3c84b10cd245e48b87c8926b025404c869704660a9a48bc09501320bac11282a091a7089418e48c98af61ca23e4c8c90f92252c48b87050e3607a449f8883108651444a388d31269251e0f485e7127d24b6909807c8f9323243e481e90cd623644a3893f019602f449684ef0992025404c8fa121820a1c14590cf04ca41d2469c5bd0b7e234c49c505b9036150a464c1e91191407606580c901360264373871128bd237e1478f909193232446f49a3898a1af246fc37511bd232646485bd1346234e04d80970b5e168a464c8c911a526ce0f0858091931f24a2980cb0192031c1cf85dd03c2026404b905b21ea0e241b688c9028a40724d1c9b3133e170c4d149b38b7e172c4d95477876e4882a3ac145206151ce36384eea8e31b2c27748d386ea234a39bd16d0e6d517604d809926820254016801b0d165172a37c6dd28db205c287546b902e1b72a34c68f0e61519e2dd848aa8bf1a0c34294558d0e1ada3e4d4670f9251541ab8373119d51761fb848ca8ab0bac966c09501324b323e4d46711b20d8ca2a87c9122d45fe04a809905e251723e4c1e928be24fc107946902320c5447582f9061e1f24442917f06c222baa34c0950132025c0d883ad0e5e0a92a33c37506ae0dec4755465871245ba7cbc28b05063e5a7c4cf89050e41b2a31c4f70a21518627a854f0a2151564a5835728a9517e04a8099075a0a82a2ec6930549516e426861aa8b31c14a2c474b8e96224a3a8c75106495166192871d0ea31d44442545789de122aa2ac3731225514e01480c702b5209e4138892a8a315a44965215a42a051aa27c0570161513636986d70a81082e105820d0de5512e2ee80c109d94ab624d83b7081e4ab421f544980ce07d439d5447893e0edc31b840ea88b024c24e8844a8870aec0df9244a88307d410a412d825a0c72a1fc0ed052a02c2a1ec7070e6d50ee07b9439838a0362a1bc5b308de1cc2a1ac0f72867071c06c5431a1fe10ac889542f896e1062a16c6cf285712a4275429385820a4ca14c1ff04fd509e0e282c5284b0eac1ca5423875a0ea486b488d911a21e2a10cce106f22bd2a0fc62322ea1c6a9a4c05d2691507635f941b8e9a2202a0ccf7d02c63d92a0bc15f02ca4092a0ac0f901d63deaa09c03908a60282a08c58d0871503e217842b207d503602c8138832b06d40818194a8174b9c3b25401a4ee027a9b3c0dd007217d49b384e8a62f012498b53f981320b2c06c53ef81c601e29f3c42d0a1a01ec3bd811ea7b311fc058869309d94f0e39f87568fd301943f453bb80ba00d2927c60f0e2a1bca8f9c2ad03ee0a0c13b51d98d760b8a65ec1c9021e056a22dc4af08b51c960e582cb072918c638983490e510a7614e80ed01610d7e0d5873082cf0e248f9412f825e059c31881e106e60dc4375835f23b118c6389812f0dd60d7c0b3837106e60dd431887110dfa1b7c0f08b6916c22cb454985c3071249944488897102220a442187250e621a4c34c8b6b27762d72392c5b90b7616bc5af8b5d0e4a2d8a318c1e116dd059e0f08711025e059c375835f0e261bf436f93d90c620de41bb8a9116962cac1c281e3169e170c9328891112e2044414884327861cc42dc85bb0b5e2d245a38725169918c6375812f06be4f645a193f906f62aec3898bdb05f2316438881670dfa1b7c2e186310e6a224444b88111052210c65e87310d261a6463193bb18a918c662c85c30dfa1b9c36f869b0d3a318c349867d0e6210dc2dc85af18ae316c27a854922c220ac40e8631104d32f62dc85bb0b5e315c62a8c5b0e4b13d42a4850f22c211442f2435f86be0c62097c6fd023204bc65e924f03c24f6439293e706ee3164631812b0d3a315c9f793f983c631729f7cc870b86203c9f6d16d0e694f9e3928cbd249e07849ec812f02321c4c37e86df16962cac5aa8b43070a1a741bc87371522224409588111692321c27a8b4f0a2a16d439886990d2e2d1c1ec8b508e4b32f492781e127b2046438986df27ce2d2c5958b43070a0de4548869302561cc45a485b50e4a) (ReplayFast.packedGroup 6 0xabc06680bf02ba07c40d483a124823eca4e0d53f124219844e084051335551689d94bf228154fe48789212a7e55062b4855d0ad6263409588c4aa7f243c26580d1017e01c48a48ea509de06ac99655318cc213baa8ed4710e61465e9878588a2bb47244e0490f9c96132c49080d1017e01c44878ff909de13a4a38951d00e23fe43678fd722ba083c8e4919708fa3ddc154828f11c9465e0388ff91c9e4cb28aec0712a61243e72584cb004e006421084271c9a538c7f990012a7e147c8ae83f5121e3f1e1348fc6921f4004490950d232e47241ab890eaa1b033405f950ca2bb01bc7e88921019a02fc30b83e90c563f1c01e81f52a820a0410b87a70f4a1f0c3ab826d1fb2038c15782dd00f20e848ae5541817e00640588f7b2a820a3caa1c26d1fb1550647291c9a3921c7aa9fc42708423934a7195132001393601380190df21bdc1fb8e4caa7b13a4a389178aa7300e48fe4e4b8996034405f80712a723f8c7f08e4b09de13a42108fdf2a7711dc9965539899654e40c09534aa73132c06880bf00e254dc7499109222610842749471299e43faa9bc9212a3954d649080710b12148c37c94e32a67441ca94c42121f94bde013801925ed22dea5e800f081d132e490807100d6271c45b8f2d085e53ec88484cb1fc22606291857e899722dc03889c700d63cb4217910900da40ac265892102be00ec07f89810eae484408f85090afd260603580711e5a00ec036902b02be01e245bc4c90986271ca8d9529116e06344c0553184d23f12a97d40b014154b62418730930310ac21780d1019a01c475294f1226e175c4c093c50b5a53ac39848b7aa52546c215842f138e248406880cd00e201b42c394f1208e3fec2eb815f278a231445c88b72a571c7c3a791c6aa53546c215842f138e130c264892100e205fc0d585871d4a44dc398868b1303009c00c89812a4f199c1fa468f8dee1cc434a868f130154963138730aa47249439855218dfe1cd2a8fc4450cf9546e490951b2a3b15a42a8899aaa37271c03580711ea2063403889c700d63d444908586a53b1a6494e550789fe175a4e3c4c92a0e108c4e35519875207c2a8bc66d04da09a43178f211e0e54560fa94baaa2724842bf5511830e148c2c4550d831a07c2a83c41d084a108c49080d1019a01aca838f491e563d2ca8685d7124213fc2d5852d2a1f061c2c3550d80d6107421284230afe3d22a85c3b70871541e01380192a0e199c1fb5507a98a108c06880cd0df2541ca7885d72a1316ac3985507a98a147c9c2490f91ca243c10989b892fb25e4202897ca9cb1cc4a62c02700321a44934c62707e9271e49089c724d21c7a8aec15d03e13bde035808d0126227c75e84711e5d25ae45087e89243033405f915d1dee2484393896b298a15ec0f854c580e201ac013801929ca3cb4a6294faa9cb01ac0138019084a1074a725501a9f63cb24b9d501123925ae77b87270a8e25a4a83884f10da198c335866912d625ca9d0c015000e4e82a83c8430bcd540e301861a92ef13d48f5496b92d601bc035896f1926083c13982d712ee1afaa7fc42b207524860f0892122ba19aca7788b2a9cb531479554d98b5a4ffaa63c06b1e55256e038895b084a10ac7f8495b80e201ac76c841d1dad248677b87271242531c8ae80d1019a17744ad88ef29a70dcc494495ba9b201ac2128f3492433bdc393915d29ca24844ad8425085601c4036902b21f2057c2918fe092b73bdca72872722ba1bd406880cd00da25a448c8967028a19a44b590310bae13fc2d5873129fe534c4ad84c70cd625caa69c8ef00da534c34c90090426236aa7fc731026a009c00c852d124b1a2c1fa492192422464a81896692433bdc393915d00e201aca7f84c92a0a540c492865f124210147965503828a540aa82c66b1331540e77b872700da01ac77554ff923a53fc4c8550189922492a7fc06d00d6051477554fd828204f491054fb884a10ac87c54f9a7460282a75c0270032189c1fb54e5a9ca3bda827c11b0a2d3bde77b915d209e53aca78c07100d63d84212914ea9df22f426488c2a09f413c06680bf1166537ca77504f9dee0d9ca78423da5061d5411e88449def4574a7a836729d61ca406880cf0e2219ac35b94f91dee413c217897312de25de34e8976a9f3259c21194d8a98f1c4c1a494c6a9b701c4037806b084610bc789515da2ba0d9ca6d54f780e201ac7b186371ea14be694282e0a2b70334038806d209245241908637225a4be48ad54dba9b6033405f81f0a9eb53d4a7b89910ad6259aa7bc5550ab225a2a7ac8bd1166154445c54f38fb60f72a6dc36322b93bde038806d00d63d8477b85371ea5457603594eb1e6a536ca7594f4a09f01c4036915d22a214dc827504b80da01c406880bf09de456482594f3229553d603680712232442c81894f3884e14dc4b354ef81a2033403694ef29e2058c2ee9030a9e3034406685dd223153be06880cd00d6177479a54dba9d6536aa76c2470f16053aa75c0d1019a1772a74c15f2059536e39394daa9cf148439854dba9b61bd406880bf222a13a4987947181a202fca3854dba9b653960ae8580a9c702fc06894e189de13a42dd932ca9bf0d8c0f854dd9e6a40c40af8fe6a9b71c9c06880cd00de177485094db019a03442ee872700e24454a5f910b0c6e4472a6dc72701a2)))) (q (q (ReplayFast.packedGroup 6 0x4d7c9c2c027003211dc29283f2a6bf01ac0388f531ec2107c7a584231eba38c47fec0d1017e25ee996873108f213aa30fc16b0bfa25ec265806b004e00647fe935f1eba3cd420e81870c3e3d2a9afc5f302d53c6624a806b26be3c6404886870d12545a9afc06b0d0e1a2433a951701263d128aec02300321bec8ae52efa7fe008c00c93850271457637c8138a0971c9c0c385849ffb25ec035807102d617cc7a949a584da3c8a4bdc16b12f6108421585fd00e217cc8a5497b899605ac2f98027003225ec21289810302187e29183f70c3e0fca4c0c5fd227925ee0388027003244e488588a38a460fdc1f981870c3f1a5472544fd804e00641fb92ef07e507f634a917882d705ac0fe84fd0c3e269a27ec4fd1242132c4c084cb03fa13f445180d1017e01ac4bd8f2b083a54c4798498781a202fca98497b89fa2484a8784ca9147009c00c88a30a46400a451c421084a034405f80710cc213bca99955304d2420a27ec1fd02d6034406684fd084a187c4d385dd0cc2412a27ec4fd01a203340358ffd0bba3d8230fc405132113f60fe816b124226b406880bf00de01ac4c385630c3e3c5c27e8f49083a0f5c7ad88a3134913f60b58921135a261c2b183cf09f9228e27794bf0cb253dc4d3461f82d624844d689870ac607f4210898709fb13f438f44fb8842109406880bf00de44ec856954522ba13ba0fec16b124226b406880bf00e201ac27d81fd130e158ca898f51226e10ac1eb914929b626920fed4fd0996187c29086f909f605ac09581fd134a51a4a838547124226b406880bf09de26ac38f88810e9a54444d580d1017e13bc262897b0d2a06a424741fd917a541c03b8547124226b445180d1019a02fc038806f00da4d7c27789ab0e3e21ec44088490e9a544421584c1215240ec30d826d0c0607f486d94bb03e206ec1d4911eaa23033405f807100de42c436082692a7e07c40d483a12a9d541e03894fb2a694d7e4908547135a19844d387010c061c6443d884929124d7c4bd54fd8996187c490807100d6543c796461f80e201ac30f8ffd1ea1187e27d80d1019a02fc0388ffd229e44dc215914909d216dca83852689f705ac265807100d613ec25d861f0a463fb47fe8f51221209a4770826d21c6513606680bf00e205fc0f881a90742496c7d7461f924226b430f8071004e00644c383f70ac61a542bf910902fe392a27dc16b0996009c00c944d07ee034405f892109f6536e33384eea89b05ac2658921135a187c27d847701a202fc27786f926593ff60b58921135a132c2b7812b117913ee4d68071220e544427d461f81a202fc274802700320fcc29183f50c3e25ea7f6c07100de42cca6d90b09dc3422421790868c3f01c433389ab098a13ee7f69148899705ac03880270032132c7708ff912b6187c27d897b07ea13147fe44fb8c3e132c038806b1db23b847fc8fe1085e3fec393895b1c9e01bc7e780cd017e13ec2c4851f04d209b40f88fc51fae0e8492d873109063dda27dc16b099601c40358ed91dc23fe47f0842f1ff61c9c30f89ad114610ac072895b00de3f3c030815d289a0fa44c884fb13495136038806b1db210bc8d58ffa9ffb199c4d5461f899601c40358ed91dc23fe42178ffb0be63ff227ec87b1022145a27dc7030e3221ec43c8849103651342a0861f09f613f401e81f527864a0aa5ec07100d63b642178ffb12b6009c00c83f307ea15e445a84c50cce230a770c07109963ff42fa8ee0a61f4cb42754ee182d6132c25d80d1017e24844d684ef09d2199c33089a5134e3b847f6c55713213b8649089ad0e021c6444088790fe2206c21883cf07ae261c2db852d09e647ac4c844cb899610840b58ee11fda3934a71515d8c6e19844d34fed884e109406680bf00de01b47df8fe31fa240048ae81f107520d2c7f68321123945761b0950c9dc3132c21384251dc217d42f99000a00b009c00c90038cba0fda770d0050bfa400a265c06b1dc2132c8ae892129ea161c76f515d80d645728cbc06b00de3b3c1578ed184da3b420fdc1fd03f61d128aec5f30bea243e76f84231db9132e0358ee100da3b2c769816b031a3b7c21185371dba17d44c8416b80d61784265890f12424c3c0b58edd1da63b7c0c680d1017e13a4a38806b1c32465a0b5d30f0bc2248448784cb00e201ac0b58f4f1e5a51c48ae8f50a61f1784a9b4791a97a103a319c71f118905ae4878921099655042f5883f0f2205ac43e86330e3e06044624633921e2484265954101a202fc0358f5b1c5e13bc2749471297e4c3c319515d830e162437c94e69ec714849964e4b8046006409c89c18df645e2319c6330ad215744c6463380de01ac7b18f170c6e19848ae41078fe6220a082c2af00c21dbc3ba94bb0e7e482431c8633020a041c11f874529fa21e438c88c4921f392c48795511381554e49081870b12148437c95112aa64cb47d3c06f1f4d554e06880bf00de13bc7d3d0ab04da54340d490dd0742496c7d355519242543aaa7d25b1f5954fe49081870b12148437c80d1017e01c499e90869383132ca9f842723922702aa6c7f70f59552e15d92a2aa9309b4873515b84820c7c8ad49c1aa7e109c4878e4b0996248406880bf00de270427790b704d2422c01e81f504da439c07182af2a8e231403c937506c20d443aa915b244a0902aa3c06f216e) (q (ReplayFast.packedGroup 6 0xfdc34786b9099a19b4317826927523b3420781f5001e4812347c51f28d253944cc421989fa51a447c816b00e2009c00c8f8f11463fe410c85e10992130c8d5851f0d1e548a10cc07100d63b647eb872700da3ef40de849701ca01bc7e78061004e00647e08ff7248a1ddc3ac87a70f5e203410c83f5089e135435c866d0c5e09a412081f51f89086630b862b1f8a00f40fa9283043208fc0ae830b063e0c841b483a91fd53f062c5807100d63b647eb872700da3ef40de849701ca51a42de8061031a3f0492287770f5e20e42e785850b0e16c428c859f286e01c40368fbd00de3f3c0138019297a4b740a28fc52a3307d411f4fc180e202340478f7703463f027ebc06f00e23f3c157826d1fad3fde0688071011a024c7bb94a71fed228e27e88f9004e006445155138d3a18eaa26c74f0e3d4e6e34e838528793e3e47c8f8f0bee54fa7c7c0d1017e13a423b953e89fb51a47c78ffd11f201c403584fd0a463b4c7f084251fc513f67c784fca54751a43984f8f8e5e009c00c88f90a3e0fcca3491789e1b243c796842d21f1243e213841f1e5523e647c85b5121d3b7e381871c9cb31d3c287490f921e23e406880bf0b7613a2487c8f90356243a47cc16b0b7a01bc036806b2a6e23e47d9890f1cb23b7c2508f8f1e4e3d6c77a8f1701ce0abc29d88a104d25274786920903ea08fc1908f3f0bfe033405f817f2a313e3e2de85ff2a813b7e038806b0b7a01b47a78f511de2178c29a85ff132139667d9807100da396476f842f208a058c29a817f11713b7e0388fed0b7a438c1348ee10bfe513272ccfb30b7a01bc0368427084a42dc82490e704d2553c84585ff2a8d23e60368edf2a62551447c8421084e53f472c9513207d39660b588f92a6e3b7ca988421084e39640de8427084253f406880bf00c24cb4275844f2a7e4e64071954f00ea09a4842833f2a0e3ea272cc06f2a7e42b247ccedf00e201bc47c90b3085a54fc85448f99dbe54c4aa2807100da23e472c9047085a544c81d48f9aa6e3b7c03888f927363a0c7fe48f99dbe54c4aa280d1017e01c447c81631d4a463499689518d1613aa47cc2af1dbe038c0b581bd2a624a8c7c7853511720d841ad895106ee23e27c7c0711ff63a94893873102fe0ea445886cb01a202fc27586991f1e230aaa2c0d1017e01c427795452aa23a949965551aa8a034405f84ef084253f4996554f894201840de853b1142001607182af108a1fa43aa800500f15516a7a95050aa2155c1b389acaa633b7c0b580d1017e01c4036953109de52fcaa28427205614d4a82554580e201bc0369109205e427c88d853b0c6e19844ca55319dbe01c4a984edf82d601c40358edf1e5a3ccc7118533083e3cac89c918d2a0955060bf94f4aa3b38bca8e4f0380d638bc3984edf9dbe3c0c0bf915d26593c0e05f80d109d654fc78192faaa7f51a47fe4edf80e201ac76c8e191dbe107c7fe8ed6aa0b034405f84ef13221ae42b495051335243e038890f2a7e3fec2178ff8aa7f109c2129000921f01c4035890f1db154de06880bf00e201ac1368fb32a6e3cb47998e23083e1b34795951309dd54de7d980d1017e01c436784ef2a6354c48848e8d085a544c87c55319f66108421394fd21fe544e89c918c9f6701c4a898925924a109c4bdc42522252496884861f885e441a2f7cea5085a3a6a265cea308563a6a0b5c4cb02d6187c492897b084a108421385ef1f6654c41369112aa63109421084270bde53f47fe952784da43fa2f7d531227e17bc89d4fb3924a25ec265816b0c3e3eca9c2c1f924093ece210842729fa4e147d954fda8d23a7a9c2c42708421cc489c85f5227d3ece2138421084a01bc0368061004e006485b8eab2276444c82490e70e6209a4071817f0c4e422c1fa803d089e1a642418fb3051e54dca83497b899605ac30f892500e201b4013801912f64e14216842f226a441c8228ea32a6209a40b1908702fe1cc4136862721c20fd434c8483114e0a3c7d653859fda01c40368061004e0064884904722923a9421580e5226e54c4134908902fe00f4398862704da0fd4871844f286e1a6424182af228a3ebc24994fca4970ad4925497b82d6132c30f89250bea25ea9afd52709d544e606880bf08f25314275506388f21cc27c7c2d9114d3a9e071807100de418c7c7803d051e502c42f497b81a202fc038914f1d4e10b4217913922964e144bd49258c3e05ac265807100d64d7ca8989251ea23fb47a784291e8601ac03882691e1254c40368ef11c523d3c0308027003205fc398862704da0fd4791844f286e120c34c80e7055e3d347608493008653f6147953724592496a89806b00de01b40308027003224947178ef51e2e3d6c20e8f492a6209a478681f502fe1cc4313826d07ea3c9c22784830d32039c1578ec700860a3ca7e9537914e050c46e492580d6108c20f89251e8d54d64468398924b54c40358e2d004e00643988627124954c601380190a4a545e2d983f2aa2701c40358f2d1e66108c798535f899605ac30f85f526bd54463498730aa0f0abc0fa828f29fb48b405184030eca53de3d782409e0701c40358e2f1c52107c7134eb9819e01ac012828104fe3c0c75a82831d713c0e143828f1e05536e4cc895105b22372a34c02700321be437b83f6a6bf01c40358f611ea6108c20f8f5d1e96) (ReplayFast.packedGroup 6 0x1ac038818d1e590866082806b00e201b477885f50bfa3d4c29a8f50830f38a4398410580d601c4796810500da3bc40c3818d1ea1061e29a816b8aa2155c49089ac820b01ac03880cd017e53d47a894df0b0d001647c8219020a061c0029471116d00160688105017e061c2778005043205ac038806f00da01ac0308e231da63cb47878eeb1e5612840de853b076652fc36794511e3a18dc20787ef12a23af40d7932c830f001410c807100d6061c7968f2b083a3cc20c3c219000a194447c8187020a4b4a338c41d1e2917de762841d1d7d1356790841d1e490416002821911f205ac038806d00d601842f08105113e17dc2da895b1e863bc476c85fd0e6206f47a781a9092e3b04046804501c2115c1368f23055e135491686bb050e3d543388f1a92b716d42fb806d00d6256c76b8eef037a17f43988f4703521c9c75f80e11e31256e2fe83b3083a12842da85f701a2033c03580610ca220e40de853b0e6206a4762826d1e4a25443f7840f0c5e18dca2a8f5e92a3023415780df0eed227e002821911f201c40358f2d1e5610742fe8f30907301b40358eef083a3bca328c06b12b63b722fbc06b0046006437d86f91c32061c09c41fba8361af2082c005043223e4038806f00d63c4c788841d0bfa3c52002c8f900e201bc0028105085607ec84c8fcf2162061c2fe883883f7001447c807103f6194444f85f712a23a3439849518bee01c44a88e4f0e6125460c392ee913f19440fd821911f2227c45bc0d1017e13a40c691ab107245ec452c5bb0a59227e00280711d1a538a328c1fb020a10ac002821911f201c48838ff90996061c39387310a4216d42c441fb820a10ac00280710ca207ec0fa889f04d2421a44fc0d1017e1a3e36589508ca30414215821911f201c429e953289fb1d5403c41fb91f21c9c13681050856001447c80710a7a4384082842b00da001403888f90a7a41140b585bd01c60abc34381fb0c5e1974120920909fa527424e84a50ca219bc8a645d1851e028a29ec5fd28e113f645283d50d16227a0fdc6890cd90416002821911f205ac038806f00da43e47f88e9b207642a40de8105226a039424b872709fa17e439881fb0ba209b434390db055e14f411f8241064218bc88f866d07521a5ca6d45d180e201bc2e890a883f705ac10c800500e243e47f88105226a125c072806d207606f403790a903f6051413690db055e14f411f85d183ea09a4840453d80e201bc85482af00c21ebc922808d03523e920fdc219000a01c4036903b02d614e429e88f921f23fc408284fd226a17e474d87310e4e125c0de818700de42a42a388c50e3221e40fd8687113201c4072806f2152230c13684c521b622d4a5d86950c5e19b227ec7272a1d04160388219000a43e447c8ff101a202fc2e884e928e201c40c38e9b29ce392a002c21911f201c421284fd000a17f4a994005800a01dc212842102d6128410c88f90a8e01bc036868f207a42ac0de853b0e4e2284134826d02091a3e27e85d18bfa23e227ec00502ba13f42128421043223e42e8868f22ba20e47d3908303560c54a6a483981a202fc41c84ee8ba301c4a998e8b29c5001627e8425084205ac250821911f2034405f807100de01ac03085d1037a14ec4c39533212e17f427794bf0d9e5144865863701c622dc002498782d623e410c8421084a13f42e8806f130e061c7e6826d2a9e3f524c3c16b11f20864210842509fa174445fc53b117120e68ae87271ec61622347ce4d29c63fca2e8c0d1017e01b4814903d1f764b640c3806d00de404c26f86c7208218dc4c388be89fb1094210821902d6034405f806d0ba213f445c94cb0a7640f433084ea89fb23e410c8421084a13f42e8868f0e4e1614290915d01a202fc0368839261e40f2451c31f236520e603b88f90ba21a3c3938587084a10840b584a10432151c03781bd0a762284134826d0bfa42ac082d08321ba07d4082468f884a086447c80d1017e01c491495328ba323e410c8421084a13f40ae8187084a108410c816b01a202fc038806f00da54cc814909709d6553c36790ca89fb39347f984cd8bfa538a082c105080252ea10cc019004e08641fa862711f20fcc11dc51f2545086627e88f90432148c825421982d6086447c84fd099a08ec2e8853b079e151c393868f086a1fc444087478e3e266a347c8f909fa1c9c0b58219099a08ec2e8853b037a12842a3806f04da1a3c3a3847b08e23f447ec8fff01260edc08247478bfa3dea347c44f0ba206f413685fd0d1e3f622e8c06d0bfa3efa11dc4cd043251a40b5806d047614eca718fbe847713340b58219094213f4a3488f90a8e01bc03685d10e4e538c7df8fd1037a1d1c7bd84711ffe0edc1368fd90126041615780e300c20014922815d00ea490c082840f002208ec92c4747a8d2538c22795430d1f037401c806f1fa20184a838fc68ba301aca348edd2272533a266c16b0432128427e88f900da01ac2128ecb0a761a3c1f484cd0bc246aa266c06b107218ac766919700da3b2c0de844f00c2133426a80e71da113563a384d4899b13342e84839811a024c75884711db51746035806f1d9e07d48cb806d1d9606f403087771072174490286b901a2033c035862f0d3a1adc771468f8432109427e806b232e23e4393816b00da3b2c29d81bd00de3b3c25080270032))) (q (ReplayFast.packedGroup 6 0x39427e8077020a001403680712056057c07f803b030e130488380e50ef617cc88581bd092e132c2fc8e8d052e43341d5895b0e610a5e038806f213201ac030802505ae0abc4228091011a42fc7ce8273052e47423bdc077020a001403680712056057c07f803b030e130488380e5124a14243bd4925804e00641fb86690afd132e0368071205601bc84c8061066e43bc15d8321113648aa260c06d00e240ac06880bf00c217f425e84e909de52fc7ce84650d9e443404680dd220a01e486682b3093e1d543ab88450ec606f49b3910a830f0414002806d00e201dc815815f1d1a01ac08c89252212063ca7185f5030e442a03bc105000a034405f807100da009c00c826d099601dc260941721c610bc870935f00e212f47cc80dd0076113c725875700f1392e06e803b115b1d8c05044c180ee132c0028105007601c401380190982057c07f88ad097a3fb4929875724221e941348ee103ea22841fb8617051a085a4d2c0270032254645083f291f311948c288b1a78a0fca456c4c102be038c01d8071115a3fb492987550eae1e143b187a504d23b844588fad085e3eba458c1f5004e0064458828f089e085c30b83f4915b034405f802700324d7c23b8465089e057c0719469007601e43aa87570f0a1d8c1348ea7055e22c4456932d232922c603880250146174414082871162474483448ad80e201847d88fab037a5112260c0e3007601c40369047085e059482280790eae1d743b187c5097a3e0c260844f01460a3c134900a898301b4038806f202a0abc06880bf004e006427583f50d7218ac170828f201512f6a3480d1067f06b419f407789960014082826d007601c4036872704d212f40af80772042402c456903511f23e0c26081a30202401a47cc06d00e201bc0af9015031a00ec2f7c28f03ea0abc92085ef07421d943d387af288208fc185831f06d11306036807100de40541579469099a411405f80610032068c47c90070f3e1e7404781b70f8a1dcc260849305c2410c1408471016123e6036807100de405415780d1019e018401281a3200e023c0db9359032e406c2c594a704fe410c1408299092648041d088f8915b01b4038806f202a09a480581f5055e51a40138019075222b418f823f0f5a1d8c2f78f8311f222d6313860589060fd22f7c28f013d12f6082800504da01c42658727031a151c01d806d0bde039403c87550f0a12f4302902101fe4e54a1190d72a1a22b42f9831f21ca1a3e0de8146897b01c4134826d007601bc0369015212603fc036807100de4054072818d1132018403c87550f0a1a3c85282b10376211425e8493116a3a9c23890ae8d1f01b4038806f202a0ea4456950d063e17cc0a381bd2169181607288c5113200ec038806d055e494c3aa87570eba1e1491287a50f8a09a4347831f0e0a1c644408855115a22c40fa824112a240d407f94490c0a18ec8ec86bb06f20b824a8d225055e07d4120889900e201b4030832112a218ec30286032892085c080828f200e068c7c14951a3b212641c18844916301c4036900b20fa03fc9ca48ad819e0334454c3a907291a3e456834b068a22a22f7c10500e2132ca3484cd0e4e06344628547079e09b403790b121c210c415780e30fe222041348719210e1c149ba44cb820a01c42f789510e4e06342c3810500e217bc4a884cb0bf21cc40f4810500e200142f78951031a1a3c0af89a5116126ae1b48269063526963468379114d1a3e038806d29fe41122f7c0d1017e1a3c2f7498787ae152c89b45ef930e17ec03885ef0e61261e03894e30bdf1be49ae85ee92b7033c05f80270032531417a86990d2e0fd24a8c951085e10b489a4951a26e10ac8a448f9a5ae543245bc50907e52286284811e8ca3147c1f944bf8b5a122a10cc7030a82207c9f541878a6a22e2082c07100d60014796810500e201ac0c38f5100da3bc407f8e2901a202fc10c84bf2a7a3d3a25fd50d00d601c40368ef107523cec0dd806f1e260eb479182af0642039c25f925910ee023477e81a31d8112fe03580711c5203440668497097e124c2608f531e9a26ac2ed859b11c50866035807100da3bc407f81871ea207a42fe85f31e9e3d4c45089a500d601c40368ef1037a125c0378f13019e033415780e724b20c7c190839d1e75061e10c8509004e0064038806b0a1a3d0c1f994eb0b7601ac0388186843301ac038806d1de2058408c82190ca23b0445b81a31df922de08c821900d601c40368ef102c203fc0da81490f0e48443288ec1023e01240238f431e1202fc14f806b00e238a49bd465180d601c40368ef101fe194477e81b5264623e2328c0cd0046067a10cc547278a260a082c00500d601c40368ef1020a08647a786511ea214d42148f53116e3d0a47cc041023d22de362807100d638a408c80d1019a1cc444fd4eb278a177a362c027003216c4a8b465180d601c410c8f4f020a01b47788f2d1c5219440a281430bf217cc7a987310d1a125c037807100d63c4c06780bf113e22dc15782bb057a3c8ca1186c51ea922de45b806f00e201ac78980cf00c2009492287af240609fc78d48b780e201ac04880931e3619d47a6489f819e02fc038806b003203840738ec11e4602c434883ad05e91946328806b00e2041479693270b6201ac03882191e9e38a4398868b116a131434388c28ca3) (q (ReplayFast.packedGroup 6 0x414aa4806f216e057c07f80e324a60abc3aa8785244a09a49ca908b225a4dd40fa83a922b5018606680610bea0014012815f00ee1084213806f215a44fca93954f2731033603085fb00ee0094213842129fa3ff2030c005004a057c03b8105019a0d0429d8060868301dc0668025084e00140af8425007603fc082806f124223141a690b706c2256413690e724a60d043ab434d884e1084a7e94e2819b01dc0128427084253f406880bf019a13a4277834d2a7613ea1a6c077004a109c38f8883108610941a6853b0bd5033603b8025084a109c210913b000a046406880cd004e00641a684050a7614fc8ac87190bae220c9e2884307ee179432e89a6869b009403b8425084e26440c3c71f019f220c42185ec80c3266c1b388b8804b0014012816100ee14dc08288b903c626442b4836713350096012810500ee001403581871eb6107424a8f490996033c29e834d01fe01ac030814724561e1c0468093000648447638f5908e226921a6c06b00ee061c7ad841d1e92130436280050232034406681bd29e2227c78140cf819a0c7c082800501fe009403581871eb601dc24a834d019e01bc78b8321073a3cfa260c10500ee061c00280ff004a01ac7ad8495069a033c06686511e7e4c4c0828077030e01ac7ad800501fe009424a834d0a7a033405f84c103e2132c030922b037a546c1a8891c899701bc0358f17055e132a29ec06b0a79194603584c100de3c5c03082bb064206ec915853d81ce132e1368f26898302340478ec703463c021a6c06f00d63c5c03083ad07523c9c79f82af01ce0c840dd922b11320d3444d418780d601dc05f8025030e034427485bb2a390d0690883770239061e03585f51ec214ec0f188b8804b01ac7178077000a046406680bf02ba00947a4841d1eb6061c0f885fb0bea14bc7b0853b13060f4c1eb897903fa264a0c3c1e929c50096035800502ba38bc0378f17020a046406680bf004e00640c38f5b004a07c41d48f3f06425334037806d0e5e53aca62852912e61ba43788340804b001408c810500d638bc0378f1700da009c00c80250d8a13041d683a91e4e3cfc398832129d6189c29483f50dd21bc48b9848306824b9475c88d089831b1403b806b000a046408281871eb612540378f1700c2009c00c8f0304da53aca6286271e4e14a41fa82af01ce45f4227848329b63b1c0a1808d008249220c3c06b1c5e44e48c6913901a202fc3284105800a01ac08281870982057c0b08f328983061c03b806d00d63bac213902e830f0014082806b00ee01b40c38eeb1caa108421290290a7a53a20c3c005020a057c0c3806b1c4601dca63841d099a3cc20c3c06f00d60414002815f1e1e388c29e8f3109963c140fa8187004e00643bd83f307ea147c31384c08ef70414002815f089e3bdc07f807700d601842dd84c1090611bc75e8f2f01c202841db928e8a7b034405f853d0bfa1946a6784e889970064013862b07ea4bdc28f868b098301ac082800502be388c398418780d60414002815f1c4602fc0208049008e3af47958f05030e4c22082c077000a01b403581051dd603fc2608f31092a19440de853b0f523c742658951121e01ac082800500da3bac07f84c11e6201dc20e8f2b0ef61e1c908806f1e1e388c03088a129d64bdc78281f50e7e0edc797895b88da1cc2450c06b00da3bac07f88a08af315e445c495180d604142608fb31e6201dc20e8f2b1c46009c00c892587e60fd428f9524921f1dec3c39211020a01ac03b84c11e621074795800500da3bac07f80031dee113c4d247a980d601b4775806f1e1e0abc073896a8ca30414035807709823cc47d9806f00da3cd42f989c7124226b43d4891d066e0df432847a9924226b4035806d1dd601bc78783210ca11dee082806b00ee13047988fb3000a01b477580ff00de3c3c9ca82971e6a17cc4e38921135a1946a9a89b08997011c1328f04898301ac08280770982243c79980d1017e17f4274807700d60414260890f1e66388c29e9178898301ac0828e2301a202fc2658477267a041403b8005023201b403584c08997041403b80050232034405f806d00d613a4260c5fd0bea3ccc0c78f350a6622e2240c6c50e61041608280e301ba01dc21284210902433c86584bd1f29120608280dd00ee108421380d1017e120436784eb09de130423d85fd21fd13062fe8fa289033ecc0388077084a54cc08280dd1f42061c002806d205a03fc037909d1d2200ec132907503ea54b405f802700320fd405889a50c2e0a043c087a9042d061e013801909021942082c005007601e43ab8187020a13040028077084a01b481680ff24221d8c01d802700322544227847101423e82260c00500ee1094036902d01fe01bc84e875724221d5401d910f01260edca24907511424bda082c1870eaa1fd403b842701a202fc037806d0982404481785fd09de52fc35c86cf2066041480f44c1a8d201dc21380d1017e13042fe84e92a7613ba260c06b00ee001408c806d031e538c2fa88bf22310a5e0de853b0291061e03b84250842109c87f90fd0bfa01dc210806f212e109487e87550fea034405f807100d613bca5f86b90d9e51448658105894618dc15986a480ef034405f8071020a01dc7468187052e53ec88385fd29c10a5e0c3800500da01c403b902b020a057c01d84c1220e) (ReplayFast.packedGroup 6 0x154c2b48d3c9d7f13dca3e4ebb8a1e150420e85e49bb7172c6ed4eb9a81221ea75bc05d07ed3ad607392949d6750c47994ea789661b4272ed1f50a2d39661bb8c649caf0ddc62b4e4f96920dc45af4e4d81a607c2446c88d0e39392e2e185e696b70f5c8e349c785d60aa24e2d16d134d26f640b870327d526c643e8398935b07b42c249a78d3a50f24d2c1c101b1266e43d91e0933308a41544995800a25824c9c55d0abe15246a949918aba152451c498f800a23ba4c0c55d0abe2e024becb5b06e22d124bcc0e52619059e385816692e7017496e496b8d164ff24adc22b263125660db937e8f7306dc3dc495181be48e2492c7072a2524861da94ae923b3e5c7c4490f811a5282472c06728852386255944a90df06f443748dd83764df23dbc0df0f6d234607a888a9113126444445d180861742462c5ad290122fe07793d8917b00f4a2048b981c24cd2453c0fb28592286162943a8b3313e42cc489f81c24db244dc49b10fd21d615c887490d700e443544cb8926132a237c1cd08dd22662dd929c90db16cca2e485f838652621b2c3651191212e08794b890730e148ee480381de4c023ffc0dd10bd1ea634493fa868f04a41a34205859208123c8c055046d1dee31b85f68e9f12e43a3c2cd01b11cf626385e48d8b0ddc1b98926851b0a34346837306f6235a338c6330e9e45aa328c68d0d122382319c11b28c10a36146868b11e5117e2bb8728851b1a3446688f10d0e242c3198689120e0f54049808d098a117c3ff884b051a188a319c6330d0e242a31cc37511d118ce34588f30d12241c31983d511e118ce34688cd011a0de4476868b11e6024c230880310da1b0426381e91205181607185f68bf71bc419e45f7a7421cf22f5c1f9292d176e1b9837113c915e62d885288a7b35cc1ea8d9c890300e4240451f83ea0aec11f44f189fe168226ac6f32542184401a44cb876a114421c44bd8c8652a2240c0dd280201e2237c4b10b3a176a21ac68b0c26110c33e43ad8b6a544216dc03b27dd08ee3018c930d3a27120b5c42908ae01140708495076605aca5b87e724861f6c40483dd0ac213420b5c42908ae0114070854f0aaa0f749f084d0820b153c2aa855b1b710336028808880ef1c04301948f0e35009631b94b2800b034405f806f00da001403b8105004a03340b58427007610842129019207e412425e826d1f0e409406e823b09d252fc227904d0c6e09a480785d124da52d211dc0cd004a01dc0b5842700da10948248421207e44e472e918c82d701b40358e1b1dea108c20f8ef31dde44e424095050a6605aa066c06d00d60094082807700de009c00c823b05b6386c77384cd2a1a03341d083ad1dd246ac134851f1dca1cc492d86270c0a3aca16dc0d1017e009c00c842105b610d42748925019910d621082db01a202fc2dd933d084216ec21a842105b6034405f933d084a01b403790171f0a09a4a86826d201a0e8492d9022886b0b6ca9680cc85b701b4a348e56847717f42a3806d00d600940828077004e0064066823b0e4e06341368ee9086a189c1fa84830d3209a47598ee5051e239445382db11b910d60128077019a51a424042178eca1e9c10b42db8e061c64441879302d108ee03b8025019a0414002803b084a1c9c036806f202e1b14a348027003209a480681f504da408c07182af0e62531431383f50cda113c241862f1f0a090493685d0819b01b441c8421084a40f2012c077004a08ec0668421084a10d42f982db130110d60128077019a00140af84cb08690b6e00280cd02be01dc26588be819b001408c8077020a0094265823b25a61c9c03585850df216c429684ff0bfa17cc066841d1e9614ec97d898f083a0344035802712f211347a284530b1a17dc0d18efa819b17cc068806b004e3d747a381bd094214ec1d9898f019a25e42268f570b1a115477f81a30bed0336066806b0e621a4413686950d32266426a866d11ba18bc16d8790886b11bc2c3423b8bd604140128727047651a4265854700ee00142668269086a057c80285790a7a13c4319457982be226401d80ff00de17cc2bc83ff0a7642e484694490eaa494c13690e8886b04140129469099a1c9c11d83cf0996151c03b806b086a1fc444085fb0be63d7429d87468bf751a4266826900d63c2c0378f150e4e009c00c85892a1a147c398826d0742189c792925b07ea120c76245eb820a00943939469099617ac2fd85890a3e1cc4a6286270cd917ee012854704760f3c002815f086a1fc4440806f020a51a4266806b1e2a1c9c03b85f31eba14ec4ca899b0c721c622f5c4cb299601da29fc4f70a1d14f62a385ed117913ee41e85ec88df22fc490423b8996009408292d3047601dc2128025020a1b142f984fb092a51a4037806b0e4e09a439894c5090611bc313826d0cda3adc7648eb51d763b0c31781bd03ea039c1578093240913ee362802700320fd4a349524847701dc2658025020a08ec9698027003213ec1fa86670cba25f42628999080a26f227dc09d09761a2c8d2423b8a7a009408284cb047613ea29ec027003211bc93444fba8d253ac013809d09f600644ad83f289f753ac013801907e612ec8d2935a899700940c68104898317c48a3434d8dea15fa1a0c31f0e490336037806b0ce23c42030c71f09ee3962012c077004a10942138061000a))))) (q (q (q (ReplayFast.packedGroup 6 0x264485a4a7794ee16fc537533d98ae0e245fb5335870a0e045f7532799320dc467d419b8b5e066c2d253238e26077a086c5b52649042e085810d0de530ce37f8c32a637031406a81f083bf0c1c19c41d583be075298cc5bb272d4c4e2d7859e9f9b3f3499285af08991ee60fc87b8a603130c98050af8b8242ba987c5070b41411638d839920894c36596838916854c265c884c316fd4c061e9855d227526c64d89520a5df1a34972c5b50e6149be972926f0aca152c53752e59b5e29842ac8d4899e333c42a68cf10ace28a2937cd550a9e2912678ccf10ab6289a52fca5f24de15942a78d52a5bb27ac2b78b72a5af158c2b78a54a49300a492452d3a5a615342b389d4a5a72c142ad89d2a547334c2ab8cf0a53b11a4398528f86f6263a52fcdad14be15646a3526f9486152c536526d851e1202935c3bb082d474e2e591d2a4d340f438c514d828a40ba80cd0192299494e8ed8316a3a713e48e951f187b247c2924c01b0272403a619c7090e1630ca91cc7f7100d48a606285dea3e30f5c69c51d987b20f5c6974b09a3b22c228efcde10aae359a56cc37715b1223637f888c9dff499477f8892a0b7416c43c51db843a08ac01a51d986f62e6a8e3d26f09a146963eb8760a2ef039c35d82b323fd2ace1bd8ab28dbb1c3c17c86dc9fdb079406c486387aa2de239bc73710c50d261a4917696cb3fb45b243658b720d9289cc55d22711fce3f9884e96372c6c5da519793161ce28bec05926350d961b286e922b93f362dd8fcca2ef04d418c5175841e0c6a80cc377203145368a68b6aa2e74fb42f3516b8b82170c6ea515d825615ec294515b8b82170c531514d86f62b8289cc4c929853f5e27c85bf1fae49d2874c4c508b1439e0298138a1cb1c3427a946ea16b42d469e8555146d42e685c8d4d0a9e28ea810d0210b49438e2c08728a1c3131c2f650dd800a236a86dc0d509d1432e08981569fa33f448b047e7a4221f9a85cc54b0aca299285ac5510ad62952858c55d27ea471a7fcc4c71ff142be1e984c30aba476c29f50ab8b863b0a6a8c5490aba3542854c4c709863512852c0570361424e27c85bf23a9423616c86bea11721444315087818a1772841cff1283647ba840c4bb0b7a179283ec11b14853eae0d880eb01613e2600f803307e53e1e7c38f8896bf3c947d58b5ea0d313247f8504d9b7615a46a44c439886157460b504ba89a144a820d04119e541163808bd2930326045c08bc50aba2e824c0d045130215a45b9504596f2158c5cc50418ad2334a612cc250ac6304281fc63729753b0604a809b017a032ca2b4db9800a22ca4c9cdb913263b0481f41059b72264c80b8a5f020a36b26dccdb9208a41026dccda51b72155c6a050458a9a158c6a65043a05e427c79990d11fca43cc15d832102be038c93550419aca152c6ef503f9b5a15446a3503d8dfe1c143808c4ea077055419b460b8c16087c3165031898e13245b850258aa62dd2777d2750b7e3bba811c379151d2a6e54d837916c1408625885dca03f407c4f3855516e9407e2b5855113d9406e80d8bbd0b7e2ec280dc5c30b822e920fdc4c503f54066552837916d5405e2b685530ad228e280ac0bd018e07c2809d0130ab615bc6a650139476155c532500f812e02540d8500d8e0a1c0c5fc4fc18b723f04293500b836203ac0f85007891a03bc27750058e0a1f3a7e7c5b91f9d3ff62df8eef22c13fe62618af29fef172ca904ff3a83a0e627f8c69d0d793fb61bd837715b5165e0c885969f9f15ec7e74fd9880a24927ebc82b103a47527eac14506c640c27e8c81d10553f3e095852e9f9b1a4499242e985d209ca784c5c11e113f1e1c292649f133e245b646118e2a18443794fc58b9617046ef4fc18a5a04ac2c3448f8b6e02b41f5848e9f7f130c2f24dd98b9637627ded1750e313eee2d584ff0a4e4f147d9c3bd2929135638a84d49f6316ac27f8faf80ba01642964fad8d264f027d5c37915313e9ea36884e9f4b16ec8f84f9986f62c427c7c55d07ae143a7c3c3771f1d2d967c38b649f2f0f64a044b1b86f62c6a7c7c37b15c53e261bc8aa69f0f0de454f4f839f063e161bb837b15c93e0e554837916dd3c86790884e9ec7170c39a4f5f90a221e27acc2131eaf180c38091769eab0bcc1d74ebb9086207c40b870909ea170c75d4f4d8e2a0cf27a2c7010e353c9e25d869b0da10f2e1e483ca842b1e9c10a4f2586ee0dec56b4f23849e195a790c8170a2d266ea04899a9d4f129c7534e038b862ea26f2ce030a92379278dc3d9238925a600289689e3323d41b989309e2f129c2ff4f15813645942938529077a049401a4f139e2635842b78a789e2715a42b68a3c9e2303541ce4f0ba7e2179a3e6c7cd0b2d3c262e18dd09e073bec4be4f018b6e0fac9ee4eff8dfe4ec277ec34b066d3bee1bb837318a53bde0028974929f00144a74ef38596072e0e5839a9ddf20a49f94e5986e63962774c031004204e2773c37116993b961b88b529caf2d3c1b88b649c9f393c1b98e569dc70ddc770c37318b532c61b98cb09dbb083c4e34edb85de0aa276cc5bb264907560ea80d89daf172c5d34ed1832206c2767c817109d3b3676189b19362224a765c69d0ea51b6e36d85109d9321ec38f4ec5a3be3afa4ccc2eb13313b0e383869d0e69368e2e085c31b4526462b089909d83) (ReplayFast.packedGroup 6 0x56de0a9802f04a142d65d7811b14d92a2e545811b17a129de85a8a77150102ee07380baab6b1a34306867eab6716dcaa455b186c64eda9c1c6f9270556be19c833d039e4fcc0aa55ada8124f7a994c01f265156ae0719282ab530dcc50d55a78b6e0fa429354e38972538a4cdc3d313354f6625c84b1273d13569ec84d49de3018c77855a595ca2b7c4d38ae09de301940348ef0a50b4a1494155098df25422ad1c5c12a4152b61da843b295a0f7a074c04b01d14a9602d8526a3af471427a91d68f4b1eb43d787a50f864a92ad0c5b90a594dce1a29372a39b1a7438391ccab3f1ab49cf559d81320b34a72559b9a4631841c48c008ef7128c3bd559981ba01f2acbc4a9083156562db852eab2703e42ff559183a2177aa0dd41b0d81085e021828f042e1742ac7c6f912a5563601683f4813f00e404f558b82060522ac4c103032d082e105827eab0f12c4a52558584164742942d28505b9560e15d8844ab0300e403d557f818203542755577803a55daabecaa52af70dcc566557983a2056205dc2b3017555de01883f4aaeb00cc0188309254155ce04882ad05064802ab8c62f03ea0902ab7d099064243baab6c7e30ed555ae346810caad327c44f685c313f5559e07881c303e155960e1900aa8bb043ca2e5563809a04e2ab0c0f103e1557e00780152409557625286aa8e6b47ec13946a1888a4e922e3c6a10b8e1cd2aadc8110c653c5e2e98f170b3d4be607192f900f926f64de91c4aab30dcc55f555780ba08da77fc5531dfd555609a91e8904f209c39c55538b5e4c92aa8c4b10899275eaa889d70abe274a590cb0d164215844ee55518ada159c583524f8df6493a419c5cf032e1e64419554f8d3a5192aa4c68b2649514e34e9452aa8f13141ea95458d7a251c30d434985fe0d22357cea70d5e19f2aa1c855112955062628ff0a7d3269c35f837d27d154fe225859eaa7b06fc1c7952caa6f1a6c7d654539926265c424837d10ca514a4cbc997134d54ce1a191e8aa630d0c9b9552d81ce125c900552780ba51428aac49d092e12948aa4605855e1812a92c8491022188c1868514a463070404b80f924614ad607392b4a437071490d528b80c64a2aa91c6490bb153360cb94cd00f554760de85352885546e25094b6aa2f125429b94b6aa27026416480d8aa23126c1db8408841b09fc106867ca7cf00ec9f3531f837a4c7a278c5ab09e1543e84f832121e55436071807c8e971c243a59264aa0f0d4419b50f7a1ee18dc87754d3886e19f29e7c5b9279d263e4c7800529a5150627a8540a0b7416c76f55058abe3c2aa0dd41b0e3553fe84c853b214153f637786e706794f0e9e1807ca7d30b5c1d747b383ea1ecc28f423b8e0e08ea98cc0af263145762dc915ca62b1a549f445d181be1742462c68b11894c3e2d7930e924716ac491485f8212217a2f7c0dd0bdd08f6033823ca45701949154489856a4c52243c4890e5e121aa7ac42b007e01ea4dfd3e1137d53c637c94eb8b0a3a4aa74c69b0d79539e1818318a9cb03e493154e3858e50d2a70cfe51e66057c81754df8b824772a6dd0d120ee3e8c92d909ea9ab025404d848c81d303a405854cf8dde1b9c19d4a5594aa15bc69e54cd8f321d5aa65c5670ac628e2329c6530de5531e27b8514a98b0e044fe54c383a60e6aa5fc4a709d130ae4c0837719f130966128c2aa7630fbc9d854bd89fe140c0cf54bb81863932a5cc1c1033d52ce02d81389bef0c1c0cf4db19f8a36c46fb543ba87634a2a57c0bf01a213a2a50cb990a7e2eca8c0c2352301493e17f924e95230dc454852a3a54615342b18cd4a8f304aca3c50bd87ce140429650bb838a41969f781f091bf42ec46f9064a0cf430c86882871f453e4e87691010e66440a48ec91d217a3e4c1479066a8a3026ca285499870a0e04555549786e22b2aa47c12903e152061bf8b40a61f0674987546f8bba168aa36c2c1058e19faa34c2c104fd436e06090daa8bb07240aa545786e22b4245cc045117151560e4810f02a551461de8034a7f74fec638856319214fee2af93faa89b0dec1b98ac6a8970dd41b98aa8a893035c13f544381fe0522a20c2f1055150f62af8a14a85b0e24635538f867a4e3c19c4c25984a15a4a165229818248a2a1dcccf06fe3142a16cc0b1822157c60b47518dfe1d448f0515ba2b63fba633c37506f2319a8c0d18127c250b29ccc71527b21bca99ad335273150b60918318a8470e045ee5417997250062e18ca2a02f00ec03d5013a02e404a9fec4ff26254fee2b48c6aa7e70cf49f8c1130de54fbe06180c107354fb634186b104fd4fae0918034963314fc58c53e186020c0c01a53b187ce4ec29ecc30527b14ae602b92b8a7bb2bd4590855d16194f661838034a78312ac27453b1826a4dd29cccc65071230126ebc4c30bd936c62e18dd69b47368c6d8537f8b7e36ba9becc6706e62dba9bad47f06360c0401a536d826a0c729afc4f90b9647aa826c5b922ca00d40928528936316f44d84dcd9b9a4d7c8265367815e519a820c1290639310e2e58c6c97c70e041c28be29857310c6154cf9a082338467c855d1a2d410682085630abe33626e6cd791b9a1574706535f8ac6157c6b3535d8ac631b29adc9ef0b9627b28add15b206d4d661bf8a249b6336942e58db0a2b7057c79f50b5a2b629c42e58a649323)) (q (ReplayFast.packedGroup 6 0x14ec35493891eed25ce251849f12e559a606a80c10d7209b47b786bb25b23deab33c25d1d6159960718f6ea9db038ca765663856653b212cc2591ee159869958f74acbf0394945565d839e056ab26c03d2c99596e29b818d1ef9596607b92c4acaf124cb2ac3b5087553b612d8f6e84bb09747b842479ede00461368f70801706ec03283210016491492c87af0022091a005c00b001a53b28dec6bb01ce0aac16782cb1ed63db4b1d8f69249646f42e2565385560b0c1628f6b1ee607e4190949f848e1e2ca4f4eb58d763ad29f8c11127e14bce7bc845b1eed4a160a98f6485070ab414192f32509501629d9404aca31aec170564f874e3dc2b26cf7104a63da2b18d6311ed1592e21284271ef617c47be5625ac4a3df2b24c1731ee1591e321845aac4b05ec7b85613892a124c4b9c9731eed56de9c09182a88b0f0c8c153bb82ea49f2950d2a127754b860878154866707d415780e7097212cc7bf83331ef1461e0bc8f7c8667024c24a80690fea461c3f692432412491411f81bd03720c7c7b292e11ecd003e3fa80691ede039c01e807d0eaa48940078f6b055e07d4b1a823f1f020c7c25c84b31efe3de4a2281bd037258947b2400f8fea3dbc073803d00fa1d7c40687550fca1244007862f2c5a3e0425c84b31efe3de404995110a7614cc7b28f7d02ea56dca2e83331ece3dcc0db9612801f124407392971ef212cc7c086bb001e135ab22c0f1282a3ac43fa803d2c8550160ad8f64a47b004411f5187876e126ca88840b230e3e0431b82611ed5461eb22923d1eca070c8c3523d8a6e14ec7be8f7f03164bc42f991a30b02482e2dc9404a30f03c40b8815528ba056491e801d1ece0c7c16382d3059a0b448c38f6f1ee63db47b58f7b01ce07e4905564581aa12e47bf85330a763df47b2818b02aa00748cf564381ca01f23fac425084610747588f7d25e23dd22e2c28305c10cae1958f70801f10942518861252e10340078f790b8a1fd47bf5641864e3dc2b1fc0670eee48143fd8015087d4e160489384ac7b1c947b344fd848a46cc912800309f958eeb1a9632ac7318dc25192430f5e102cb1bc015004958d607382bd084a1dea42ec28310b947fe1578067240a47fc0f981f9050247447b656339d6258c61338f70a69f46b47bb5295800600344964973a35a3de242cce350e611fd624a929510b21fd4921880508164ad400a83b3089e25cc7ba529585661aec24a86a492e70acc35d84952b0e16747b381b7036a3dcc7b289731ed618dc352934f048125ce1998205a6623dc2007c3b31eea003c1d882b30d76039c24a80690eee1dd494a87d30f7a113c35286371ed625cc7b491f31eda08141409176ac5b3dbc15980e7084a1dec7b5962d2c5f094c7b8562d9ede109415986bb01ce3da401e807d0eba1f14170837905c558ae12f8f70ac5305647b8962782ee05ec75884271ef94cc60d99330ac4b32f47b35623804a3ddab10c2711ee1587e31b83b30946103ab0ed61d1e92109489d561d883a10847ad53d7a6fa0dc49eb559b8ace15b46db4ae395c60dc456754c58d260bbcaf34b43ac320dd41bc8b429993566c664837f189d52666258d1f06fe330a5f4cbe917fe0e2462f4be9870a0e045f44bebab360e141c08bea957752645568abb07122b92a4cd49915720dfc5685359a8764d64519543ba98a283299ad3352875586e5fe838918b92c861b88ac093af275c590561986ee0dec1b98abaac2f16ec24256158bb6283c1bb89e29fff58547ff84551ef5585622b84511ef1584e158928aac2328741b989f2ac1f29345c6c11b171958360e18154ac1703fc91542b781220adaae0d5c11d554ef602b86f70df24ef2afcd5f9054d5826072842f09ae4a2403d55bb80ae56eaa62d4c513fd581e1c0838517cd58161c494d6a8470e14a114c99985a32641bf8cfa9a0f329461a837f1a0d337666e837118e9166e236859b2b0d580e00f960180660fda2f4c82f0bd157fe09a85b9201d57f6094900e8a2313d42a6851091d71a544754999868a47a2475c5b707d2535246cc6971331233e46c88cf06ea23aa46cc37306f62362afcc01b005657e2afdd2d306f233c2afcc2ef046d51be06580c70136025ca3742b7856e48aa9aac68d26a957de34c9178abeb4d5c3404fdd82be3f72a3bc49b28ed57ce34a8ec0abe317742d485a4a8bf032c064809b0132517aaf7c45b2606122a184c03300620c22af6d1fb055157ae1129040abd31a4c99254038d2e500a9a0c09901364d02af3c2250545579637b86e10dbe1bd4336825b0cad578e259931cabc349dc3ff55df81e24c1aaeec4251ccd576e32b866cabab45fc3e455c1884a3a92adcc0e501c63a120a5c0ff0295090e0fa8242a9970dac2c94a5594aa5704adc811b29965752aecc07f2baf4ac4a8855d58dea29b2ae9c46b01de129c27555b9ab721becae8c5630ace279a52ad5c114a9289e1bb8a2694ab1bd437c8a551b59483e907861aab9f10b42178e9c9d130af41578e88ab9b07d4ae5c2af048157261348e22ab8f178427654f981c2544422994f8ab8b06eca2154f581ca53d2ae1c45312f157060f195bcab7f56fc74d8e8b084e09c471355bf883e10b474682711c5156f637a86f91325379637d86f50df2260437b93dd042637946e055bb8dee1be495755b98dea1bec4fc85651701) (q (ReplayFast.packedGroup 6 0x8fa168c78b0bd509763cd87af03f20936190823e82ef3dc40b98177049a3e041688f6b04ba0b347b69203063e1aa40ac425d82ee09347c082d11ed6043c7b382d31ee60b347b6836d03f20964451424d82ee09347b782c105863db47b5825d0f5a102c317924a881709743d68177049a3dbc1618f6b05823db40fc962302ee035c20a425d821e3d9c0bb824d1ede0b147b982c11eda0db41618f6b03f2096442d424d88163ddc12e8f6b02ee035c018824d0835102e12e8f6b2c423ac4031810f1ece05dc1678f7305923db4b3680fd09462562195d66d0c6e5454b18425d80620cacb36825d00ce043c7b3808f04b249140bb80d700621aa42098f770c6e58e48d9831f2c5109760bb80d70186043c7b38113022209640188023005202cc0dc81b71efe3dcc8d3962111420b3c7c08eb11ede3dac12e8f770ef658d4210964b1ef63dd49e08465274a564212ece35111d05de018840b02ee104c7bb417782ee3e0401480230d52102c06c825d1ed6096406d9621282a0cd63fa877b1d6105de01480230d52102c06c80db02ee3dcc12e8f6b00ce043c7b3808f0226044412c80311c6a1aac7bc864b066a13943798679073e3db418f81f924061eb43d7924d0fee491413c81930ca50cd63548177066a3dca325ce350d52044408981771ee61aac7bc862f0c9619547bb46ab8cee0cd437946558052008c354840b01b2036c12e8f6b04b2126cb1094150fea17dc75846538c1a194a19ac335073d102e20596211d62038c123440b82ee3dcc2058f7106524cc2205c49104ba3dac033810f1ece023c12c801d0eea49143bb920924861fec32a8f810d5612bc2538f771ef618dcb1b8491018a102c43084231d62461c04446ab821e3d9c0478259092209747b580670eee1fec32a8f791f021244047825900ce1ddc3fd924524861dd441b87a90d5616347bf84b509563ddc7bd8637076e1a9420584c508751aae2488031003a10fc21e83b5089e0fd47ba4655892212dc25c84b31eee3dfc3558f7882ef09747b58067021e3d9c0478259036e05dc0f58655092212dc25c84b30eee3ddc7bf8f790ff61aae2c6887e8cab05dc0f5810f1ece06dc12e8f6b011e044c08882590d5238d432a862f0c963ddc96d8f6d0d5619ec7bf8f7909421634b1f52db84b207e41b6924b11471eb442dd24d04f11aae33d95f10bbd195601480230d5203640bb81eb021e3d9c12e8f6b0062139435586551ef11aae01881770d5652a47bb81eb021e3d9c0478259036e09747b580670052008c35480d909ca1ddc3fd83b70d5210fc3dcc58b0bbd1aae0bb81eb021e3d9c0478259036e09747b58067006200a401186a901b213943bb87fb1efe1aac7bc858d0ca710fc1db86528d573d9c32ac0670cf61ee47b644e589ca3dfc2508653a9523dda272c6a929523ddc24a8f7b0d6e13942ee464fa82a03620f5c02300521aa406d967101b212b47bd4177821e3d9c0db825d1ed6096407e802300521aa47c0817701b659c406c8f7b095212ac7bb8f7f0c6e1ccc0f5885b2ab907aeb388f7b09563dfc2538f790b1a1e740cb41779f0207ac0878f67011e09640db825d1ed6019c3278775106e00c40bb8f7f0ca618dc20b8f768ca71ccc12c955c82ef193c01893451eee3dc412e8f6b0c6e019c0878f67011e09640db92450eb2490c329957902ba05dcb1392db1d61194e12e8f6b0c6e043c7b3808f04b206dc451464f8946127c97941eb9f0209747b58067021e00c4354864f0dce1c540ac832b0c5e3e047b381b7011e09640178775106e1aac3998f7f03d612c49ec86850d1a09fa0f5c02300521aa406c81eb0bb9193e08981111c6a1834379432b8932128c7bd91831eed0976195825c8c8b0984b268eb084bb044c088802f1c6a094412e8f770c9e1954379425d9c6a044c088802f04a219347c0810f1ece0964329825d1d6253b432281b91efe12ac7bd964d84b658b2322ce350c9a09747588f81094601a404786452c99194eb33802900461aa406c80db1c6a044c088802f04a219347c084a300d2043c7b3808f04b21914329964dac9a47f2329c02900461aa406c81b91efe5054a1a962c8c8b1aa40ae815884b30aac3298f81005e59d412c864504a15906354931f029e3dfc29b85dd0be63df212cd67504b23dbc15896408ca7598cb3a464d8c9a194ab3acf6b055e3dbc15d8f730556486ab39c1bf26620ca47b9549f857a14ec31b949ea4c7126415f9244a4af0b1c931487782ea495a3b6d2090bd51aa6b35876d0d523dec43b8f7701aa10acb30476d8d523dec3b684931ef221dc9a7566f804202223b6c6a91ef659c4b37962b1ed606ccb1081c1038a3ac47b38f73011e0aec3b6567181ca59aab37c62f10ee3ddc06a8418a5b701ec004840a90ef21dc96d5665883a4d4a43bc6a91ef61254b158f6b2c4207040e381c51d623d9c7bf8f7301ca14ec43b53899ef218bc22d46a9acd61aa40e28f728d531aa496dc1c31ec91aa606a80c12cca1aa49c492db1f015996b158f6b064259943c692092c563dac19081b32a96147c0718f6904ca3dbab36c0e32cd758847585669a6563ddab32c1c303823d949138f66ac8359047b946a98d524e260e194188d5325cc03181c30382071c0e28f651ece3dfc7b9962b1ee23dacb34826d2cca0afc399808f036603543bb88770fa6) (ReplayFast.packedGroup 6 0x1e3431b876c8287045c0018f6b02ee3d9412c80fd05a60b347b98f6d03760c849594115822e000c7b581991efe00547b381771eca096407e859d1ef2024c08a81431f020b4c7b981bb253d050e00a8f6703323dfc2ce8f790b16045c0018f6b074e3ddc31b92ac822b035c08b81991efe05dc7b280fd016659c4b368f7b1ede194c0a787870fee045208bc0031ed606647bf83a71eee05dc7b286a90a6e3df408b96712cda09747bd8f6f01ae17c432982c70582175c7c08f6d0c6e17acaa68114822f0e9c7bb81771eca14dc7be80031ed606647bf80151ece008c014811703763dccb1085f306563ac47c0814325763decb1a8f6f286a0eac98d965b1ee1050e2f980d7033a468a08bc0031ed60e9c7bb81ef1ee6045c16282cb05a63dbc7b68f81012207e481f4117828605dc7b28117028a0c7c0f78f73074e3ddc0328259248a1d6413180031ed600547b381771eca019412c802f270a48147b681f523a21c947b4829305020e849008f6e84c71014040966a822f0e9c7bb81771eca14dc7be81991efe045c1958f8083df0e9c7bb81771eca000c7b5806504b20c8408b8f81098249143ac87af03de101428f840b2c663da20f7c259000646cc7b54117822e000c7b583a71eee096431b91b3028706647bf80151ece008c01486a901263de4258859d2452036208bc1991efe00547b386a901ae045c0498f790b3a177a08bc0031ed605dc7b2806504b249143d781171f020b349018f6c822f0e9c7bb82590c6e091208ac0151ece0e9c7bb858b0b3a226c7bc400380060b247b6809104b20b0c7b7966d02ee3d9403282cf1ee606ec3bb87fb01ae06647bf80151ece0e9c7bb81150a6e3df42f9846f23463de42c5889a822b5884758800305863dbcb3681771eca0b3c7b981bb05923db404880d703323dfc00a8f6704b203f435487e9283217cc0ce85d6800706647bf80151ece045c08a81771eca096407e8023005200bc3548e3504ba000c0a18f810c9a130425c825101b20c7c92c81bb1ee617740f7839a8287098c1308eb1074e59347bb400384c60e9c7bb80030c8a3e02001c1771eca000c0a1814503323dfc12e83a71eee019412c80fd098212e43b991b52c81000eb3383a71eee05dc7b285371efa098c0cc8f7f04ba096407e802f00060b440dd8f7306563e0490d962c80070e9c7bb842503323dfc00a8f6700621aa404980031ef201ec258859d089a1d7c2eb844f101a178426842d180ca48ac3bb923b063e1fbc00482510c5e2182131c1991efe008c01492bb1ef5097601180290d52036cb3880d909563dea0ccc19903d758ac7b5419984ba3dbc1d38f7703d63e0431b82d102ee3d94354819904c6192a168c3a71eee05dc7b280fd05820b147b68f7306420b4498f4199874e3ddc0f58f810c6e05dc7b281bd0a7609640cc41eb84ba3dbc0bb8f65037a0e9c7bb853b04b203f435482c703d6130492c8263863e098a12ec25d2cd5139631b819884bb59b40bb8f65037a0e9c7bb853b04b2066431b8f8104ba130604880931eda0db633d8f7884bb05dc7b28259037a3dc41d38f770a7600547b3811501fa1fa492c815d28320c7c19087271ee60ea44d54199a752557c2074015833200547c0802300521aa416381eb245e00547c081771eca06d404783a71eee019412c8491096612e425687771ef23dfc7bd87ef076e14ec3fa840883333dbc0bb8f652c563dac12e8f7106423dcc18f81990d5222a212ecf6f03320e9c7bb802300521aa412e8f6f2cda00547c081771eca06d404783a71eee096407e92590a7614dc7bf8f7d065712e4968425d892212543274199acda00547c0962b1ed605dc7b281b5074e3ddc12c80fd0d52035c16982cd1ee63db41b6825d09ca0664250858b0bbe3dfa00ad62b1ed605dc7b281b5074e3ddc12c8637094600541958f6f2cda1e2c19086ab1ee50cae00a80d7074e3ddcb158f6b0c6e05dc7b281b501fa1aa416082c51eda3dcc0fc965306da0c84a4f853710ea1e2c7bf8f7d0f5a59c43cc8f7b0982066200ac3a71eee58ac7b5863702ee3d943548679002a59b43258f6f04c70c84b278f72802b0e9c7bb84a32c563dac31b81771eca06d4047806504b21dd43bb92090fde1e2c1318f6f065600947588015000e103c0a291fc84c705dc7b2962b1ed63dc41d38f77094606d412c808f00ca1dd4904863704c652d47b4478b874e3ddc25181771eca06d412c808f2c563dac31b91b28cf30e9c7bb84a32c563dac31b81771eca06d40478259063e46cc325c3a71eee05dc7b280fd004600a435480db2ce203647bd84ab094e3dfc4378f7889cb05dc7b2808f036a03f412c806524450e9e32583a70c923daa1d3c1771eca00c41d381bd26723dfa1d3c1771eca13941908f7304b2192c31786790d560c7c3548f710f160e9c7b7478b8f1612dc9a5478b84b259b433c864b0c5e4e147b681771eca13941908f73063e20dc8ff878b011e0e84b1e48379f0200c435d91831ef51e2eb3691ff05c60034a7b87c28d570b141658f6f1eda59b49c246798062124420946559ee64fe47b6465382ee3d9401180290d524af407d8f7325560c847b5464b8062105a272c031082e4d2c25a8f7f02ee3d9424881bd09523decb388259095e3de404980650eea48243178649048a3daa205c40b00f91056a86840b800e)))) (q (q (ReplayFast.packedGroup 6 0xe0038015000e036cb108eb100c6003c7b28f730376000c92287af108a1d5406282471eea05dc7b583212a9646cc20a81930c5e01d416485d91eed05de0078f651ee606ecb108eb100c6001c06d8003108a1d541238f751ee2094c0bb8f6880073dcc0078f65000e02fc0018091012600347b68f79040a3da40ff95271eea091c3aa9225049a58bc7b54247800e5884758814f282908160498f79001e3d947b980072c563dac190851f244a1d54b22934e83df17cc2374177800e03140bb4193a82a001a0bbd6452a463dda00ac0f71edd003e00186a90409001e0078f770326001c25a832b1efd001e0078f77048e58ac7b58193000e3d940dd8f730d5206d47b3809700e206f47bf91a71f0200547bd86bb27f23db4157966d03de1d743e285c51ee209a47b44007802a3dec0bb800f1eee091cb158f6b055e588475880030d52056c18f81ef0eaa489411f8245000e18bc22d85d91ef20b0c7ba41ef802a3dec0078f772c423ac40a79660832700547bd8177001e3ddc123962b1ed60abcb108eb12cda064c7ba803f08564a2c94a80932711064e0078f770776003c7bb8413002a3dec0bb800f1eee091cb158f6b2cda12dc2578f811ef21aec04984170c5e07bc8ff8f72829f00fc2159642802b053c0078f7706da0ccc7bc8f81001e3ddc25486a900e20e9c19a93f91eda58ac7b581f902ee091c157800324961eb43da924d0fee1f4c13c86a50d7213ac227843d0b16064c00a43a786663de4049800f1eee12a40bb8071048e58ac7b582af2cda1aa41d3938503de19521d3c00f1eee0db6317959683df05dc123962b1ed60abcb108eb12cda018c00186a9240a46cc003831f064247f40f78f64866b3dcc25486a9037e3dfc2fa85dc8667003c9a7417792e63e040078f770173190ca17400f80061aa400780b902ee0816b248154834b0c7c00186a902ba0504942400fac563dac0078f7b034a58847588247055e0814b3685f7084e3df400186a904ba3d940de8f7f09564b4212ec17502a90816b158f6b001e3dec0d28247055e5884758966d00061aa40bb815b02aa0c7c0ae84fc834b18dc0d24177801e3dec0bb81a5829e3e020bbd6211d62091cb158f6b1eca003c7bd82af2cda1aa43bd84a309ca109c29d8f7d1efe17c48a1400f87fa091cb158f6b055e5884758966d0d5258d40078425092a3e042fb862f02ee3db404c82cd01b201b47b281a5113a018c422924525161dc43aa87af000e02040a2823e834b06ec0d28f7282ef58ac7b596211d62091c15784952cda10942fb862f2c6a3e041fe800f000607e41028f7305a605dc0d28f6526de025c04d8f671ef206e41db8f7f277609743dd87f904f2064c21f41a59c6a06d40de8f671efe4d1c36181a50e6105deb158f6b03f2024424a96211d62109412382af2cda018c00186a9108a49143b887550f5e020411f815d028a05da102d62b1ed607e404884952c423ac42128247055e59b403180030d52081442292450eaa1ebc040823f02ba0c840bb4205ac423ac421282472c563dac157966d00061aa40dd8f65040a08fc9128755010205740aa420583763d9418f820486570cac7b8433185020b82195d673037a3d92168c46509d50b262129642858712ec2158fff076a590c149c75504c71f5c21d41ef82ba054a08ac495083a4c12007cf771ed604547b4800f1f0258d4b354115855e01a4b38849100061aa4b1d8f81096612e47bc8f7f01260edc3fa81150eea211492292090eaa490c2049405063e102cb19411580061aa40de8f652c42045475895110fda1fbc904875f0102102c0ae81ee801f0b5c06b86a90666003c7584207840e0cc4128425d855e59b400186a90eb21ebc040841502ba50640f7c31f02a50666303862c829f00447b7814f1ee105de0aa8f64829f09647be80f92cda12b40bb81ef1eda1d5492e8199029e3daa12cc0f90d8e12b496c41efac423ac425680030d52151c0f7808102ba0554a0c41ef885a109c7ba8f770c8617620ccc0030d524894901831f25da3d941908f7305a60ea42444177ac423ac407c84ad0d5238d404c82cd2b3a4b1403880051eca3ddc2668f7d283214dc04092b12a220db20a7c6a900de544c12b8f6d23e63da20a1c3bb0979045e27585b309dd045600186a90a6658940aa40238d1a0aa200ac19f1ecd002e07d925680070e9c7bb80151ece000c250849b092a3dfc7bc8f7b0b3a462a001c02300521aa40cc8f7f001604547c084b901b2505400581151f0213040cc8f7f04ba045c0018f6b074e3ddc0bb8f6500ca096401180292c42538c3fa8eb11ede1dc40a187ed0fde48243af8415028202020a1c3a71eee000c7b587f50052008c08a8f8103323dfca718f6f2c423ac4302862f02ee3d9412c8065022e002c12e84c10ee206ec7b993470d8612e400a8f67006254442048f79076616742268f7508da216208ac00b03323dfc01180151ece04547b792c91ef60e9c7bb80031ed6097412c9621066904561d38f7700063dac0cc8f7f0016008c014962125763ac4b1a8f7a8017045c0018f6b074e3ddc0bb8f6504b204540a781431f0218dc0058f73058a0b2c7b78f6d237a492c7bd87b50fde511cb0f8f79230a3dd20a7c0d7022e000c7b581991efe0e9c7bb81771eca03f405996712cda3dec7b78653058e0b040a78f811eda) (q (ReplayFast.packedGroup 6 0x2c1a8edc6f10a02140c8ed93d0a6970f64790864ca663404c5368d530ad6377a98fc5330a6a40d2982c60329114bce2228006a5db216432b52ebab4e1bb498a52db8aa213e42df94c0a5b31c1c2e08738a46f174491b87aaa5af508c63d52c58abe518a95ec01b2b194ade21b8594a56b12cc2264fb99daa058c7dc42a1812a0a82959c4c1059e17ea958c05d256d4aae1c2838116554a7ea408b58a52f0dcc63c5295870222325f4cbe929314a16088965c994b2ec41b98ca4a4bf0e24932525787124772925cba9247b0dcc64e4bbb86e62eea6ffc6f929a13146619870f18a113566d88dfe82a3054426a4ebb8a963aea7b1c7091ec53c5e2d48f16a45f126495a46af8d0e1aba914c49b2a15488e22896569eeb16c47ba506f8dc241ba783c0fb1e0d1fd603587f4a4371254b3252198d32536290bc18511152d0e1408b42801f03ec0074877838621da12ec1c304b948161ad95eaa4070374ac051ff807256628fec1712acd474e0b0951ca37b14cca8d51b38d2651028c3c6872b3d45de18393f2a2eb1a1c9f64fcd8d0e3f328b9c49922ed3c5638491d294bf16e478a4a399472297a308c3050c21457e1dd83c50a5944d62548dfc9a97352c6af85c31aad3d3e8d6937109151d1e33e8683096e1d1a430c1b52b15060e0c188d086631e243d7923d2729027e143809e80130cc40048fa2866307d401292250eaa0af402182c91e661e9413790d0801307d401287b50fde18dc08a90ff0f5e1f0c15e820f0472218488884710012434413980e70d760cc4074486183ea00943da87ef0c6e3d3c3d68069076e4a5c799886123f53d3e0fa80250f6a1fbc31b808d01260fec7d191110cba1984ae99113022a43fc7a3c057077a11c41fa4861a37205c47f2902f008e03fc39f40098c6e52d4912875510c200241648f4690c318dca5a87b50fde21847a3c26f1e650b4625382d08bf71ba42fd4415882a3d0eb0e84270846107c7a34415882a3d0c21684291e9d3d0e89a842f1e85105620a9136a2af540488350b98b6215dc2ff506f8dce1bbc3bb503fa2ea188a7ffc3d90abe56b275cceb90e3d3ef616b84bb0d813ede3f9915e9f03170ca6b4f7f8d264e0a7bec3891d953dde0a28f769ef71704a6b4f798e0654127bbc38905fa1d2a7bac5770a513dae7b58b5a9ee7524c90c85289ee31a649c14f6fa83a1c6a22ec43708b93bf61278efc9edb1a7438387369ed73b3c30d4f698c0618ea4cdc5631335105620a91489ecf564c27585fe9ecb580411b4f1b811a018c06e95389e0f12b497547a583ea0a3c06f80430f4906be0d793fe9b4b180c7619543124934f6341867d14af0b3435b47378e6e1af21d3c69d074d28e651c855725ad28e651c855b0ace34f251cca370a9a28e24c8c9912172350452b85591b493b6e2db85269d63148c4374e358122497a6fec5fd247d37ce07b81f0952b0dcc54a4ded86124e026e9c05b0a46470c09c4cb184e60b3c1284bbd83d216024e2c35913570c5c375872892e72714423492d86e62b3a0ccc689033122a61c48ace9147228c454854915d522a657488a38aba154458244d3892a134a44ec04507ba55b4050489b83d61bb4350416980ca018c0b4488fa0c241bc190900890ff2f541b98cca90eb127cb2a486f80b63ba41fb485b8072010c0228f0690b34e042094837862a50323fac0f1290d1fb61bf838919c51f4e08093e68f431274a08479d812651da3c5c6932a111dee304823306691dde9c0841686db08cc397836d22ae0c6a3bacbe317f11dce2e091728ee31a0c15384b3294d1db66d88e0c8e4b1a2ca8f46c99f7a188a361c03304fe0b3421a46ab830a2342354c35b20811a96384898b1ec519e626386bc8cab21243e3948b0c39194e34982271db5193e35893508c9b0f6430d464b87d62292322d53100b254ca31fc22526e5181634c82a88bef026c25894328bd740b47f1815f1e61177e65683731771175e11e8bc685870b0c64d45c58b7e37b228fccb1177913f66e985c31be513966fa916b1bf91336a7084cd1f6e059477544cd82c6058476944c18dd21bc419d4489880a18fa236c40b207510fe17883ae882b58742158f508817096c1d743a98d261a6427543a78c0655121b6c3e707de14949ba43418606048c9ed43358d2e18b2199c03d12590cae0f08c5c864f1a2c33e42c386e62e9a141c38905fa05142ad875084f3153478d42478dd61ba4123424d86ea2d3a123c1350636083cad083cf0c4508f61b98cba840b074c2ee41eb888a4da20d2c231026e0c6a0c9c69926cd05de1699438816b50ec9ac83850712283a00ac0ff06421eca008c49701c2114c2c681970f421e743fd876708720024050400f858e1b2417a400d8d6e12cc34140078d164e7a001c1eb1ee2000c157826d1edd000e00380032c265052001c00d1ed6000c00380c30d523dc419388a8801b000c7b883a92c423ac435480b51ed207d400380db0186000c0bb8755244a08fc18f800d00223dbc1418f6d0482003c7b280150e4a08f40da8f66801b02d47b481f502ee1d54912823f1ee2000c00380db2c423ac403181a5108a0ea40064177816a3da4b108eb1007a001c0629415029e0b24b348f74816b09a47b8400d8122023c0068f6d1ece0d0411f4015801e3d9400380db2c423ac4048808f016a3db47b38341242d) (ReplayFast.packedGroup 6 0x2bd2a38c37317b9516e60b855b181951461e7941ea7e7459429442ed897653a2118c52d27e6140c2808231044200d2173c2e705da0362a1ac5b9278a14a428193eaa7e3231c34250fba7e243ec22984511f3543ee87d84571f3d4fc67d0910f08aa43f29f5d4b903612af62dc93c50a5214bc281850129722af29f0c1e10b0d4f7e2c393ec92d325a46394fbd9f7a2262852d57507e92af685283f4936b26d455e4fff9ffe31e2812d02516f13eee7dd93fca7a75174ab252ed8dda1bc497653a39dee31e2002c00527451d3e002874e934b00144d25389800a4e228edc00523b5054600281508e8f00143a3436d800a0db23bdc0050ef517de00285f68c9f00143275233800a48ca950c00525414ec60029526801700140054177800a05da7f6c0051fd94e6600293988c130014304534f800a5672998c00529c948c60029230937f00144df41d5800a075297bc00528a146060029180a09b001482652c9800a4f8295dc0052761297e0028a5ea54f0014a435293800a4a9a947c0052869228600288a0a4a700149495207800a4f4a8fac0052575256e002895aa3e3001496440d9800a036201ac005006945960029164a3df0f6451a517b95ea2b9c13c8aeaa2a71bec47150078d1611142d69007239d3ffe1b88ce08c9b1b5c3264fa78d324c9236ac3d91ffe1b4c36a8fa70c35446e7cb93dea1bb159c4c150a983c2041277bc373170136e621b91868b2f02bc98c81b1086e165a569c37716f52a562dd954893730dd454a49b586f62d124cac37d276d263e34589c0931b264c0f68a38931342a46a049839f2e3b224bac54d18d925be0d5831c92d30dcc5bd496792ce0dd41b88ad292cf2af41bc8c5292c32584634494f929e31ca4b0c37119a1253e1b88cda925303bc275491989721772477cd4723e235b246dc005271254fc01a48c7800a454a461c43710ad22ce002925290fb16b497d486787b2334a27dd34f266107ee345917b27ed03461f18eda817f14ec903406f800a04c49f5406d83f61c6200cd3f102a90016002894f0032263c1ac945b017d00664a781e9129e0064175806d06ae4a3c86e406d92d23bdc00c894f05e6530416b806d118622cca7785690d82219c43e91e1118d01b60028019129e0eaca6089691dee15b4036806f066e24642c3806f00da510205fc8db06ea24a2035c3b307b900664c788ef003201aca389387295d01ae4b4806b129e0d5c0378273045a006425d80bf137226344ba855d290613ea05fc06b129e0d5c0378273045a25a425d80d1017e13bc330896112ce17b24b0c5690abe25824b3c83f10fa20f440891ef0e3225bc4da89890daa3e3a338c233055101c6884909f004f18dc88d401991de253c00c8357131d00664b3867100e201b40358027003253042c3898f099a0c7418c88b30de208b420a85290b6e0fd24b3c671026a263a338cef70ce24bdc08c88ef12d200144c1896112ce1c0c8fa8c8691df07a44a74671929e00144ca836106ae36e4477867112cd4bde036806b29164bdc2bf818ea5ef522c038806f00da01ac2c484cd116609cc97b8414a91701b403594a7000a22cc26689ad129d16462288590a7e7522c18d53d1826a4fcc9e854d7826a4f443788528828305040df9458a9a31a449ff54c183c2253aa2dc94f00de01ac175945a9ed70f5c3018f6aa94f07b44a7549f826a5682a4cc5a911c5524e24a8408a9171bc429654818d2e4e0a9cac13527d940e69ca90388c0b02bc3025447a88e2052a3bc0b300f526f62a689bca8b7089413954478c06516aa20d50f205d50ee09a95a10de20c624c1d43b0ac6155c4c1543b92ce15344b054398c0613d438683d7241d50ce30184050c36270c492494f929e00141b88928a83b1a4c9ff54198b6217faa0ad395206d429602d90a49e17170c785541184ae576aa02c67d0d060b3410553f9a7f231a42638c76a7f3130c2648c88a7e71bc4ad053ed8b7214ba80dc4530ffd269604b89a49c0b406c7028bb28177126405d4f95a7da3e840738f94a7db037c07090cea7bb0dcc5604aef95de4f729f3c3bb018a104a206c4a308190ade07f82b6a75316c429753a3a2ca14b29cad3950a7614d48935395a25214dc89853898a0e141401a524f8792493a9c2c4990d76135a15bc1bb056d23260e385fe86ab0d5438988c8a6eb0f548744e139c02378c2e18e12a6df1a3430a827d0cfd4a6e2f884e69fbb3f747944f1b82be3c6a903d21b27464e4a3a7c0990e9d46fe047929aa34f14d443050819a6a35fc1eb8d949daf030406a84ee9c0b3b5c5e34dd99bb23812835c5c10b7e355275ad1cf21024fda451d3dd11462bbe2b1855f15dd237e27486d0913746b432b46738e5e1a0a2e9c6ed0ce61692144c1910ba601ac07891a705121b8433993b28feb126475a4289832201ac07885d3234e16bc3fa809b02ee226c33f868d0e9246e47d5428591be0a14144906aa34f16bc3fa81c50b4a1bb434282d302ee481ca3747f5819611242d185a5234e1bb434245d38b5e03c403580990fea11242e985a30b4a469c37686f109fe141c28287250cfa1a343a48fab006a05f4ab181ff237e4c6a2e9c5a90ba6168a990c0ff2642489a9b3c39521e14d668db8860a6a30244156924481f703ec277534fa02635942aa8a428013446c83b91132212002484f48a39146))) (q (ReplayFast.packedGroup 6 0x59a695c3d31b2d2b7656e83791a552b261e98d9a89170dcc1bd8ac8815302a42454a1186e628426a7c5030db52c2e1bd8b0a9a9b4e242cf4d4195460dd45a94d3f86f631d61b98aca8f8f1f1c552837516a91f1e1bd957a8db708bc10f8034861f1c7443d88110f8e1b6c18746718d2e19c2271c22d26e5136e27184db01b12bae1b98c7495d32bac5744adf95be0dd46304d2b86ea317a670ca790abe2962310cecf0c4133661b883791595335e1bb8bd28b5316a43984cd59bb237c2106c20d0d01330e060908698e71be427f86f298d301342964c438df245949cc4af386f22b1a194c2ff065205540848318826f04dc5794c138bba07342d24c0fa54a14a2606c6ff0b82472a5f9d5d125b92bb627f8aec97bb0dcc62c4b7b868655525b5c5c31ef12d9e1b98a2095ef2bdc1bb837116a92d461b98cb695ef318c1b98b6a95eb0ddc5d64af3824e00d2578c37319852bbe1c9815495db1be47d8820295d70ddc1b88b50800b04940024aa196a20dd45504ae998be0dcc5b34abd86fa465a557c373197d28061bd89809313444c413c9891a5506460c881671ada305c63c8d791402359477b88271a8e16e48a9482785fa0e244138d5d0b5e5074a4348278e16537c2e084f71122209c41486031d7e36e46b84a0183d21d160b38ffe8c3355e481741678322059c123c5b90df2238a0b3ca010e8a42a40c887452baa280455e8aeb048e07840b38619155e16bc4b64aafa3c221e48b6887b15d22bb492f8aae95db28ec1418d4c95d32044a0e93ff0d220dd48bd8ae8848f06443a295d514022af4575870518e231ac123950495d71c1463d8dcd1ace1c74441837510862bdc0eb81e50bda12ec3278fac957b280460c86ff1822302ca8285c318192abe1b98b74940307a43a24975889619f24b6cd4b0b82172c6a64965abfe476a3a2c7ed0e8a25b44b2837119b23bfc66a496592ca06424b6c1910fda1d144b28c711dfe31b24b2cf03123716d48a9474598f60dc467143338d2227020c8c33303221d1463c474b828a1d2a3a2c37106ea0dcc6708af50e8a2e0244dd1db0a511d1609a891a8cab0bac39a89c6848f170c6364191832226d410a833284632af40579434842b16e437c93e283230ccc2dc86550e0a04d41188745048e0dc41ba81910a8e25920c8c1350322337c48d8af283230e2417e95ff026a0c2c8f08753111a21ec35185bd10921f4444d896d09fe13c49fe95a103220ef41e7836f0c4640fc0fb827725921eec01b821492db335c48d8aec9137172c44d491b86ae234a44dc5b927ca2baa123c3330caa08c43a281350e0a25b42a391e1123621ec637884909fe091cad083cf2a06188c30d8c75041e180436c831d11360d5c3f6489ba3c221e43e587050ea62234191869b0b7a08e444d93fc92db04d42dc8965a9ae4fb410794509237478443c881b12361fb40f08a111e2a31b248dcc4311191d16639894f03c2186651e82831a9d08c619995ff026a16e432a870518f635bc1b8837519c62bdc11883cf0c32507a32ac33317ba0dc41ba837317e62abc59781e11402516c48d85b9026a08c41e78c191826478443d88490c46186610793b886670ccc9d183331e0618641b98b8316e62dec5bf8b2f0dfe0e243a2911b1efa1d4c32a8b7116fa1a6c9798b768e8b07a44c04655911a17040f48b788c330ccc4da8c7318d62f745a28c7b0e160be41cc887b10f2186463789752236502463483cf181d186641484f70e8a549430c83cf07b2195469f8c6886670ccc4b28c7906ea2bd42d793e492cb0ccc6a0837106ea259495181e9020a48145778ae892cb0dd42d78d5923c221ec3e8896d15e225946058d4515d20bf41c48f7d0ea622346b08d4295e31bfc88d83750b5e1bec9ff887d0d1a2b9a4b6d1e110f61f442d7896d1ad6304c57882fd07123df43a9888d1ad2358634d85bd2b6a4dbc987827511b60dbc05581311da135666b78d4915ee260c90c8d3a9a8331cc635897517ba1c1463d91e1223621ec4418c692812210c1e78d4103d231c48e78eb5200e1bb425687249a83259c607c0af118926362d9949086670ccc6078d79182e31e46ae838906ea2bd46ac8891131a35026acd4df291635926a0cd4709ee35b440888292812518c1e788ef1a7f04642cb4c0f86664b5c43d887922da356469f8c0f1ac235042b3942d1a9135066a0838927f607b45084d61981630942b381ed1401303e4148c0f1ac20e241ba836b1a92357c57b93ab28123e5c21b83cf263234ea69fc333131a34fa6a0ca4503c6373269fc33325ae21e48b68d5910f6303c69f8d608b2f16ec2cb4d3f86ea350469f8aed28120bac112860523b1350694a8d4929be07a46a0529586ae20447cb94630232234c4c78ae69ac331ac7cb898f18d1303e414881118162f74607929528120dd427b94630b760f3c55781190b2d35666b78c73182635641c4837529be2bc46b0948b8d1a508e2da93fea5af1c6c1cc870518314a5660589831811314e35986b501b10cce199835b03c6314a199c7ed072e28e42c2833321e51fb696b87ed17e5314e4c9857f072e4a543f690f2866719b4136825f04e209a431790d9214e3cfc83f82af03ea038c19947eda5ae1fb462952959832305c5f98bdd181e30342e59294a5af4b5c1bf9423183126e644d939e936b26e44da548786ea) (q (ReplayFast.packedGroup 6 0x45e423c897a8f930d5c0bb86fb0c1e189c315835f0639183e843889b07e105de0bb8469845a0662053c0a709dd05de0f48177272a078451c89c10b7652444b7866d06ae2bbc3e4819100de3acc336860f06ae4b5423484a9095a1ba43789411062d05de0f4896f09ce4e540f08a390cda0d5c577891700de35941328225075e07940bb841502ce290a0bbc60f006646b420881769acb25bc3368357122e01bc3078033032210548d686430c9209cc17594690d0934e66ba8d39098e35924b7c1e112de19ac7dd50878b7216ec1f8496f92de454c33391e9026a421c9768528a3d3199c4b794d107e1454e4b785b90b76199c1f8496fa2a607842dc85b50b02199c4b785b90b6a07844c883570cd619840d591e925ae06424b7c35712dd4bb6280805d1bfe0fd2875d4b504820abc8754a41948228d42638a3aa5bb3cec20e8f3c826f2d5404d83bd026d486653b91588c3f187c4bd4a4ba43229f42628a4a9b9746b46e552bba35a48cea1787a8a29b4534787450382be40aa234c4e725aa11a425483cc89f7140c27d4137a59204da90cc4c309922942281d0130a0505de8e881770d093c36116866c9a77427c0b190109a6f3c3492a4d358d1a271a699d65f251603747d04d2f9a7634dc69a94531a6534b669d8d2f0b9634b28c1c3f125ee4da28abc4eb095a48cc06593f09b9750bc34240bf8dd200c4b2e8613079a112c22385d5254e02fa6cfcd931b3e372c9808e08a16f42cc856841d216d25ee884897b1e65453684c842521390036006867ea0d746b432187a89bbf19fc340809b118d354e02d83f69a97119ca5f4cb188ee0fc253fca7f23050a2e8308f8d0516423a05fd067205e44647d19109222602fc87f40fb895203ea42cc647270246bc42c4a7f8c8e4e024b6c96d1a9641ac6b34a6d807600e400148b399620eba325d1b906390e7e8ab839f2a523cc21f1c52307c64862281c5030ad61544536450394fe15646ef41278b6e140c76d852907c6049c32588b28c3f187c79884231e59187e213861e98af07d43d295ca982f139c20a45c588f24e1a272c5c509c904de09b83189487290c6a98c57229a305a577c2ff0e2a2bba92ad2bb21fd45ae2618d9e9c17444c273847908ee4c92272cddd1c16172c27245c5a2d61714272439fa9f61074795420581ae49520e9c1d3040a035c1cf52d7a1fe3acc135959725773ccc2109108a54b139cacb846707994a8e79095029ebf180c9a54cf39ebe1c6a674cce907b233ca119c54d0465145642488110c361b5c28a52958abe17b2326c64d2a494a162a6911aa4bf158c88d459789ee2604a31853f0232165a153c099012a0a9a85ec69301320254afc82a490cf0f544334af39642157c56dcadb06e22bca812c29128353b861b98c5496c73b845b14dcd8d2e0cd637b93b2846708cc19a91c487df0fbc2a6856316e931ae81285690aae2e9a49acc6b0aae323a288c0e500f5061e263818687df2e5c2ab8b7286db04ac11843358a220f3c08c83350dde4f6a0d2c36d126a08cc0d293db217a0fbc9644bdd97ba2d8256dcdcd15b548663258318a3b716e444d502393d6157c4f84fbd94f6131c52743e7a87657fc1f38ffe8c1304cc0928608965b3ef43024aada0462ab45964c9999320dc41bc8abea3b3162474942a385de1a4c151502386ee408a8c0c377166145ee1bb89ec95870dc4561516393ca0dec4e7477b879e1cd64b2949e844708b411142a385460aa48b18734834b51fc3bd83350dde0692854c417078a149a325c6f10c951b562af86d49f63039c9c24c518e06314204fc0dd013d088e7d895ff0445421e2dc94d68ba71cbc2e9503f865e4a123d2c2af0f491dc63b8867e802b019c00a47b380ce1eca803c063278517be01c85ee8f3b01a43ce47f585661fd2419c1b910651f4e0b287d2802306e4008436d926a0db23bdc9350ef53ffe8c08c66955b0dec5564aef849e0cf48f4810915de0ce27ddc1e90b0d315e97494e702ad2c8662b837916413ec6aff92ba9ae315bc6b84f7d9efa15342b38a169efb28542ad8c8e9af71ba49764a4787ae0f5460d8a47028a35ea7bcc15f01693c2689d90df0d7645021fcc05b07f13b461eb83d5148d3ad625684ea9bb70f5c1ea8c7c9ae3155c5144c999ae22b525f0cc99267a0e141b88be09a07340c6aa854d1a91340e2ab85631b5d3406277848696ab08ac02d831c913757fc44d464b860204dc32592c88a070d5c37885030a0222ca5a4c37506f62d5254ccd0115320dd45a44d0186f64f722cbc3cf0b2d08d604e8462844704d49e895a1046a088a620cc410abe30a24dec3d913792bd657a8d0299b32ea41bb8d0099ab3c2466a4cc99dca2da2630c37306ee3182329c0ab0ca52fae5f58cc895bf336456f4dd98236283227ec4fd0b82376a670d59b19c1226e09a889a9b9b0dd462e4d79a8964f52595cb2b06ea0dcc547406f98ce08ac10e806e98cf0c5c18e8131259101be03792c906312b96633945715c92f6e2458aa095272a4c1bc837115552a4e5ed837515592a46b0c8b4315222a4a62bcad706ea315a6b8c37518a935b664d855b1435350669f8d409ad716f47dd4d698a8e4f3c27d422384464592354c22d0d5135861b98bec95730dec55c4d5d9aba0dc41bc8acc9abb2b841ba8c629ab314fc5dc4b2b96560dec55541678e2e) (ReplayFast.packedGroup 6 0x1bac4dc89dd0d1a09fca3480c312de0f9a151c6630cba1bbc375808305460c74a08802d0ce71acc35a92068547198c32e80bf026a04641cb858514721d1428b90f28253035c7884083825201bc05f86c30e5e026400d80290106377a094c12901060a8c0108031006610d43438d931bbe111c33942a38cc20a8a339c27f28d2030c46f45dd8c0618ec4e1861c878f4c6c9684129810610d404185dd0c1e04a41e344119bb60dd43e443c7878e00cc33e868d161904a61e380bf08220084018802d006619f44ee872f0d1a09fc06180d3025104b65f0876d016a153c09645dd804200c40168033010602fc30986730cfa2774397868d04fe030c06980d7025302c409485dd11b5209e5f48be117d61db405a860309ea1c34a3594608ce719cc1de844b104e234c13589aa91a7139ca1d80bf072e10543f688d3129e08944b3494fa0822642469c4150baa25b489848278ce6139c0418663077a11a4a1d844b086e02fc1cb854714862594469811916420d245aa882712c2253c7af8cdc904f139c6a188271a921a748974b559aee356c6b18ec51a892c865f48be10fda2fac1eb8f211835290e13590410b0125961de84690ce6139c331943b017e0e5c4b289bf8692259a4b2cbe917c21fb43b68f6b17d519ce1de8469010619cc33647759a4a0dc466546ada4d221ec56e8b211f2e3262339c3bd0c26139ca1d80bf0cba1d1433994110cae41041308589082919ce37583170afe1ab2041c0830c1e02fc339806f0d86026406484b70e5e4d5c8c3841a8d8757f480a46738106183c01983c70ce6461c69582a3844a48141514673810619cc25b8663083119ce04183bb08d2020c310c6430cd9183e04d83c300dd0f2630986c31485020e4c780828253523c9f54083810619ac094412d97d22f845f5876d09ea180c31085128253020c33483c90c1e04b44db81290de21bbc8ae83f1079a26fc04c8673201d1aa665d8d1906fe3112307c0830cd20f24331860f135208940ea936d07e1183e0418669079202fc3ba8b5507e2183c8439577026a25943548faa8eeb020c3318be312de139c05f8775082a259a5f1c0c3018a1ada354d31b29724b4498941d58de21bbc3544083810626dc377920507920c0469581d48d5b02fc273860f1de91aa61e6945f00dd075604190410d5219b435692bd0d661ad40ea46ad817e341a041c083044a2f8c35682a297c7020c112858701e602fc8ed810511a604645f183cf072e139c6b283f11b6219746e04be3817e532460b40838b0e2f8c0414d938c2634aa5f1c0bf23b6199c1f88e5d0e890b1e16382f4810702fc2c391db07921bec08284e71aca19dc135896f063a0c5c05e80c30106048c37886eb0dde0c04037827f1b6e460c1e646778df610541f891c316aa18941f98f89077e08b418b86eb1b6d0f267dd8be3240a19ac05f90410252026c03783bd0792008401884b30cee0e5c331826b0d6e030c22580b127d640846c98966a043139c05f839f0fd93eee5f190410d52026c03783bd096602fc7dd923f1de93eee04d806f077a50ec2bf4d0789ce1d14135839e982f305c3a2476d8eda341a77ac7451d6709ac20a4be3813601bc5f183bd287602fc4c88d651cbb397436384e69acb0e5c6b24e5d824e10525f1c09b00de0ef43bad43b0b011db63ba838917c6316227ec4fd0ed937ee22583cc9b834cd45f087ed1b3240f472e4d93a54a0d2228bcbe9266a2f846cc83d70a2e205440b884d11061c64369861a9b07360c6c98dc09b334cd42b18be0825b08ac0964505889614141e64d9387a60f5c6cc4d8387aa0f5c6c14d399b2634e26dbc1990d124bdca024d7d8e8a0e5c0ab8a39099a35f260dc6030c364c141eb8ddb18360dfc6724a3194620dc45114db1a25a3cfc21291269b2355fc27580d704fe455a6bec0b506b30d6479f40f392de47ec079802295df4b243618aee9acb1fb48794d2f883652a422d80d7041934ae34391750cf9340606980c105e9319e79f8421224d2c3620c94491b952bbe3778a43259129769398df8801b09fc00649c18baa2702521c44326d12776309868492f717544bd49c5a04216824e0c4d5223125ee272911889fb13f46fd85bf1bd51db627e8e0689ab36c43b684d50b7e37ba4b7d3070112013418e495d8136025487d895c92b73f7481349179a5636fa44dcdb707a636423e4c3d507ae2be2325c3d507ae35f2318c095013602f40658d0087cf192413943e5a05a43c4190909c87c72a141eb8a5c86b344b4215912286af181c344874686930d2496e8421085644921a4d1211e72109488f41d3a94a34f209bd2d3161a15944ee4127abbe192a05fc12706ae02fc18e81e12bbd049e8dc80bf817e049c1ac81e1026e2ef4aff83e3287504de0f4812703c20d6405f8581069216e409a943b26da0f9cabb9329026e4ffc0f2829f27d64ff413281d3075d049e05f81e927c102fe0938359138a1ca43758319017e18a40d59324817f049c1ac87290dd60c640d59549024e0d6439489c512de198c13286eb06320ebc0d481e50c62245c4ad81e903c204d44c8820f0c1e139c05f91ad21f63acc6974177a092503c77a412782ee25bc1ab81e90f9216ec093862b07ca57cc63343c1878200c401986c32305049e4b7817706ae07840f484fb0f9219b45778b55122e049c95786fb0322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c13a8281072e1ae41858c5905fa1d441b78323027a0af40cb879b0f3e1e9c3e282df20da22f41388f1e821b1aa4b03961a817701bc1ae80bf05ee02fc08680bb00be198405f8add15be01dc3bd86ac821b151c8ed8af281770ccc02f40838a7e2bf2036cac91add017e05f806f06ba01b43ba806d017e0c4c05f806f00be197481e822d00da0e5c23486070d12064413683cf06b6020c188916f0d361ea41118fb500463572041c71b10f21f2c8b688810fe2337c6908c0318c62554517895728ca0e248ee82fd0ade05041918637086202ec86b406d817e01bc1ae806d00be19742348689045a09c412f826d06b6020c18081a505ed020e99a83970c0e1a240c882f70ce20d043028fb501560fcc3d48d3d077e035425c81532626067c0d7858514720f9c85381f520fd01b605f839700be197423486070d120644037827104da0d741ad903d0e3621ec408806d04462b943388fb50f5234f499384ad046616146aa876d021901b603680bf00de017c32e903d045a1c6c43c916d11021d34136846904460de418186710c0a3ed43d4869b22de1fb44d1808286072aec4d3949686031bec1a4406d817e01bc02f865d207a1c6c43d881108d21a241e7835b0df601b46718a330ade088c67d853f27663442036c0bf00de017c32e903d045a1c6c43c916d11021d3423486070d1209b41ad86fb06b2088c18d8cf10de21bac1808303078219c43028fb50f5234f434d84b922de4c4c3f6806d0ed90f063038db707da2b7c4d38ff10fda13140414359817e01bc1ae805f0cba40f4116871b10f245b443d881104da11a41e7835b0232016c111812319e20d647c4860507822b7c4d38be128c6144c279896b06ea316a1e0cabb2b490d661e792f70f521a6c6e0916e869314943984313999a0dc4693431187020e145f6419188b64c2c33e405f80de0d7402f866c826b41bc6e5413181ae0942079c68b270d017e037827100be522c0c8406d81063fdc0368447071232b202fc05f032201bc134825f01e60c6c2da86eb0de2403c37d8673062503ce09a81311aa60f041f8405f817e01bc1ae805f044a03cc3a2831b032216d4807822500de09b4302825f0dde1bac39a835b06ba1a3415480a50b0a26e4188957f18a50c4637786eb082a190c4dc40f380de017c1ae80bf0e8a4d54346860d024604c418882250e6a0d6c1ae86fb04da0aa430295e7014a09f42c28859082a574cabf8c530cf9017e079860d0e6a0644037835b06ba02fc136826904be0c6c375834900be1acc254865680bf0c6c2da900f00be2bbc965405f80be02b449443498ba6161420a8643235a001c1cb8349266a360c1ac9121085e3ce21a4c3970a0a36641a445058c1e0d62079c50500de0c4408c80bf06ba1cd42e9835b0df60e5c2c28a7f0a2e03ca307ccf106f204da2e9c16728411416091806f0622046439a80bf06ba0d6c37d83970e8a161451c8157082a05dc1ac8643236246b499a8be917c213cc0038a4720950c4e30683130cad111e5f28bfa8627183432191ad265626e434280d706250f9e79f90a721b241fc7f790372256417489380e3007a0abc07f81b50f390f3623c918c863b216c7c5803d1d8d0646037835d032219b2189c68d041506460378271131e01bc13680bf06ba0d6c2738313020a16241f88191082a190c18e83498e3e21ec1cb835917c22fa47cb83d701063c246d0431d9b3e360c89d431380de0d741ad858723b50bde1f38ae285ab116c69780331b250a8e9fe8a76845728dc8f78a3c825b070c7b940f3825a03cc633421d880a07562ac9108825b447c79c84272245049ea2a957909e1043651c8db081e710b420f8f3a8107020c1c4838518a9020e5ef838117e901be04185b50df6238c05f83970546020c0798317136e0c64107821d045a08ac08c8123026a049c086868b07e204b40ea806f235e106c04b809b017a517c80e896f0ba60b520eac0f3063204d40418127062e08b4086868b07e208744d482a30c262c3428280bf072e03cc18c81350106049c18b822d021a0a8c10e89a90c262c344db820f023204b4309868b07e20994135825703aa0f3437482d58e5206a42f985fd21ea0d2487d8d2c83ab00b4223866f0cea0b54903412d97c22fa43f683d70259049e0798317045a19da079c08303c60a8c377945f00de008418086f1010616d40798225045a0c4c3078aef0896049c7ba8b0d07e20752093c2a31e1a03ce15186ef28be01bc010830105ee020c05f831d26da0464079956b0cd226ac5778b0d104e049c1f8956b072e17f44df40f3863a04649b6830305461bbca2f806f00420c0437586f1017e0e5c37d867703321a246db8a390b0a4aec1e783bd0cfa34f40798d65095a37046d84677854619b2307c313044a0c0c9f58aef1f5602c4060819e87cf0dd41bc8c6485470a8c18c813502460c5c9e689b70456087405f86630df609ac3a28a390b0a21641f383f724a90f9e0168083017e0a8c4db89a9062e4f341358663063204d42c281e703b21bec1158123043a21643a28c53086a364433b42a3810602fc32e86630e8a078c151806f003602f406595ff12de104c2c283f7082a21b427542a38042198c32e830306021bbc37580bf0546183c1dd86490c8650ec2c289b9086a27741f3868d28520c4c13580c31b2235f21f3c3010dde) (ReplayFast.packedGroup 6 0x185c1f8868703ca0b5426d93b30822159a26dc6e11d263a94357827109d23d0a054c6990b5a111443e86e30dc2167c9d28725039a1ac432784db01511e76a418166819f15a426480cf07311826ad1860928f91e4e27f877b8e4a4fdc34d89b08eeb381c36a8dc88ee30f5c1a047538cde059a3a8c3d51a851d1626180ce86a30f5c1a847358c063f62397ca4d14b20f4c51e422b9da208aa1abd44d04990ca69a08356839f073c194433186420cc2068c50101a11c3e6b489928407017c1014015808e0052194c329262118b631688da8e171c247c0433185760cc2361c4211d3d1ad636a8ac08ce719cc5c846b386e6320a356c39910f6192c354c3731921192e424864a8ce31be43384679873222043a6867922de2d3c1c48b368cef568c7938c0c86732e6419c89f08ce72f0c36a8b9e8ce31a344a9466fa60a19362b48fbf09860f542e085c308b24ab4218464b87b219321aec71706b918fe325889a87970c241e5462d812e026c2d14567a07a1c6443d88491022159ca81940916162e722b3cb1b0a7e2c221a8c5632a550d2649a854d26b90d161cf895c846719740064199a5ee3532006c2330e2e0d44041800d020a1c7c440874d10f620443fe866700be1a240cc8607079e0d22030c71718550036041871706a2199c02f8199079e264c0068dcd068a2bda006c1990c0e1a24333800d00c10d462b38083074900367c491c306a2088c00680d728da34f4139808525ed0d2657b83490c1e3c0a1a4c34906e6184e1b88b5c8c1f268c87486098d36534a2eec37318ed174e06b91f889c71a6c8b744698dda1824ad0443f869610fa230d1df0aa615a46aa43ed8b72007409993ea866b070c19b40838466020a0e9c5d5223244248898f33084a25b20e8c1d109e1020e289871713261a24333860700c219740cc833503a6035406285130e2e139c8e1834b00be020c69a80ab1f6a0fcc3d492610afe078477480cd02aa13341f640838332199c19a8513079e017c041871e87db08b490c406180c208ce344938280c308cc02f871703320f3c28983350cce018461283458e3e0d141b9846880c330a4620806118750f9e02f8b2a846708cc34b938303320f3c289870500be1c5c1f686670e3621ec40883e706e64fec234846087db373411943e793020d121d2c05f152108ce33381990c0e1a2419a865d04664e0c7c4408390f620441a283a506f6020c1f643a586f6138a1a2c87b102252841d2834507cd0cd634483348acf16d4a01451786ea2d32289c6f70d124b92282c4c91819138e58f8b03163a3fe46068b2688d321ec4088469068a320429f8c7c88d3329c29f8c9088c332b429f8c94888f0dcc5624083868a020c57c43ed96322c1a1f3cd59173d0f0654b8375168d0d16440874d10f61ff41a2424d849a2a7a1d2cb850a7e2e221bfcb83098a2e521b7c56916fd0d7650088a286b757849b243598eda1fb42028bea869331f48e28c7e868f07d43d28024868b215c33c8437068905a657d840515cd029605280ab18a605a21a2c69b0f510d062b1853e8673159c88d433384fa1dc218dc70320b50c5e30689b886270124a56413d8e1e04f2188c56d28790c0e27391128603159c50d42fd996e322465f86d519290bde647898318fd0b7e441884321c1048e0918d6c827b4bd484941238ada154c50b406f87da18b202fc13d00de0bfc1a3899926e6048c16f813d00de18fc02f42df8e26095c9c742c9880a1772141cdad1b8e10146a342759b0623ba119c00d01ae074a111c249049600320a9c2230069017e05f82f702a618fc02f422d949629020a9c15309c6017a112c03d0591088e9c48dfa835f092c0c841a5805a0fdca6a41918396530c2d041699bbe026446389750069054e02f813d2aaa05a40a980bf2bf505a61a3805e82a7017c17f813d068e054c38a824f1e9a0ce40e7832882a7017c17f813d062e083c05f8ec910922b746498ade828312e469e413d868a017a05dc2fd06fe516202fc0bb0cce017a05dc0bb1236017a05dc06f06ba02fc02f835b01760894177813d266a02d4086856d0e3e220c421814106e2179c302819102d232320a0c0bf00de0d6c02f835d017608941778023027a4cd45f4810d016a15b438f887b0ffa02740a9860519de050403b84611b722faa0a9c0bf00de0d6c1ae8153027906462e1876c82a74cd408680b50ada1c7c44188431c961db209ec06f06ba02fc09e815319720dc468b4153827a017c05d82ef044a008c04e806f017e0d6c0c88371196632ec0a991e10c0a21ec64187fd034a01dc2308db9196906961e783d90e6a32420c8cd1918ba2ff4515828319fd054e037835b06ba02fc50d856f0e8904f6037835d017e0d6c09e8a3102a60dc45f78ccf0e1650048cb85470ac2476c64b4153946230146948c6505fa1d2c682413d80de0d7405f813d0ad21d1209ec0bf00de0d6c1ae80bb00be0bbc1128023015e04f41b88153191a2fc48b38883108605a66eb874482a70dc4140888d0ea63bfc8f085c9110622143c988430faa285c0b485ed074a24cc8b9413d817e02ec02f82ef044a008c057809d027a347c6778c0722ce21ec3fe814100ee11846dc8d22828302fc1e783d90e6a33ea09ec0bf1dfe2fe405f806f06b602ec02f82ef298a08944468eff1452478443c87cb10f61f442e085c90dfe)) (q (ReplayFast.packedGroup 6 0x1604389802f0cd60e8454a868d09ce474415a8c73026618041e78bdb07260e440f280d90c36213c42191e30b0211249fe85bd0a8e136a15ac5810b72175428b839f12da434c11e82b488170d2c20542b5a1a643149549078833706640cd891883f307e415a8e348ea316b47d342a1a5660a82358c60504651a5e3a88e5916ad19569c4896a828308a411986970cba236432a86b103ae02ac12485af271227140ce8607028200d2413d34308b6105c1e2859e8fdb46ec76147d58e26117a068c0d125d6353cad347a78b821e9a3e4c5c30f4f17944178ec28f3f12bc3a3479d8c4a11a23bac5471ad5112e1dd86da835f1bb40a994cf035e53f21f6c71315da00bc11b879107d90ebe2618d9682831a34225814105f908360eb83af03ca0e441064335866a1aba3a9c21328a51d461b8837316d908ee649869d132e08ec4238849057645b44328ec30d7a1afc2e4952c8d930abc4a846c3a0fa2e02359c6991db1145eabb944f1ba64faa205c1d708161aba1a4c715005e093c2db858701a2145c8b2803502120d22106c68701b2193c753820c8d63175426a84e703d613ec2c391588d5f4c8c81d46ada8ba27121c6c38b071a54b233cc57723c50b2610982c88ce729bc5228a611ed62a321f7c7130dea074637686f12b5d054ea2e81d107dd04ce9058133024a231c0a9462d87ae540a2f7c565209d15b64b995028acf0f547db930487d7034482683eb026614ba1a4d33307ea14aa084c30702120d2228bc01d181e1bc49c744cf899e2a9c1ba8b56899f0dec49644c18b86369225fc55d0e0e10142e191d6891b46b47a7848c891f4944a81445d898642c2163cbe3058d104630b908107b21d421f7c5ab07dd07ae69c8e0922d635d20e6d3f70e4a07ac3508cc3039a1d3a1f7c4ff13890e6e34593f7088a05021c7c4c9074d0d762dd81b08693093c7a6433980b208da053c68b062e473c46280cf014d0cce13e82fc854b026404a82a4860b02ac1f6430187ae0f5467241df849e1c5477e81df2c19069600d81a485430e6c260421b81320a82017c02f060a09249c740618602151c030868b0666086c02f830107de0dcc1a4433381e602b402f83010c2e059c2b18b5e84371be4068918d1132064c247809b088a413410d861506650c061ae830100be02b438b838f06d20ce21c7c1e300c10d7634593830602018443681d90bfa064c220920705ce09eca3d4301815a0e920a0c1410cf9018602f8061015a185c18081670ade5852180c061015a0c04345871727060d721b6cc6119910d761b4858906733a4cafb4311a4ee47fa030c6170622151c19c836d015a018219cc3110c2e059c63585570ad23e62188c15d06220a0405795f70672063471e84811c4602148cf43399d26391413884811c5d0c46079861702ce02b438f887b29062d7a180ca91015b017c05642fd8b5e4c3c31642f78d16035c220820d019f1a2c22084ad2c2d02b606780f3015907ee0fd8088847b039c0718f30815b185c06780ad0b760784924823183ca075c34c80af05d6271ca3d827b01b2110498c8193266210d475b41fb81ea3e92056c71703d202b406783a103c207ec306903d0e36220c42182fd047a0bdc180837315522a8c54f8aa5119a232c1188a8e86032b1c56688d51556235c568823115950bf6376868b088a4fdc35081a3232a12fa0fdc1e503c2075c38b81e9019e07ec11e871f1106210c17e8d7906ae4f242238a9c85fb1c7c441884305ef0dec1ba8b4f16b24f245a641fb8e4a07ac3a781fa847b08f41ba89d685c7145c54e40ad819e07a42dd88e30d720e8438b861705e60784330835d0b123a4c743826904be09c47358e7b1c5e00f42f782af01c6391417180ad0f861d64a86868b079234bc1fb82d58d863a9211ec31106023242067c1e9019e1184067823d05ee2e5211ec2d503d2033c17e83390e3e220c42190e105aa07a4067823d05f90ce61b98ccc85fb1c7c4418843178e43845eb42f786e63232118c39910f245b437f85c71d9a1a748418ecb037e3dbc267838f2401033e11882f70c2e033c0b342f785aa0bdc5c8837319110bde1cc887b0462220c42188810fe21ff442486170ea508c617b841103d20bf463586170a8e059c118856f025656a217ec1e905fa1acc16a81e908220bf45a8839911021d3443d87fd10921bfc1d086170d1a059c1ea9489098a268c364860128361a6c351924108ba19f217ec1e905aa10445c5868d17862cdc1cc887b0ffa185c5a786792a9e1a6c5e0939f086e4dd40b342f786720b540f481e105ee159c2b6855f06e6285217bc5670732220c421887b0c2e0dcc17e90e118fa284caad82f68acf1ab4359433985aa07a40f086ff0672159c2b690228acf19cc37f8339073221ec30b85670f3a2e122b3c2df073110466bc81e90c2e059c1cc8883108622043f8887b0ffa21241ab866f08220decaac44118732220c42188810fe221ec3fe884908220dd454b433986722e2a26dc5e706ad0b5612382d488232d3c3378b4685ab185c16a90bd03d2198481e865303c21c5c30b83f1020a162438c888110aa059c0f284db0822022410284e91f5a3d0c34d8f690eea367226dc16703ca10441be820522de13a4a9b441185e21a4c7aa826903ae271c327937b1f5a4cbc26d42d58c2e059c0f0871705e619840f48589020a) (q (ReplayFast.packedGroup 6 0x3e484e90a1092e215c06d80c5018602f407896591e1e424401c807d12f21d7c22b880d212e3ec4443c14321452216787803901f2427424b88572b8521f68d6909a90b74cac84c485790ae031442d886da656425a42dc0f9213a10ac42cc0f11e1d215e07c80f12299212e828884b20211f060ff908e8ddb02bc462819d088a1a64392936f0d021bb437786e10dce09ec35087c12542008a283c05f17350cce1148232833b067428386a081571a3415492ff01560cca417c54b12ed209e21789788f8316ec0c991f10b3d1e862648ffc8f23331c1b9805f17a11b0e1a593b68d6311948c282d109ce4ca41f8957729362422357c62b07e106460c894148d4b15648f546918b8649e47b1468f8b3a5542329c3b508aa1e848d280a08c37148ca594177809a49ac20b95970062055c0bb454f8a9e15244f846098a320fda2eec09126c5145e2c585d489f74d0426dc05f03c20032236c05f03da0034236921f259a017c467446d83da0d2c02f800d0052031c23644d386fa56c2233c5dd00be2dfa205c40b08cd123e17582290d610e36766869d0d7a45bc1c68ff288cf017c5ba440b86e631b21f7c9930e1e1be49f6850126f6015c45a4391884a0e421f6cb8307930dcc63d439381fe1a3a1c8ca6d00f50d264548ab6867b01a4049849b24890ce61579518846f3cbc79a858d1df107ae0f58cd51bcd07fe0ff805f046d0c762478ec286070f544d189470c450b6e2a485c30d49029e37b80a68507090c91c84ca80ab015445f93b284ab21ec43c882922da1822124c0df26a1090e2498451110d083620e84d283f71f5c26541eb99aa29720e9c4672539066e98d8be31c9a1ada0ccca81140a0e145154191a63e40e20a0d15b1f7205940b08eec824b4c6c96a410982be411a053c69522e1013620c8417018a59ba013c04d0e2e161c8098125213e066c7998e9303a2003418f80270c5e198430880a702120504437940d21ce43fc18e90771f46066422784570605050608485871f820d240c8949507760502013c04d20261c5c2c38125213e066c74981d1001a009c053419b863e47ec137826b1f46434483b8153855e0e42013c66d0b0e3a4c0e8909f02a63ba420b80270b5e066a0a9c587213e3f042dc926b02a6009e88485d503a64464363802709f9066e749885f03420cdc99681c505ca074a053c7170b0e404c7f2897105b616bc05390bb066d029e0e186ac809b0494006831f0336013431787150cc600bc27d909f13823a4c0e880a7021206444378139281a439c87f803720ee3e8c13a844f0332558c79941998486037445687ac832316bc60781991f81029e33184fb13824f140c886610cc613ec4e08e930e2a07acafb80a700a20f241fb41918cc613ec4e08715005e19843318e9303d657dc0c887912aae23120c8c2731a0237ca026c19b024a0034124825509f619b44e08e930b5e0744413815310de43fc13a86912746495402681fa82a7054c19b820d032109560cd81ae8333054c0cc91e7066d09260d784fb13820a0c88485af104d06be3898728833704942c383ef001a066c124804d035d09262c092f12b4106be04480c127de1aba0cdc00d024a161c2c081af0726066a106d3ef1c9906be2dc8713005e0fbc37a95a127a60cdca7e833d038a45dc80591e724e237dc9fe93b104e5066e389802f0cd60ce41398d0124e21aba092c1250e2e161c809826104b6434412b8e93049e19b4124800d035e1a4c1549361033506be09287170b0e404c130825720ee096c868824f0cda1ae412582491e66038c13f92352185066e7f2819b041a0b6a0cdd3c50b724fb41f5926b0283074c86d93ca824b050400683ed05de1a4c12a866b0b0e13ec17790d10d260a044e086b9049e092c1248f3301c6102c2d78653104e4e240c890f305620b843e18759024a21bc87f9255007e01f2092c249271216bc491812514be06bc0cd867c88172704106c5af04190fb60a0866b001a3e1a141d3c51fca0a0c3618a8b080a42d20a0c141049e19b438990e307271bd42dc93e284ab0954af6420da7a640bc10681b3037641948794223895a1ada0a0ca91001b07a41a58141026619a41d0858709f600348fd826f04d6536a006c34b026619a411184fb0b0e199c32e8f3303fa003427382290c5650c44da41fd8dee07f2111c34b02661bdc0a081d103d219a41a5858709f6199c0f589c10c0e07320a0c1330cd20d2c0f486670282093c3038689044507ae0f583028283050417582290c090e463d2951885cb16bc4e242db8baa446453b8e050236368c6da937f1b75074637481d0841b40bc799831f099a3f9416d80ff242904ce0f4813283bf426425090a0826704cc1a5858709f6077c106866d0c5e1c54127802f0696427c1c883a1063e0eac86882af048a1ebc3e182e523f6577ca6d42e5a13e43441578f3304e6038c16e828128521e44833420d87260e441a582f303ca03641728f3323f6577c8d9820c85cb434435c8e930742038c10682811efe1a4cafb82e507e24dec75387c121fe3e8c88887632739077e1a581df1eaa19b20efc34b03bd04ce0f4834b23c61604205813307de4e0c2dc81e5056a0fb20fcc06703f10fb68f1858106961a341f683ab04e50ad604480cd18d104ce20591e30b021c4c33186f5065a098412b825b0eee4e0c1a581e523c6) (ReplayFast.packedGroup 6 0x73c0ac81d1066a14b42c141cf838602540ae8159039e0032141c15d038606e485093bb02261ab42ea427f87423c3c0728e730e62015c051829f09064184a27829d05324244ab9908e844b00440d48fcb01d63c3c0b2909f01ca068c82881ad009e426424a8069014639cc2f990a10e6206e413f909700ae0a7c241829d0162089484882990eb24d44847427f8022068c82881a91f9603ac7878165213e17cc85081b90bc2057c80881c30076013c25d914d0202023c84c83b301ca125403e928b12f2401c3af82ab08a24e8440692532136135c259869f214503ae96f8010809f00440ae91fb0022013c0d48fca809f3c3c027909702ba057c80881c328ba4144739815903a210ac8d6934d0816426c25a90a10b4e16346af85c30505013e008815d1ce606a47e5815f02ca404484f81c3022205640e891b124d50046027909700220354995827f01d6404400881c7214212ec84c914d0a76102a075c04f212e057405180cc802303ac13f90111ce6028c0ae804f212e0a440668f0f02be3f2ca139095037601947c680e103420d7c8288103055a428424b801112b2426c33a908e855b038404680a32676426424a8959211e0b043a785f72146426c15f924728250a4690e833684ff05740e1815500520564a2e885f0146017c00692fc8403113c1f840eb809e425c0ae80a3019a03aa076d09f1a76059442f8fca81d7013c84b82730c56017478780eb1f1a03b422784530dde0fd2076c0392c861d5c3b180e1014103ae25d815d014639cc0668f0f229a09cc21783bb2562427c28c85231f96057c808811101d5013e7c680e102ba028c22b804f083a10ac84c8f0f04d6022413790610042424414785d1097a1da485187c505665942027cf8d009e3c3c0a787570ec622e2075d1b1082d013e7c680eb0042013c076906082d7097480840ed88ae0114070815d04de42442e887650ed61f74406922f214612f484c849502d601ac268909f0a1217842c040eb82ba028c04440db88ae227205bc6532135028e07680c50182030c92980f71f1a424435380eb0eca030406180c524a63e340788f0f007202dc07c909d01b64e4c80d80a3212e426c22794a481d703ac7e580c1018603149298f8d01e23c3c07688570eb2480c0af81652022044484f40eb862242840d09051037203b407582010182030c06292531f1a02340788f0f007203dc84880f9213a0c44850849710ae47fc699875705660ab43b190a3211e09fc33d82812036426a075c0c1018603149298f8d011a03c4787803901ee424407c909d0622428424b885720c247fc699828f0eae0acc15687632146423c80d867b213502de2c580f9213a0c4485080ed10ae03ac7c680f11e1e02dc2f1909f0522044480885c92b120cbc82845c9910e1e6a197c0f7212203c478788570b920684435815f1f950446088825c85230c4485080ed037206f40df9051202242541978cbc816f03c40758f8d0622428414880b710da221484c876f21350a4606d80f9213a215c18890a1092e03ac7c680f11e1e03dc84887f50f76425c07685cf0f7a404481f909505620a423fac88710691ef618890a1018a14ec42d47bb88ae471c45c46ef877a426a188c0ed0dde1bac0608e7301e23c3c18890970f76057400c90111a76057c2f9928d1f951eee05e80c501864a3c84880c124a63e340788f0f10ae172443543118182030c06292531f1a03c478780bd251e424407683110d4f0a04147828720c2423c100827e862303e484e84570621172607686eb0de2030c7398281050e082c84742919e1e00e4046885701b64a2a076c0ed113509263af880d048621f2076c0bd018a03b4061928f212203c4787885704920a44435424981e23c3c124909f02ba34ec0b28fcb01824cfa124c0ed018a4b42076c0c51ce603b41249099017210646bd91b08493030406180c501f2427485092531f1a03c4787803901ee424442b87bb21361724263824921460acc97c909d08ae425c8488281051e0a1c830908f00ba201a2e4c7bb2136030406180c501f242749298f8d011a03c4787806301ee424424b88570f7a0a1c847867b21460acc35d87f511121724353880a8f7b030406180c524a63e340788f0f0623215c18887fe8f7703e484e80c1018603149298f8d01e23c3c24b83b701f2427422988570876221c3fc40eda14203b484c80eb1f1a03c43b7888521351dbe0788f0f0072201407c909d092e215c4bc824981ee42440788f0f011a01a407c909d092e215c06d80c108ae19ec84b908f055a09243dd924d0f7a1d643b7949d240606e4808815d25c24142124c287055a01a413b91f303e641849d88887049206e40de9051021e4042402d0a3116a023403480f9213a125c42b80db05663ec440488050eb221148df80f1037a4144787901124060574a2e48078c5607fa112cf0f044a4182076d0a11152201c84d88591f1a03b484882b3055a428c33d908e90b342844548859100e426c45a885711322024443c75923fd201e07c909d092e221c4038763115922d607b9090915b03e484e80eb1f1a22e49f39096910f215c07c909d01b6134422984511f1a425c07690910566221a454c86d113703ac7c6489990ae03e484e8fb12c8e428a436c0f9213a428424b885701b603140468899202201940de8845100a134422b886c9133)))) (q (q (ReplayFast.packedGroup 6 0x227c787802b1f9601041ae909f01b61424285835f023a0bec84c80b70316160217dc8b90eca1f74921876108ae023403483b3243604541ef873b0e1a084417d881886bf00ac7e580ff0202212a06dc8b90eca1df4070804101b6004c08f435d91721d943be80e10a1a4c5c00980da866b028c8d6914d0d9e0b42197cf0f20c2004493690908653129c2328dfc808b00ac7e581010eaa1d5c3cb8763008a065a188c02b1f96414478780dd0022425c44f87d3213a427c2538dfc808b028c0dc81b72142425425892a711420112156c75724220dec08e41b182e206c48fe429181464cbc9e094fe84870ef402888f8845b162c8c24217a88a42620cac02b1f96040425080110a6620cc2c59185212e06068de816f8fce4c5a05bc0b7077605bc02883f70cba49aa0b7d09d016e0eec8d6909b02de3c3c072802b1f9600ec2f08011030246849738808830302dc84e83bb235a006425e90a324d6104c06a80d701461ae435d90910302065419483f0832b16cc246869905ea198c4d641818776015c801416f889e114c1f980571f1900661dd8413096a428406a926b213a3c3c739909f085e102c29a90110c8e19040f1801882db00848cf40b7816e425c2f0909d04923c3c0c585850cc601320a4d4f52512090a05bc1e3212e427484f842900563f2c2868011146d027e84f842900563f2c286801103c628da015c02b016d0116847809f212100ae8dc8045212e00ac0d081d903d241441168011036a05242fa85fd2142427c8d387870f3256242c5858d230a426a0a4cf0f01ba018c046909d029204e424a849310fa42620a4d09d1e1e037400887610eaa504c901909b235a453209cc1b500221e143cb8845244e06541558387063e0e5484a406ba1460acc8484045808a03741484045808a427c01580110146485c787889f0bfa4272022c22d00d614dc84c81a120a200ac0f48045002204e405087610f2e06540f1805f0bb504e622a887c80d700ac02281390fd61d9c03588b90142426484e844f08aa426c8c784a90056028c739949909d504e600891b510c20684828406baa2e46f484e85f52141016e90180dd26d5014e35c86cf0d8e424485182b30f55013e3f287850812004c0a4402b809e014c027909f1326427c01590970146016c095909d0852102c09c806b2132198c9a141398baa162c0088f0f29ea1d543eb84cb213612c4967405ba142427c01590972372217c7879011085a14d4205402b8056426402d909f02724284299840b084e0a4209cc05b009e427c4c9899100564264051812b213a108c205853702da4042095c66b2325016e027805383021602015c04f00b60eec1f992af0b76014c01580292be61964a55405380a6013c02d92af0c4a0eec739810b0c8e105a029c04f00b64abc1dd8fff07e600d409c81812372112c0a190a320c2427c0f983bb089e185c787803d00a6199c32e933901f6116c850909d22aa178c41340539e1e41842278011212256ac10b875f1f1a203423d92872139013e008804f213a014c84f82ad02de04ac51d42c18a6a0c420b7c16f21320b041dd804f213a014c84f85e306234ce485042c1a3723c3c027909d00a6427c0b79099212e248c14f824980220924a7a42ad885e0a468dc8f0e82df014c84f804f213a108c148840a80d714dc035816f20210a7e2f191c121410a4629b822d90be4042035c5330a6e4284940901080a701ac227805280d7013c84e8523212e08b42848011052206140354291809e42742919097045a142400880a3111601ae787803f29ea1d5c3ed806b07ba42641da887c845b028c21592171e1d03b68bd8a2880a7148c84b804f213a142400880a300a6426490b91ad1e1e426c215803f29ea11441da80ec80a7148c84b8521009e427420e818100a503b6a79875680a700440518a350b0e08b422b8f8d00a657a4058404f8146013c076909705224cbc9e090a127fa0a7c355921312d90a7e8509099213e107c299840a8523013c05194be839f00442ea8a77214103b60278525039d013e02780ed213217147398edb0dd21bc4adb40ed809e1714076419f884e14dcaeb920281db427c00890971246462c0d0885f21424144808853526b246f2027c44f0a12004435585231e1e425c01f804f2132484c03587e30ebe480c05bc1a91f19013e254804e80230a44787801101d9013e6ff92d48023004484e85fd02ba39cc0cf81a10356414414f9097265a013c7c682911e1e00e406e8011213a028c8c984ef2142129c05b429f80be17f42918eb11ba6466434a9324833f004484e85fd05223c3c7398fcb02be404443b819f053e48fca9d92d4853f0a447878fcb02be40440e1815d019606c602f800d02b1067e1488f0f1f96057c8088011213a013c0ae80a30bfa06c4335819f09ce043c1ae4291809e004484e815d01461efc14886ab0bfa466c14ec01d033e06c69ef8588833f17f4335919309de3b5c27384a70b7606c40cf93fd0b010a4684f8011213a057405188d101123f2c00e81612c1a4042141c089003a0552027c011213a013c23f81ad044b39cc398404f809e06b4008909d039f39cc075d32d09cd013e0d48fcb002242740ae85fd213e05948fd8f0e8023013c84c849500d200440ae80a31ce606a40d181ad1f9641440758f0f02be0594808909f038608940f8828304fe) (q (ReplayFast.packedGroup 6 0x6b496180ea823f06b402b88030d9a46342734001889e00ac7e580ff008a426c84c83b700d2024c00880a308a611447c69097289e068c0d69051036a047c07280e71e1e424497882950536427c84790610a6e00040fb8742823f06d40158fcb01fe4264022909b023e1e1c3c48799067a065c155858d2142071c92984b921460acc15c9091052a423a08fc1b5097600ac7e580ff008a426c84c849b00d2024c0089443052e14dc850909f038e4bc4787914d007601ec13f81390ea90456254811525ca4cba08ac47f075245a2035c6cf0d8e01aa05bcc130ba9027e25a85f109d213bc20993430baa16b48af805b8cbe15fa022c04500b63e3404f84a708d637f204fd09d05f6004404f9097016e3c3ca7a875f101a1d543f2875901ca018c02d8f8d008a045408f901104ba02cc0e1801d20a2023c0a881b9214212c49684151892a027c84b809b0146491415580d90966428c2ee869f0566423c1069091089e50fa08fc495008a03f4008809f212e02dc78794f50eaa1e143ac80e500c6028c14b90a10be611bc2fb90510556023c0da924481fb00ac7e580fd01fe05aa05bc05b1f1a0114051804b233902768fd8f8c80b7027404f80450056028c020810f00b646b4909405b814600ac022809f013a3f2c05b8041021e3c3c84b80490022016c2278310821f17f48cd818b053902de046804500563f2c00880b3202203fc0f790a1037a02dc91882ab235a42640ef853b0fd2037406f8f0f01b709bc84840b7808a02cc80881ef214200ac7e580ff013e425c008909d05f6107424a80b1852e14ec3c787ef26a5027e04f8f8d01620102059c10f04b902c61948044813f015c0518471289e0ef41f994811e8d011601580451f1a02cc02580b7013e425c238811e813f02dc1e184af02de414405890a1037200ac7e58101008a3e3484f8011079e143498b93ed0ef21e0c3cb8825032e162c226846b213a10a42f185710b96027c6dd40b78162428484f90990a6602cc0158fcb02de414408080110302425c121909d06ba102a059c0b1214205bc82880451f1a427c21b80a31ce63c3c05b815101c6427484884a708d6036c84c81ad032a1b34ae340b1816201147c6847508e60892058c4b100563f2c0b79051020201147c6909f0022028c0e4909703a602c407480211e1e4c5c3e9844d0ef202cc2c5933683a701147c681ad1ce64f8a0e4c0451f1a028c739944f0b364f8a0b7c0450239054678780e5016d04760d18f8c808b427c04d802b1f9600440a88f0f01ba46b484c84272406047482887d3008a01041169096823b054421b811d214216748c5804082a346b40158151212e090c0204151a132427c0db90110a6e00ac7e580ff002205440b78041214252dc8ca84a30d8e428a0dbc0a3038605c41414151a3a646dc8de411d9e1e037405b40db814639cc235918f095e574ca4c84e8816f427c84d802b1f963c3c01d8063002202dc84e842f0bc6125c03d96090eaa1d6c3f28823023a036c84b91bd0492426208ec8310fca125c2f1909b002212bc2599099214614cc20686350d3a524c2ba869f0e3617341dc91bf0f99036e84f80b7213a178c787842f092e00440158fcb007601ec3af880d09a2113c3aa878523a640443ad88230136018c05194a5278a070c06c82ab237e414408783f11f1246b49d89099046614cc2ba40b78146129c05b84e91ce6074a05bd09f00563f2c787803b002201e43aa87e5016e425c8de8216816f02dc05182d0816f3c3c05b90610022028c35c86cf09be1b1c84890a301c60accad5875d0f8a1eac1708f8d0502513a05bc62b00ba00ac05b83f1257a4ca42d891650bfa14a205bce730799028606e952e812f11dc8314041823a424406d8f0f016e010402e802b1f960284080905101fe4044008862b012e21ac14082870f81025e787805d012e4274739914d085e0eec958909f082e517465e851902a1047613280418082036e0158fcb014203fc80880b7014605c4066404180823c3c008848080830cbc787802b1f96028407f9011020241440e4801301fa02dc84e80e10082027400880a305164a4c03c87550eae1f943b1941321360cd425784b121324284a49853304ba427a050d09d00563f2c020801101b6427c156835d01423c3c08e920281430ab48d680a0823f0ef4458918e8143427405b80db213e0ab41ae802b1f96010400890990142113c1af811f0ef21e0c3cb8825036e428429985e30ae106de1de802b1f961a3cac390510b16528c0db828921290d7e15680b7077a02842278051116d028684e9099092a036c84f82ad06ba03840158fcb0082004405087650ed61df4406811f09a21524205435d88460bee8d69098855b036c84f80b7213a03840158fcb0082004484d845301421d943b5877d101a047c1568f0f05f6108c2ae9099234209bc0a190910d76428a17dc0b7002200ac7e58041213a427c84d8453055a3c3c028850901c202843b5880d09260274268854929f242641dd83f707e61a54a3342ad885e016a06dd09d01c200ac7e580410022036c78782ad2136502ca0942ad81b63c3c84e80e100563f2c020809d002246b484c914d07220476156886a81b74bc405bd09d00563f2c0208011212e227c45c8f0f0eca1df405b8429213e0d7c135811d061a418205bd09d212e22e43b2877d0022) (ReplayFast.packedGroup 6 0x3b7c43d881116b62dfa027c4f704a9012e0299019009e2f24025833280a7013c5e4848f0f8d013e5d6804b1722013c1ea8466809f013c5e185531dbe220c42188810fe221ec3fe804b172201dc5bf864d17ad013e0f48af6809724345eb804b17860dbc1cc804911062ee442193c880971a2cac7404989fe06743c98f01118d011e4e4837513c5011633189f48083278c1c0838913ca2784455800c805719944f940198e0233cc31e401780be1aa45cc4011a8aa55e486585a08003000401580a30082104c1e28047213a005c00890a1038e17d404f80da802f011c84e80010082104c1e284190032425c00b8f0f0056028c216909f0bfa44d427788a500b500460158fcb002e3c3c01d801100fe102c022909b093a012400c9097076a00443aa87d70872162c2e5896d03c62912024c047213a000402084130042006484b80452136028c739844f08aa04547c64047808a426c00c9097002e015478740418032425c00b8f0f0002011484d8011095212d484e90a1085653d40a4840b0eaa16fc0fd40198056005c787800126e249ac84e8047213e006421780411f1a198c1f7404780020eec20984bd24d639cc023811102ea4b8c0e891b0808f000425a90a1002e3c3c9b8909d01ca428c248802b1f9600ec022909b0126004480881bd008e4244159923a808f000425a90a1202206f400b8f0f01ca428c06a80d700c6011484d809300563f2c00880470eaa1d643c292630726425418f9424808f005c78780e500563f2c01d801100f1005e023909f000201241dd80a300a202240b89011058200ac7e580ff008a426c00b909d0926024c008814304d609bc851906121220acc07386bb0fd248d40de81bb211e428484a84b5254d01260158fcb212e0124022909b076a005c84e8451008e427c286842907ba1f7c3bf8011009628dc0b8901101fe4c5a025d097008a426c00b909d008e427c214802b1f96012428689210b161144000959527520a7c69840178056028c00b818b25e247ec087401780024dc400084a9002e40440e181712699005e84f9097000212a4739826b20c2005c19f8f8c802f00ac7e580ff00ca011484d83b50092024c02780170e7e1f143c3804a809f011484d83b508aa00ac7e5850d0092014c1f080ff002208440908779009e1e02029c02b1f961f843ec804f8f8a1e14025d1d32142014c8ca401d86f604da000c001036e012c7398f0f003a484c04b8e7300963c3c00e92132132109c84f85fd009e3e3427386cb0d9e4e0c357832e809f17f40d6847b01d500760158fcb00760074022909b21320044aec404b803a4264022909b00563f2c008909d009e54443f7875f00963c3c01d85108097013c02581e300820272027c001036e4532025c0411f1a4274000804b01ca4834787404b808a426c00e90992a221fbc3af80411f1a025400081c300563f2c008901703623c3a00ec0010386011484d802b1f9600440258f0f0076007412e817501fa02cc0899051016217cc2fe90a1213a45340dc858d01ca533200ec04b1e1e000484c909f0a66428403d801d24fa078c00081c3009e450c7c6909d00ae01ac84b407ba132427c29990a100963c3c00081c3005639cc03d81e302b207440d78971147101ee84c909f084e00040e180db0002044c0158fcb0076070c022909b21320edc03480930022013c7c680950346450c828909d02020394035807b212e1d541df873b03e600d206dd09f01461c3c09585d50082047417240b185ca073a027c0010386450c020404b836e000684c90110096000429b909f008f062c8fd92f10056028c7c6810f0081000680880010f0e4844025802b1f9603fc008826b20c2011c9bb4001808a426c84c901100020edc24d804b00563f2c07f8069012600440a588612b8a0c7c828909504d64184023843b0ff21d040fb91ed211d012e8089099008a426c0158fcb00223c3c01d804b0162013ca8840b1816200ac7e58001202203fc022909b21320edc24d8011229a036c85082970f0e1fdc21d40db814639cc09c953b2329012e0588f0f0002404484c853b0a6e428484f81c70be6012c8a1914c809700ac7e5803b008a426c84c83b709360044025909d01ca0a4c03d404ba132011484d80112316012c2c5847b24523e343fc8759240502c60158fcb1e1e00ec000901101fe011484d90990936004484b921301624284035909d2316162c91487f90eb201fa035c0452136015600894f50eaa1f5c911404b814604e2000c02b1f96404407f80452136426424d8011014639cc2278001213a01ac84b84551f1a025402592130162428425585f523ea13b48d1805505d1013e3f587ef236a1d7ca3b9442809700ac7e580ff008a426c24d80110096068c8cd9051213e06d420f8537262e013c3bc406ba022000484e844f2132028c08f8f8d01ba3c3c09c90a1037a01ac06f80da827317d49e0406b81ba3c3c978909f0a6e00ac7e580ff008a426c24d80690126004405194430fd21e24137806b212213ac48784ad21450376022909b002203740cf909e81bb03740158fcb01fe011484d849b0126004405185fd09ce4f0414890a1037a01ac3f4411fa022000484e844f008a426c84c849b00563f2c0088e73034606b482881b5023e424409c8f0f0076038c0a8909f0bfa03aa0a8c4270a6e01ec02787548273))) (q (ReplayFast.packedGroup 6 0x45b450b8ff7143222043a686bf05ae54842de820f0155025e3338047012e28740e7846d012e0bc43498a1d039221e48b68a17144a288c05981230cee2864054878b03a1025e50b8a23144a1bfc04b80b302463c2a04bc687143a025c4e69615142e288c9ff898d0b62074650989bd1429073e0e4887922da285c5128a2313fa018405686871426283c4de8fc7142a02cc37c866128460eb450f802b1eb227320e4ca250732288a0dcca2300be00ac1bd9615091e27320dbc373143906d65b3802a808f017c02341b186a6017c01341ad8b663e9c0d6410f821e269a0d6c9d5033e06b44e981b1109e205c5ad41b187ae540c33189d8835b067c33589db0aee198c4ec81ad0362211ca8183cf1db61ba41bb8873139d06c6428873513bd06b633189d913a20f54a1989de833f2844020419d8b8615242f3419789921f220cac7031e15064e428863a830f13e42e591cd1d86224442488290b22540a0c0c8170db905be1df860882d70f4c22e41518b720faa054d17f015105260298bd4827307d4875412b807a48ea090c4f728d6531a088c11101e5047e1bb8ce2822319a494b830b136a123c78140f381e6336c05f896881e7017c56940eb86e602ca06dc0a5178a395c0418bc30cce2efc056866101b50296041866b1785020e0418bc10cc603aa041c0f3177e020c72b8bc5014a02b2041ce5706ae020c44a95b106fa269c5e340f381e619a45e240f3810622047a240839cae0d5c0888bc5014a02b45df80f30452020a079c1111cae2f1405280ad03fa2efa075ce57178a0294056865d177d02965e286b91cae03cc5e08bc70cba2efc07580a481e7395c1ab862f0e0203ca088ca9502222e2c1ab868d16f204763a68801109a52241ea86010c1d04463348bbe821f180c34e88911126225442488530e9a540c492841d0d7903f67b5801681e702cc1d0871b10f245b4440874d17860a04480890317822f1c76189a70d3a06fc1c58f6f2a5a3fc206dcbc1208a22043a68f57041e1c5c06d83cf014a0d5c0578b2d23662f0a075c24d073221e48b6887b1052204438b89050cc218340758bb301e60c145d38ff70d3610d49b78c4281e71c5c2cb8016814b2f140798bc7073221ec41480a481e72e2c34386611782036c1ec9383002d02965e28ba70e061c6c43c916d17862e2c942801706ae02cc5e380a51766381427c94cb0e7103ae5e2839911021d3443d8bc3014a005c06e8b8b13023e5a06ec44525e60bb40c940a5850202cc1d0890112062f1c06e8bc10c1a1e4c05240dd873222043a6838c814b2f1c5c5839910f62124306871518e60c1c27f86f90c221a34482886303ae188c0528edc81b701dc5e240b381b632e4059805f01ba3174247835681b719a405940d19fc61c9c80040b380be2d3c0598a1b06ee0caa059c05f169e036c0598cb902ba017c65980fd127e04ca059c0b300be2d3c6598c7101d6034450d80f32899034607580d10e261c4408740f38d3203cc10780af138d03ce5a78111109e205c079801707ae17ba088c62307ae56cc00b40b39976044465c8cb318e2320c1ea866b196e13141d380b2822b046c9a5411180be32cc6388c83169e32ec4cd837b002e0854563410f8cd232cc3358cb718e232d402f8b4f17ce043c1e783d71f9e005a087c93b127a0dec65d8101aa062124432884722da1a744d383a71d864e6ca9e86be81fb2d3c05680da81d7317406ec05f06ee2d3a06dc37718b903464168c9b0af631c400b866301a232d440a884d0cd218b465940d198e2005c5ad8669196502ce3318cb481471a747f9409f9fa2424a04ec3730081025e1bd8040808f00ac1bd89cc808b0ddc020c05f0057010402289fb13ce028c4fb802b13e213244f6901f0f9100ae02089e70056028c4fb89fb0aee011c4f9866313ea025c374894313da0f3ca194097808200ac2bb88732c2901fe34e873521161af2023c02b008215dc4f380a313ee27ec455804701a213144f4404193ce00ac05189f713f201044f980970cba01fc1f489f5013a02ca015c9e713f627ac01589e901b627cc1ec80a313ee13141d3809f13e9036e33489f90056028c04b89f6805700ac4fc804103fa27ca015c9fb00561bd42d992fa816727b405189f713f627bc9ad87ed26bd02c65ad8ecf2609028e33389f3008219ac4fc402b814627ac4f6854f13e2279c75d8883005647844fc402b8cbe27d425f83d70055028e4f687092ad227c44fb80a313e6279c3e7866913f1028e4fb956913d627c489c89e6813f010433189f8808f15dc023865b13e9011e4f68709008e569c27f935b1989011e4f687090b621ae466285bd26b63d9c27f8f168083011cb0a868d115601044fb89fb073221ec04f89ef0f1602a44f589e9137a0f647cb93b314aa145204fc0ad008227dc4fd839910f6204421f837d2a6a17044f389f10ee219c44f5404193f6028c04f804707321a3443d8881110621243fe87f11086278c05889ef008227a433789e681630e6443c916d10f620a42e095a31d8654d434d89f506d64adc9cf404191561bb402084e2814702b4b0a409f93e211b4b0a409d918a13fc90581a70d41025e4f4851318d6061c4f8407f93ce155c4f6407b944e27aa035c05f1669016e3398a8680ab07f4199405380aa014c11982290f8d01560fe805397922eb40258b9f0a9a) (q (ReplayFast.packedGroup 6 0x3ad20e4c01102d6478c0e881c90816043c1be93b7156507268f1801102d607440e481ef03d230420f7c01100b61ca437491e30b86473426389a118123b6c60541d1822230bc02381e91879072600884050d3a05ac39486fd23c6043ca1982c91b4a0df41eb85cb276e2ad44918ab082d700440e486690e5205ac37e81ef0992011c0e8837b1eda265458941d1839205ac00887290dfa1ba433481ef008e1ae418581d1296207da0f7c2f901e6102c30184c10b8642ac448889710e2210c29885e683930f24334816b05f21ae418580110e521b9c3748663099207bc2a881c9222507be2f080110e521ba46f381d103ee3b6c2738d8d07aa43f20e8c55d03a1072620285510bc2565c76b84e7226e450c76d914f03e616fc1eb93f71bf105ae0f480ea8263105c20c80330261055e8dc852a802319a40f481570022198c335837b02d637ac7088e07164a38546b98551099217b441e94851b923dc4491853d0baa13f489f416b8cc61ca437e801103d219ac1bd80eb02d637a459184670b86154455e93b682d700440f480eb0022198c8f1837302d64edc1be81c9182a102c17c81e10e96067a0e4c119193d055e0ab816b8022198c69f41578cd2421c9e34119a4ca170c2a88897108647da008c1e900be198c0ab91e316762f4c08c8b9d152a2e3c05285c30b720d940158011179e57a46a041578cc6055a08cc6630232055e02f8baa8233017c8f1866317a62cec27a805b03d202942e18c87101e206c0f091d50055016e39486eb0cc6046418c81c900b6055c0b58bd30cd62f3c0f481e1014a00ac2e18011152a2e3a0b5c12f00b6198c37a816b2bee34fa0b5c1ef00b6198c0b58d7f0236293a0b5c1ef00b6198c0f4815702d6083452d8a8d151229ec7de85490b8607ea106c11b1b92371400b84c70b8615540fdd11311c244620b5c66513220fc40b5811b1b7a104487f416b94b62a3453d816b147d04be097872882af016c39481190dd2198c0ab89711b51055e39486eb02320c64331805b1756046c0f08a6880b719ac0ab805b0e521bac08c83190dd225c40fbcb971b5e19a46d5840b1b4e043c1be93b70ea62c120abc05b0e521bac08c83190dd219ac334815703ee2e0c5b980f308ce4ccc9e28b71030e2dda0fbc7290dd60c643748663080a07dc7ba93c50a5602942ea8e0524d615448a741f7880a2e8c5cf8b9b0d3a011c3018da500fe551c06d85bd09762e140e7c5b30bfd055e334866b00b6072408c87290dce1ba433183a105f207a40ab9333002e073c0f9c1f31b86180c96d839b1b6907ce0238dbf0736180c96d8db2839f35244b1895f08ce03cc1bd830d0475055e0f486690cd6016c0e4872902321ba433191e303c2073c9e2852b24d655dc0ab81f3080a1754884910b0ab229da0f9c5d5033e25b4a3a41cf89ce005c4c88989031e011c6e185671b09063e6c085671b7d04ee2aa818e80b714240e7811b0276198c33481e100b5073e09d87290dd6046418c8bb10cd22e0c7b58bcc83730f5ca19413b83d21ca43758119063204ec0e780a50cd619a45d6840b03722ea20e7c13b023619ac334840b03c229945338a6b03730f5c1c7413b837204ec08d81e10a12067c335866914fa0f8c25f413b83921ca437581190632478c05285490b8604ec0158145031f186488c413b8b86152427a81c90e52046437e813b0a86207441f85e6827704ec0c791970642098484f41b98e521bac08c8319039e06e405241df8b86262c85541cf82360784334819f1ed6011c53c41c983e607bc33581cf23c607a40e48c231852005c0238c0a839307a433581e103e6077c0e791e30236280c0e48a0483e707bc0ef866323c6309c08d81e1141107be08c897f0e51077e33581cf0e521bac08c83190dfa1ba433191e316762cf434e81df1eea4ccc9e280a5166238149d741dfa3c61ca4375811906322ccc8f186630e521bac18c8b3b166a2cbc7b581d38cd22ce20e8c3d721fd073e39486eb02320c648f18b410dd225c40f08dd91859072608d91e30372078450541b98d3a0b6a0cbc0eb01b504f602f8148813f3f5c04f858f0279048e6268405186102a622b9236812f0ddc06d40478aa2065a008c0db0aaa1cf441d916d17a6495c5a94007812e288451288af0372011c34e8a1f0c1a004438a80a9000e28540918a1918e60bfc0994123942e048c5124007812e288451280470d3a287c306869b037228740e4887b1052204450b8a2304f2284c3928007143210dc2e593788153025c5108a25008e1a7450f860d0d3606e450e81c910f6204450b8a23141e073c50a827914261c9450c85cb0151073e50b8a25039e2864091c5cb0245073e04b8a21144a011c34e8a1f00221c543068c7305fe5852091ca23144a004404b8a21008e1a7450f860d0d36285c27c8715033e155c10c83fd1e4502a650b84f900220c7c0dc8a1d039221ec4148811144628547be853f28c60c6c2c9837707b64c82008ca23037228740e4887922da285c51289fd00c202b45098a0f016a0e5c4de8fc71072285405985bd0b9616c450c801127fa02a4055c05f06d102a6813853b235a43ba023c0ab037228745118a250dfe507c05480468157025c5108a23039222043a681b9143a1af425d8a2510f245b450b8ff714320f3c8e78a1307aa067a054ca23012e28840e48a2510f2) (ReplayFast.packedGroup 6 0x235c1b988cd0c8a0d0ca98953303fe3e440d39052839313ec0e441cf8dee07f4972892f277e02ca0e4c05f02ed0296052805f0d8a23b40cfc37111d105de4a08373120d03ae493837300be23b2052c1e9014a05dc0e4805f0022151c04780eb03a6075445d819f09f216fc93a882b103a47ac0e741d583aa024c04781f322c216544ce41f3905620741b9866307f624cc27c85bf0d4a24aa0eac0110a8e023c049802b11f623c427c85bf24ea20ac40e86a507f6197c3d0890a81d703ac0e9c8fd06e624da075c0110af603ac1b981d481d703ac415881d102623ec47888f509f216fc7c7882f03a6241a0eac0eb105620744098931126624ac27b85bf1f1e20bc4a081d38cb60fea075c08f01264eac8b08984814b26bc02f80eb0149073e33183fa8393017c0e4417780be05dc0e4c91106e625220bbc05f051a554a04dd17f0135059e0bb86f90b724f8c0568adb039202b454987050c2e059c2b487450e3507260568061193208540bbc17700c202b40ab871719f207240e78ce515ae2fdc66988670d1a1c1426180770e3a33d443d88810ffa047422c8db919ed073e03080ad0daa33441808eb8839302b438b8cf900c233a475c8016831f31641b9805f16c102ee2ad8145017505de02f837106ee018406d8b47015a1b54727416b80be393a0abc05f02d605dc0ab80ad05022dec1ab818f0732220c42188810fe221ec3fe884906f60a041ba83c10cde2d120c7c157015a0dec0bb828116f60d5c0c78375169a17045bd85b70dfe1be44718b490f9e2d120c7c1770b6e51bc02441778502017c0bb837b06ae0dd454c8b6b169505de02f816b850235e20abc05f168503260eb8fec813319ac0eb8f5503ca07a434382f302ba0264aea864f040a1b4406492a7265a352c34040998d0e4e0c0f482f3074205740648581020a4dec8688fa30f6e430c04c800c81931be44c991d88137026404d80c9019657d209dc02b06e6001a097d27b0551048e019868d0c2a09f433f92b50d050146297805127e5030e6198c511bdd02c6061927e80230d8c00840a980ce560a03fc62b2691016e3068643231e19f2008c66b00be02a48f1805b03a602c405491e300b62d04008869d166a180c0918083165e101403f95471b4a12ec59885bd039d048e05491e31682004459a8047165d016e054805b025e00aa088d14f2b2e456202dc0a90022016c33191e302222ec40918b82822302c40888157028a02c405491e3027607a4041413b82ba170c09d4157802202a4205810f07122d2a088c15d0152004402d866323c619a45d4811101e5048e0ae8111828a048a058c05f022202c4054801100b6198c8f18b3d005605142338123880a15640bb904725d23fea090c1ed01b50446054811100be19a45e4411180be02c4054805b17ae07b4052812102222e42090d5b313422e7a088c0b101520294008856708cd02c6054805f175902a60f4866b02221ca402d801102ae02c405484671b5619a46f183d70c060be437e8ddd024235441bd8dd526962c543a88d8a8153055c054866b0222119c091854b0aa205aa091c1110cd6119c33480b105f2055c05480110e521b9c3748663024607b400b81f3031d05ae0f6801682470044088866b08ce101433480b105f2055ca1c8123122e44243318417285e10d2091c0a90cd605ac0888663226e4d0c0f68e13227d02c60ab866b02d6044400887290dce198c8f18c31185219a42338c490246152c1eb80b1226e307c22d942f064d055e335816b02221ca437484671286248c2ea84e51db6055c27381c903aa10b42148f5c83ab44f42178f4a815305ac39486e9296202a40f48990815307a4088866b02d6016c39486e90cc625ec05481d51fc902a62338cc32686464c759841504de09848fd888b1fb642dc0018ff520023f2415780a883ab16bc3ca41c99286248c4bd416b8cd605ac08880110e521b9c37486630cd249ac0798de3080a075454281c903da3804709914f198617548c9839b075e45220e4cde30aa207b4700416b822205ac8f1866b1ac105ae1e7837b05f2004430181110e521bf41b9920f2a06211c8b687cb02d60df419281c90cd633320e4c37d02221ca437e87390a7219ac650416b82220c2c33593b72af90446008816b079e072434e81f703c205ac35c81110b7a19a4079908703f607a40f541fb8cc649ac33487290dd2167c358861f03ca0332088c1110cd248f2088c01103923b0c4498853103a044434e816b0d721ca437e86630cd249ac0798489080a08e449286d70a8a55bc8869347221504460e4816b079e004408881fb0c2e0c741d385bd097617fca0c85b307e107ee331816b24d6078400891e328e219a4503821d185d044633481c902d60f3c00891e30d3a04440fbd503108e21248b6886527d104460888c2f008e30f20e4c1c902d6004402d866323c649ac0f481e103ee07ec6f0821d150107ee8f1866300b61ae40e4816b24d607a40f081f7002213240fd8a6f0ad6382a0fdc4050aa244220fbc40b033e359c0a28555205e4ba47f241ef88f2139a0e4d1e306e62fc20b5c0110e521ba48f1816b039230d40f78c4b183207dc62289431ed630b20fbc56718423dac76d8c2c83df05ac8f181c9186a004439486e90cc651c420281ef0aa2152c6228943185907be95d9108839319a40e441d197c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd437c85fd235105ee37a86f903a5037e37a86f902f61612021c1b304b218bc0ca800b0dee1be4079828d008638bc034ce871d4a108474f83f108f639147498c5704be39ea021c0f3032a002c37b86f9052638847128e29056201a420f8e2707e2119423d844f1c56385c24d804301be0a3c91681bf232a38c2149c0f300161bdc37a86f90e5610b42138e9b1d060fc423d844f05523904147835b02ba04da146ce1d1cce109c73541b3832a12a407981b31c3a07de735842d265639920d9c2590dee03cc3248643095218bc37c81b303ee13ac1f880ef051a0a460058e21085a3a020fbc72d0e5607dc246428d851210b470f8c571c2d0a2673a8c571c7d07deae9872b0dc219f20d9c00b04b2190c324862f1c5e3a1c74c8eaf1cf6018c07182b1296a315c3d687af1c8a1fdc07795d32b7650ac7548e9f089e0ed424f843903ee07cc2c58ead0366462210cc0f30df208646f242598dee1bd4336419584d20a247458e230df24ac40ca80f31d1a109c12c8e928513388c37a86f901e610b474981d38bfa15fa0cac6f70dc21b7c37a941081f71084079400f8dee1bd4310400b83a609b4079828d085a002c396872b032a1234add91ad001e0a2424284a905ce0bbc07d81db03b9003e005872b235a1cb40ca848d2b76003c242428d80161cb43958195091a56ec1368e8a832b1bdc37c83f104da3a2c079800b114e09b42158e90801709b4746826d01e61094748826d05121b3caf2819500150a2e745847b1c79077637a94f0801f003c37a86f904da1b3c07d81dd02ba28e4a7541dd8dea078c049400f85121b3caf2800b001e0774783428985121bec46742898e560994153427f9d2a14ec72a41d384da09bc71141958e5a1b7c37286e3038a071c0e181c106763a542d081d90dee1bd426a816703d5061e74884251d19047e02f800c81e70a4c079805f15d62df2079c0f300be2e0c08f80f3017e0fb2079c29108ce09fc0ca86f501e60a2400880bf0a8e061c9d98a9516ee074c3d341878516065414484d3032a0a24008854701e60a44383827f0dea0dcc9d98a9518de4fe47bd40f381e6065414582910dea4bbc145819504fe1bd41468d31030e4ecc6ab428d8d6606520c3c467030e102a13fc27f051a017c4be428d84fe3bea079c28d01e50a4e3318194852319ac0ca428d8cd2065213fc0bf0d1a26d20cac289032a16d4145827f280603cc23680ac8513017c781419580be0a240ca80da85130dcc0598195881609fc0ca82888517017c4da428980be0fb2143c1d301b502760f0809c850746b43a3860d20dd06562a98194800b16ec98a83e9045e087c00286da84ff31e402f8ef680df08bc037425d86ee097213ec05f15d1089602f82248433158c10c4225844a0ddc770427995360dec56c425d86f22a5a12ad44723890936056824980be2f6a121c5e925b1088602f82211755028e1b1809880331a74301831f043a006476680a31eae45bc440833910aa1d343d789251fe2125407381f680df01bc119423b873e4e3469b42258c262d1a110c373193d087638f83991a06017c1cc871b0e062ec41bd8b170e3e19c423042198ad2005a054c6e10dee576a024c0490151085e024960a8257012409540158092005210ac0492475084602487b2841b012491041ff809254520fdc049245507de02488e483e7012492241d5809249620e9d0312611073e3348a728393017c773419f8aee00420bbccaf00be2eea075c0eb05c504f65da8373195104ce02f8b628203046c18740eb86f6111a06ec05f0a3d033e273902c814b20dc18a917c813b017c0994093813a001a048c0490201023e2018407081502363458441019e19f2024c08d00be067c024408d86ee012602f8049014a0e640ea404981d621ec02481c9027a023c02f808d0f1605dc05280ad0116074a046c1771e32029434387fd27661b8c370808d01220dcc4a6877b125d024605289150ef623ca046c093011a501a047c87b00be091c414808f012602440e7837301b9073e414893106e6024209ec0a50e2e25141b9813c8393072402f8373014a1c5c33381488393199c4a240dda75624da048c08f01260372024c0eb009221ec05280ad0fa2072448f89bb1282023c04893ac8393029405681c9050221ec32887d1039e017c047809111ce24549d688e8839f21ec3fe8373039d075648a8373129907260e4805f119a0dcc46b41c986f6017c31c40dd91ea4eac47e4049814a03ac0e48049011711b40ab404981d607240e9887b0392029441487fd0116023c049808d01ba0dcc0ea8671129a24cc0598599276a24dc024892e83ab0dcc05288290ffa023c049808d12624eac49b85af03aa02cc9da855f03ee24ba0eac3730126023c41493ab126e029497786e30dc225343bd864b125d037643d81c9109207540528829011e024c06e88f5275623f40fd92ef0dc61b8448a877b11e607b486e81f283f7024c047882911ea4eac47e85af0ffa029404680db276a157c47981f7a81202bc22283cf272d037643d88490392075443c916d11021d3441487fd011e024c0468671122a23ec06d8599276a42ac47e88f301ba0fea0f9c0a502771c5c09d41d58116023c049808d0c8a0d0ca9895330442083c649861d07f618040ea9057034e3e7a0eac7150df6042c927803483a7185c047808d0122) (ReplayFast.packedGroup 6 0x267c01340fd808603cc023813903d203f209cc0eb008619a40f48df0808703ac07980f5027234343358d0f19fa050c0b586690086342a0a1c0f519fa03ac1a9866b1a1e04e468680f30faa342402380dc827b13d40c086328273198c07540f586ee0722075c05f01ea3b9c0758ee281eb017c5b180eb80be03ac09e80f502ee02b4075809c81eb017c47f8373127103ae0bb848f00be03aa06fc3d501e502a626280f281030f5c079404383720372007c05f1799002e06f80f301ea003c021800b0dee1be474b8e7f0566020474881391d1a107c74580a904d60fc435c8e63089e48dc145413980860204748800f0dbe1cac13083172b2d020607980f5084610a474680811d1502a600780a881eb010c13881dd008609c40c58e928153010c36f86f504c202a2007c00f01bf09c4021400f801e010c06f80f501723a3207ace910dea03cc37c842302e5037e07a84ad28e5003e079800f1d22037c02186f70dea19b43218e8d0846107409c8e92801f12b402180f501be002c73f86f70dea03cc275826b001e19b47318e8d04c218bc0008c572b9a38f414587b523f6574c1d9841f0fde3a3c749849b0be205e413f840e81bf1b1c02180df02863a340b684bc8287010c06f80f31d22107409cd2f11d15037e7488e9301be01f474640df82863a2c06cc42901e501f621180f2808705ec09c80d901e601f4213842d085e010c06f84df1d4504e6ade80d880fb04e406c80f300fa010c36f872b029e389c20f8e290d8e4d0c9488316829f04e406c80430dee1bd437c83f109be264a09cc0d901e6010c005872b0da238b421184291c52050c71340d9827203640a7815682f7010c03e86612685055e021800b0e5602e4368414f830e0366079807d0b7a1bdc37a86f901b20fc40ca80df085610846c18ea30be2472431f40df81e61bdc37c83f101be065206cc0f300fa1bd437c80d9032a055c2158421029e3a8a0abc0f3032a1be406fc07d0dea037c0a7c5f10afd036606c8ea50df21bd42bf85f300f90366079807d084a03642f986f901e610941a680d980fa010c39686e31d5612ac26f8465016d01f6021872d0dee1bd437c86e301b201f4079814f02f606340ca83f108ca11ec22784df0b3e264c7528ea91c8a12841db81eb09aa055c3ff82630ec10656adf82d4831b03640c3c0430cc2565a0a7c14f00fa036402180f30dee1bd437c81b31d5a10b44c984df07e23a820a7c07d01b2010c37a86f9029e264c02180d900fa053c37a86f902e715fc749414f8dee1be426f83f101e6137474584211d1a10648d6918680fb38c40a78e1b02f638bc29a817314aa01f470c417b82f60362083c21d020e10ca0a7c6f50df2053c0b985851c5d05ce37a86f91471053e0b98e22826f107407940d981b2010c005872b0da21bd437c80f30172053c0c381372b81053e06c81398dea1be47178e23026f06342c240df9d363a742128e2681b31cb42a385ff2b79029621780f28087010c079407d82fe388a021c07d01b2010c37b86f50df202947168e1f01be389c1f8844f026e387433681f50c5e572c62b87ad1c2e1fdcadd93bd1c5238ac24a83b7087504de05295c881bf0294ae48043014a38b420e8e290dee1bd433686431c66126431784291c5e01f407380d91c3e002c37c82731c3a037c0ff8e1b037a38c42f991aa814b01f406c804300161bdc37a95b9014a39e409b95cf1d5619b43178e9104d2037c7348e5b2b9a315c9128e430eaa4a0c0af81a91ca104de02180a5026e3a8c2138eab027209a474841398dee1bd4021866d0c5e036473c800b2b7201f437c8e692b9a48943aa928302ba161209bc6f70df20fc402180d91cf201f4396872b077656ec75b95ef1c8639a43178c56814b01f406c86f70df210ac21280a51cea39dc1f895bb2562050c2278e391cbe39f415986bb246d0296212842b014a09a474586f925623a32052c07d055e10bc21580d90086002c37b86f50df209cc33680a5026e399473583bb2b76050c99d80df1aa638dc7378e6d1ca6391c24c81bd1e3502963178425085e10ac00595b90dea1be4ae692250eaa4a0c0ae80a50b0a3a7a052c15d0dea1be404085851d49020637c86f707e21cb4395813880fb0364021800b0dee1bd437c8e851c4239c4adc807d0eaa4894079842b084a3a0474192b1028619b47308e892ae101f600586f70df21bec0a78e81032a4e2c8ff807d0102398471d803b02ba392473f80a51dd202bc1fc41958016053c740872d0dee1be4395842507e23a0c09cd5bb0919036612c8649008606fc12f80d8826f577473440d9830e03ca034c42501e5010e021819500161bdc37a80f302f619b431780691c4238bc70e80d91c4e107c71484a90c8619247198e1f2b9a315c3d68e170fee03bcae984eb03a638aa06cce1d1c5e002c71080f30e5a1bdc37a86f90e560fc423d844f034a0aa470b8219051e174426c84e1026e1d940ed87af01b257341678e1e80d31bdc37a819502f619b431780f300d212a40fb86f70dea06540bd866d0c5e01a4254932b01e605ec37b86f5032a19b431780690c86192409c842d0dc21cac14882892ba619f209cc4a900163a1c7578e7b0272315c3d68e450fee03bcae995bb09d63aa474f81d3889e21d2034c0f300161bdc37c828d052601a2021c17b008506fe12f8e228367)) (q (ReplayFast.packedGroup 6 0x158c079404b80aa041a020c00f00be012c02980db0abe478443d88110116010c05685bd0d12181c03780f305fa087c3058233079e0102056c05f00a6036c37f87cf01e5022e37f855f23c221e48b685c71106210c43d88291022006428285c1258a3afc29f873d0625003e02f80190a0e003c04580db16d62ea204ec01904f9022e02f80190115012e02f80190096199c045c1e915d1012e02581e100be00ac04c834b0039012e02f80db0032199c283800f0abe47844418843033a3362020c3410a1e010c27981cc8033006430b809d0096022c07980190d1a0874440874d10f61ff4424805f00820f54a4493050c020db4307866115ed0276020820f043a21ec42480df0c45022e175821b0139010600c80410d1a026c05686170139012e30b804a8083089407e8019874a02b400c805f0696026404581e10081022e0cb81a506e60e94056808b08da2afc35a80b2834b091c00c41978b7604ca083c1e907490066045801900be55f2071c59f0085006608383a5015a11b400c80e306e606540594019874a022c056801906e62b42071c21d11021d3435e869b01161b04159810718ea0e94056846d0696022c10e88810fe20c7c1d08715049e18340008657048a0ff407987af0f860b7407184330ad2155c5884107874a02b41a5805f01160874440874d063e0e84554801915461c54127800108da18341ab81970d7a1b0434d86a30cae09141fe87af01e61f0c2b482dd01c6041a0cbc05f08da0d5c0cac4c901e5022e1d2808b015906362788042830f0f4c07941818a9603ca0bdccc106e6017c5e541778d3205ce2d980aa82db10540794167a27203ca005c00b0795055e00590a480ff002c03f414f801637b20a1c00b25dd04e600587768267002c97d4127801655d2090c00b2b09042e005820a81fb002cafb40f580164dea077c00b021503ae005820881bb002ca1b40bb80164cb2055c00b0e61029e00586f2811b017c0cb405b810609ac041804b01e6023402d8f330c5650c4053800b2319029e079804b010618ac69b8f33286212a400e815d00c2139c277844f01de3e8c1bd835a80b7012c0fe800b0096020c030862b011a03cc053805b073e08ec273405b80b6463c91940a78096020c10f822f0096020c31580ab00c203cc1cf929b05f90236041862900950076002808300be012c38b80f3011a2fcc114801c811b0014041820f00be012c04682291532029c37f87051571029e1b987170202001a046c08300c2017c025871701e6052438f887b0ffa08a405380bb011a2aa45ca8b4106fe0f4c23187052049023605d871700c2017c0a4871f10f61ff402580f301ba03ac34d869d0f522e3c21b808c81d7002c025868900be018438b81490e3e22043a686bd25ca0a1a06ec65d009502ee38b806100be052438f88810e9a001402580f317462e14aa0865d1739029e025805f010600141148a990096029c02f871700c2052438f8883108603cc06d84c9252902361e990e8800b012c041862b000a0184025851309ce020c079826904d602ac1cf40058096018432e83e911d611a40468695000a110c69e40aba0d64aea051cd7906ae1f1c8348d408107012c0fe823280ef16b402140618cce012e02f804b0106028c07980ab0016059c9778aad0e0a018412e925f16bd012e051816703c6012c0518061015646041bb802b170e02ec5a3404b81e6028c06e839910f6212443c87cb11021d343fe86ff010602ac0b385b507aa01dca4486230c021b64005837711c6012c30784c50d1a506c2318aad0746315c19140dd81064f5a055c08300be4df405180dd02ce03ac041806101ea02ac3ba953481571c5c05180dd02ce03aca3c808301560e5c07a888d0b7a049c9fe9027235a43bc29d8bdc81eb002c986837b25de2aea075c0f30146020c0b58563201a018488d835119cd0376051816703c6017c00580f30106028c021816725de40346b8871910f2206c8b18279155a3c547c140cf80163ebc10140a384fa020e05680a30916020a051c08303d202b40f08f13019e0dcc05991e110f245b407980a301ba132465f40dd8dfe472c2e18c9c819f02b45784083801602fc07980cf049a4bbc0568bc9010602b45e68e03010602b48028b38819f02fc0568aa101e602fc0568bcd073221e48b680dd01b6033c0518bcc81bb002c07980bf015a2f341cc88791036033c3498b3903da16a401580431e2a2ea2067c56f0ad2048401540a380160bc434986772766010e02180f50265010e021813902ba03ac0f492e301fa02fc07980dd186e373c0a280cf098a028c6fa40cf827207a407e844f01d602fc1b180a3019d037606e81e90baa04e407e844f017e03cc07584c30286053c2e183630146139c88a414f81d619a46e8414381fa03cc26180dd027203ac05f83d50286198c0518221074e37520a1c0fd01e603ac06e81e90baa010c2e185670286198c61c4143808604e40ae80eb25c63f5209cc1e114c603f40f48a7101d603cc3318a750ace073a07ec1e901f9043e1cf80f281fb03f407589b3002103f60758a9501d60d940218c1d1902363c5248d871eee0372021c0eb00be198c0218bb706e632aa021c0eb0cd6017c2ef804301d619a402f80f301ba03f45d28dd1021e0dec1be86c3161d03f606e804301d619a41a7805f01e6011c07e867906ca) (q (ReplayFast.packedGroup 6 0x2a0c5338047150d02b610989db13b202444ef40a39396084c503409b911e28345038a0b28a6282204cc005002215ec2dc8523201e047c31387210a3202fc06782271ee2055a049c005002215ec39385b90a46403c08f92e303ca03340cf809b0c4e198c93587210a32026404985eb046e3af47698f2d01c21254051815f278e033a051c00501fe00443908727041e02741d5825b1fba000400a81bb05760c840ff81d4813b03ac459409b8d9607ba04cc0051dd6026481480fb03da40ac81686632b2d02667758093800a0044291866324d608ec2f580bb03dd022e0e2839c80c3088461f85c3189d016e02d80611e7607748934061837203ec79f405ba2463ce40fb911e80a73ca487981f703ba43bc93590ec809f198c002404186ee28b2011c663082d00768a5915903ee3d72002c0050209003615880e7067900160f4805f003a02b400e805f000a0dcc0064005803a001402980b70186024c02f837301b6022c0a481672c09007600280b70186024c020805f003a026c05980df00b606540b382091ef63ff434d8437273e0dec3468060800b017c0ce8005000e024c020805f0046028c1b98fc1013a02cc06f805b27f2013c0df83cf02ce179441e868d01321ff44614099800e032404c409d800a032434c8ec1015e0274175812e816f017c10d8023044a136a04cc01927b202da049c05f0131010604986890081024e9c1800480831a1c3364019800e06ca007c0d323c9001602f819d045e04cc08281e906e602cc02d8019000a07f432e824903521a740f580de800b041400281e10125001600283730032003c02783d9026604140f4805b016615848278811107a06fc39e400f80820dcc00782310209092605984c7009d091e03481ed1ff64cec7fa40f382ee03ca122c51b0342082c0d9415f9e0a40240af8fc2847701a42818fe0846f120c7a38057034604741fa8517077608d6105823700d2442c82a858d22090176315823500ba017c34c83551ec908d62dd80aa846708cc795806921f108ce09b81ed1e5908be02f80228293036c0ca814882c740b4889816323723cc2075c0eb04e508ae87e8f3101f6441a04ec1e10139082e105910e8453035406280cb0f3d02b61b980ac844b0dcc007421f9e6e440c07d910c80830dec1b980408107020c397421d826e07b47f0804d1da5086e02f819c84333e84867828f20e9082e88a858d20b106ce06480e280c306cc030420982ce1a420e3c007019214a2099c05f014501560e3914680a704cc02985bf00a903ce21880f28407100407941ff87fe03ca0fbc42701e507b621580f280eb01d407941dd885a03ca0edc3d101e507362b280f28373107c07941a58ab203ca0bbc40501e5059e2a880f28277157407940438b42010a091c5a3008504762d280428233169c02141078b5e010a064c5ab0085028e09d81b88107185c1154023804604ec0a44023801a073400280c90086041c05181a503d2036c2e084c7239a1a3409181a901e6008c857811d0d36020c420939f060a17942a38a5e820f032402186b9039a0014006817701b6170408c81670105032606480a30b5a1a6405540c9820e113c0ed81a503ba1a6cada868d04f64e7c22480c883d7152434841db81460734002800d03521a740ed41dd839a00140edc02301e50736006813b034a052432e81a903d2036c0568047808e03ca08cc0db0232170c05641198292036c07984c9239a06a40e68043015a04642a88eef06d6026a0e6c60d09fe073204ec58702a1008e262800d134621943fe83d50606083c0ed81dd013a0bac11a802283bb0e0404d41db898a551c369873683a703cc3b6835917c2261c5f441cf829e52a20e4c66b00be04ee0d2809981320672082c05f034902660f48f7f0cce1a4c0f080930b12041407e813b07e203d417890df017e026407983a1050246cc7d4826704a63d2485680750d9105ee1c2870a800b00140bd41bf800a505a061c005018506e6002887e836700141a441a9800a1e420d2c0050d2d067600284ce8277001413a4133800a3f12083c00512250406002857281bf001465140ad800a2eba051c005172502760028b6c813700145ab408b800a2cfa041c005174101860028b2880b700146674055800a37ba029c0051c19013e0028c8a80830014567401d800a332a00cc005192d003e002894a801b00145ec400789fe010a002c00700aa00141d24007813a001600c8007000a0922003c1e9043a22043a680050cce197402f80a301e50016003800503c2017c346809b0019001e0038055013a001c175800f0d320a94118400f83d2007400780190082338410e8883108600640598c8521c232fa007c373001d0076020805f003a0d2c04c813a8083001c02a800f06ee0dcc00c81e118bd001e04587170082228c0278007015a0c7c007805b1e49013e056831f003901061bd800e800f014c0568705001e1c7418f8083041e04041b9808b0e2e0104003805b06ee0dec02f8b6515aa018416f9018808302b4382871d001e0c7c0458041003a013c02d8f84809f0074303868910f245b4041822f043e017c06f8043009e2d9402dc36100b5037e9a08654815b01041f384fb0749022e289804080df017c6bc404b8b6604ca020c00f0032122a007c05f0082003c02a8d788083003c02a805f15320104025800e80a7) (ReplayFast.packedGroup 6 0x4408641b180221db20d5c01115d106a60088af683470044548419f80222bd20cec0112321063e008926682d742e4002416580222fa20b1c01117d502d600880b482c300449eb415f80222f820adc0112ac1055e00881ca82ab004498d414f9f9a00120a5d48d0009052600891e6827315f400241338e460012098c721000904be389800482531c4400241238022345208fc011031d044e0088cec820b004467541038022347207ac0111a2503be00881f081db004451740eb802228aa074c0111465037e0088b6881a700445b740d1802228b2067c0111a3503260088d208183004460040bf802227fa04ac01117fd023e0088c0281171c9c00240878e52001203fc01115c1019e0088bfc80c7004468f405d8022348a02bc0111a3101562bd8004809b15dc002404386ce0012020c011078d00f6002801100421c9c068803d225a3de4824403f80224e4201ec00500421c9c7ad403580224aac986403180220e5a012c01106d900860028041004a15ec0188055004200d4115805d0d5d0086018802104d63cc2010c00500ae433c021803d00020abc0188041004a15ec0108663256210649a190fd0922445401f8215004a01040de804c80ab00c4135800500ae01540188041004a15ec02f87210cc619a420c810f00fe0c2475b405784ca00c202ac0110922035406b90cf26ce010c01e8001055e019c0128041004201540f98331009901560128041037601360ba902c80870094020818b047900f612b8031800a19ac0028011006208e401a82730cc600f420c80cb01ae0314021403d800a00d401290751e6200f4020857b017e043a021c0d505ea1a3414140358082062c0124031800209840029075008200942bd80211e62018c390825b0cc619a4867823d2b561d543ab87d70ec600c4883810f258e0fc4b01844f0ba23e8404a80571e8e00d488783b1093610ea018d42f235a04c409c9117221e092c103832d05664e9c81681bb21e1009600286632226009401880431e6100c6008802504c200041359075009a0c7c20c841701aa04a4018815b07c9013600280250cd601340439117057a546420c80d504de433c02a87a51f41021e25b86b680ab0254020808708b6105c837843505061a1414c80e8809b035c20c4025800a444c020910703ee06e479890fd04de433c012866904c209ac7a3800120ea443c02a804d21e20b4c1659117218218dc42e40558022444c0fb8f310082015418f817101160f9202ad11303ee3cc413790cf0002010419c87b1236a00840b8817d205a3f8c29b814a809b0edc0b8817d205a00547f14025800a444c0fb8f310cd609bc7ca8fa1219e010413590750432098400082af03ea315c3d29519004a023c88b804d059a0b4c86090f103f20e0c954404d80220c7c35b812902e20f92020c0050082444c027804d220e07dc0dc8f3121fa47ec066826f1f4219ac130826b17c6433c0009075068e445a026c04f00aa01347984055809e0104889804383ba49ac87e4041800a19a400280210082010c87e80830cc60154087826b018101562dd845b2686015424340c1a0ea008402f802b23f609841378fa10002433c1bb925a808701040218fe325e23cc401d80bf800a4bc479880210cd20fc4227808901423e82044c48301e901560d18054808300440278089220e017c010802b017e05dc02040bf8022017c01080ec811300148d6857700424d0c15191148087001402f808921fa010c01086690cc64d0c22d9115017e15dc15140bf8106029e2dd868b0909010e02f8089005346e4087402180be057401080290bd6058c02191ad0456022630d8eb1000a1c8431280ee808700a401085eb02c606ac02185f30342015610581228087004401480210bd6058c0d5815d0b024c6c28d82450342015408e4029800a070c0108f3102ba517442f815525c63f8c0148113060e1c4c0b280a72226010c2bb879d0361010e0028713060e029c010815d0b0217cc2fc8043041646b41158625258d008e99f80c111150086010831f02ba577c8fd826104de41d47d0800102a6433a010c00501e2057405f92e32bbe222c8fd8089019a40b483a8fe3004200dc87e806502c203fc88985f3222a06f40648023220d03261d984a104c209bc00090cf1f2a07d4157820c817f057407880bf006e022205fc0bf0187098400040bf802247f481680bf222605840b18fe2817f00448fe902d02ba55840e290f1263603c4a5d89a520b2040c97890fd017e4c1c83a40bf864208441d883b30826441a05dc05f0bad02de2dc926b215102ce22f8004815f0d4c00240ad802205aa051c08104a9026e83883cf1e0a026c0f6959720e902767f18fe7268600ba04dd07320e203ec782409981024a8a023c7070e120882008c1e10021006e33480048023001400d8bbd002100be76980691fc100b620c810e8037001400885b90af6079400d82b50112075ca5e874880370014335819f0036065c273401b800a006c00880470e4e198c39080bf021e053c20b401b800a004439087270cd6198c023857b033e047c017801b005200b4065863129564b541a24093a3264d0c0874047800a16e499280050cd60014313866324d6004439087270b72148c8078519079e02fc2bd819f03ca047c06692e31de2024c0158099013a0bac12d83ab0136028c0568a79150a)))) (q (q (ReplayFast.packedGroup 6 0x242a380111c1e311c0ca817a802300242a3805f010201841bb8010806700242a38041007e00cc067808100c100fe2e181df02ee00fc08140418246019c07a403f8102475a014c0ad039200a40048055000e013c029803f0082047c06880ed01d605dc26040418052002402a8044807f017c00480552c2200a60048055000e013c029805f02aa00fc20c805700823ac401440418042002402a81550832010411d81c9033601748fd92f100b201247c9405da9ba256c3998f3680af002402a805303920492003c00706ee015c02780530012151c02f8bcd1682017401580551746028c5d8405d80be2ec40ae8177028a40ac0aa841880af001c027805f19ad001e08f804f0012151c02f800700ae0174069806301d20be43018055015a0204872408581e61fcca8140678012151c05140578a8e030405f809500aa028c056400780a6057400380670392023c0ca81250041001e027805300be051402e805701a6018c17c8603013e041c09e80ad000e05dc104902a80e30ddc0744061a7ea4712024c13720563e7488581bb01c222e424b82610ec201240004059a1da04dc8774053828607c2028ca9702362be2019c0c9032a048a00bc00f118100260a58017079e002402881c90066139c253931905ed00ce00b8009004200cc2208052806700cc02880170036072402f828706ee07a2029c3cf014d005e0288009040a00cc0e48053002e01640308021232a12b47c980bb027636ba030c07d21f212dc25a91011f26178c05d405980660144029801700120554102801b009e0184038802103d601f405292af010a0162038c00901ae013c00d80332c0609440008205095a12a487b822080c300cc0288053002e06c202cd26b1e59014e87f8009040a43cc027926b03c24422028c009040a00cc06a80c501ae006c02781c900be078c0ac812904a2014402990ff10de0fc406680fd033a410a029c0090b6a00cc062801b039249bc02980210bfe01f405284b521f203347964053a32a12b426c83f11f2501460f18009040a00cc0e48051037203649378021232a12b4254910b221a1ccc8774051801200cc102801b02be43ca019c14b00660024027820500a20784029405180120814019804f016e16e4065801b237209bc13580510a5e4ca430281e1286a07ac95c8020806701840198059014a036402780b70b72002424880c521f23cb406691b904de09840ae81711fc214a486680010bf640ac07f80e7055e08140fd81bb21dd01860198059014a013c05b8009063e081400a902b1e5a0984ab740598066013c05b8009039200848ca84ad00b20c7c102801500be442c88690ef20561ccc29a8ca480b3002401084ad03924654019804f016e442c886814b040a0054877902b0e664afa019c04f016e442200fc1110b1a417a00ac5b90259004606d8195179d002600881c90012078c96a4009802205740278021003e05c40be826f04d6098400a90d11fca039c20c902f0042013c0e4800922124c7452b849521e6510415b90c2802b008403e804f003e0984000801102fa05c40ae81c9002a4c7452b803303d642fc81588dd1fc100ce0278418802b01f406c804f003e0984000826b04de00440be8171010a052c0ae801b006200cc05b92af08363f7c876902920e20ec400a403383d60aec0f5902b221a3f84866832103761264103401f803e3ccc0f6806921fe1764884401f81b2029403e8f2b0bb23cb200ec18f066d004602781c90832004400e801f033606b49678991006607140e1814b03020944a20911900e20182019c15b02964b8c0fc401f803a004402784190036017c0d792e303ce00c40fe886f019a07fc26680b4803b16e4008801b003a05ac05988c90f721ba40e385270342047406e8fb2803b052c0ea92cf035a16e4008804f0832006c9718033003e03dc078825104e605b4105801d00b2147407180bd02a255dc97b403383aa4b3c0d685b9134a063400e80cd111614ba00ec1ff003a00cc0d8403f90d200fa008c1c901f24b549658117010e1ba4008852708f205ca008c20d039203e496a81af25c646540278419003600c40ec81f904d647ec066826f04c2083c008934f03222474561811e83f300c400d804f00be082c43781f8841f06bc018801b009e03340088191044243dc000420d83924b5407c92cb075205ca105c4cd016a014a104d1ad2686038a103c0e7042d07ae877807d21e506060f5818083ff081c0ff80a500fa3cea103cf3d224a07dc8964035806a4a7c06941ff9e7e01a48934181803600c40fe40178302059c00b41fd802207f4893912d026e448a0fec1fd224a06e489041fd81b201f488f41eb8036580a00ec01d03d63d4c03e8f6083d70294034914e806716fc2e580ba803f00cc062841301e203e40b6801f0036065c1fa41298036580c019801f0b6a07f4094812f03d600c400892c100b507f601985b5009e07f40f5d30303d507f604380af006209c4027801b2c0607e6008805a83e3017c0d141eba68a17fa0afc15f010205920f4c0ad0102061c08241e5896a074e2dc841b0bb2140429340118022074a0f0c01106b1077600885d283af004477941ad802252ea002c1ad000901ee008807a83ab004485d4125802204920cdc0110335066600881988397004415041bf8faa00120d7c1af000906ce00882c6821b) (q (ReplayFast.packedGroup 6 0x58c0078033000206c42e1870d0bc2017c0aa81ad016a4b3c2aa8773001a063400c8131134a46b4005814f03c22f8c8a8400f80be0582000c02d009e00a4086804d016e07840b180150362005c000801f001e02d400880210036069401b807502ca411c89b908921660c8409f81db0421005e014810d005a17d425d804f009a02dc0f085b10362071c2978579045a010400b81a5001202d2016c04f0052043402680b703c2058c00a85b10bfe232401781c70a5e1ee4062802d001206c401880b5034a00dc01e8109048d00be02780b7004e003c0014029806200e4014804f0a1216c40268015016e00bc07c85f50076071c2978579045a0104021802d028200fa021d12b2262163482e4041838252f201fc10110421e1401f81f7225240d48e98fea807f3d0477691d31da900ee02780b7001e00fa014c029007300e40468031007500fe000805a8077013402785f5002a064425481d2807300c4046802f809a013c2d885ff03ca00ba016c02d019900de0bb81a51ea100ce02f869d039206a2017c02703fd00060c18000805b0624000402784e20002011c133000100861348000803f05fc000401d81160002007c00f0b72189c055400f832e003a00bc01f2289004e13680008023097c000400f8002017c09994950296049a006c1c703420632004c0430001001e057800080070004045816c80030724003800d037e002409c805f009e006c0018011003a0fc4009800f1dd2105c00b8021010243e40008169160100060048007003606fc1f8804f0a8e017c000837b04662e1c0428b8e8043005c0068007009e00240df805f0272004c0078ee9082e006c00e83f10022366c6ca8d89020a365c57f869d02ee0b64000821f0366433200bc01b0022004c001804f0012151c02f8bdb1ebe3502009c011000e003400d801d001206fc001804f0272017c010801300de1f1c5ed8d4101520e9a009c05f0012003409c8007037e006c001801d00420044027960f002e293c4e88a5114a61c1c34e8012802f017c004800d0272001c0df801b000600740108011009e046c0288b95171e2e4402380168043020c04081871719003e004800d000e006c0df801d07e2000c02781391fbe02040c39081001e08746cb869d004207447f4401d8096003200bc05f0d3a2f6c009d5030c06211c424885110ca18ec8468177023d00460a1800c801f02040364003800e00340df80ac8003002409c91fb04de09ac1308285000201140118002801b013c0064003800e0c7c7e9800302a63f0a006c007063e0024013815d00aa0724006801b001e0074010806901ca00b493583f12056113c017910d002e442c0088497037a01e410a875505561e143eb86b7028e12cc009843b220900be0048027001a01cc00d8055001e007401692c707e2580c935802100d200bc2de851700ee00cc01b803b007205bc97b809d1f3a069c08e4033804e003400380090036003c00e802d24d600bc28b8021093201541f8844f00d240ac072815d063e01e494c875520aa1f5c237843d220900be0108499000e0024034902b01ca01540ae831f221606f401980112532085482a82b903ae42fa008d2c72c0600840348073001200dc01d803902de4bdc0178f9d034e0042019c02109320394034815d000e541c8778257057e04ac839402d804203940f6800700e605740879029083202e49a18491220644040ee81bd2a0e43b412b82bf0256026a00ec027001a006c0e4815d2b2e139c00e803300ae00b2019c4e7089e00e4050402d9f3603ec7ce401d801201540f78cb10155003e0048175004d00360e48009004e01540068517001e330c9a1802d096200cc79680931e5e006c1f8844f24521fec3b581750012001c00d805507e2113c00e808904ae096c75e8f050ba23c72019c00d0292002401381790066001a016d2d1001100360048027005a00fc79a8175001250bc0038f2d0942006c0e4805502ba0c7c77581bd0a76053411087870f12080c3fb800d263a578c2568f2f021e080421d400d800e072479495070496096c11186b71e3a0084259800d1e5d00fe00381c9004e00240bc8261066e077498e402d808209ac02081c90012009c02a815d1e6a3cdc00d82651e3a014c775803f0092035c058802c80a705d40044041800e0024013815d063e01041378f051e6e096c00081f5057a08fc3d891b502ea014a02bc47d08fe02aa029c007063e3bac19b9227058a055c77c4041800e0024013815d063e010479b90d5223a41ec0bc818520663fa41c9878d24120ce4061404180360024013800700823cd41398f1d049605d401fc1c90012009c02a815d1dd60124029841920de04d411480d50d1a00fa029c0071e5606f403284a5063e043c79684e7076614ec227814d0f0e1e243fb890f08763af4ae98f2e809306f403282b3094a001c18f926b07e23cb429d814d0f12243c0f98ebd08f608f2022c007025e17ec09083368083009c0c58008807f001c09781cb021500ce1309506804f006c013402980be0b0a013c00700be009c05e80c701dd001e004800702ea4b8c0034011846a0462003c01b00be013c00380290392004408f8221033e492c1bb8379010201ac47b80908023014c00381c90052013c023805f0066025c01980090a8e170c00881df02ee475c2a08081103e312444b8fc68023) (ReplayFast.packedGroup 3 0x213c40b904f001201c2008c1c90012003400581cd001e01c400581cd003600240db80330e0e02043019503074e211c03e8192801f00240da400d809e0034000800f02c20024003801b039200ac01a81cd17362e7c2b680d91ed9003e0d18161000e00d4008801d0062429c010907f03ea004c86c82af004e3cfc02781c900460a0445e87a324ba489412080332266073c0ff8277044609ec863400d9dca037a005c0ad0003001c01880010bc2002c004815525c64b3c007801d009e011c2f08155083200340c885c10442465c894807d0485002e02780010362058c386800f0066002c02a801f038e059c3b9400b809e))) (q (ReplayFast.packedGroup 2 0x6c00483f10106437c7a49085228256ac3aa925d23e6432452b84ad096e000a002c01f0016005400d800d0032001c004808106f615b41d38005032a066200fc0010016002403d400b8016006c008800d023602640d54019801a03f424540158022003400a801b0355005e1bb800c802b000405680812a06) (q (ReplayFast.packedGroup 1 0xc0e4801b155e00040028003002207240068603002e02b408a8112800b000c0e4800e800700440108013004e072400e862f002a00cc00580050002) (ReplayFast.packedGroup 0 0xbe013c012800303920034000837706f603f403f4001801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37139 : (runProg 6 (evenMask 217) (s37139,get4 s37139 0) p37139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h80 h84 h93 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,Z7163,(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R Z4801 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,Z5438,Z1768,Z1768⟩,⟨Z2507,Z5840,Z2507,Z2507⟩⟩,⟨⟨(R Z166 u20 20),Z3862,Z7539,(R Z166 u20 20)⟩,⟨Z1076,(R Z4888 u127 127),Z1076,Z1076⟩,⟨Z1968,(R Z5534 u93 93),Z1968,Z1968⟩,⟨(R (R u117 Z2769 117) u125 125),Z6502,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4285,(R Z7745 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5263,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),(R Z5619 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z6775,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z585 80),Z4542,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1557,(R Z5361 u100 100),Z1557,Z1557⟩,⟨(R (R Z2290 u100 100) u107 107),Z5714,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3418,Z6900,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3725,Z7241,(R u65 Z23 65)⟩,⟨Z895,(R Z4823 u93 93),Z895,Z895⟩,⟨Z1822,(R Z5463 u127 127),Z1822,Z1822⟩,⟨(R (R Z2585 u54 54) u58 58),Z5986,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z269 u14 14),(R Z3939 u107 107),(R Z7594 u28 28),(R Z269 u14 14)⟩,⟨(R Z1123 u94 94),Z5202,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5556 u93 93) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2833,Z6618,Z2833,Z2833⟩⟩,⟨⟨Z464,Z4350,Z7771,Z464⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨Z2175,Z5644,Z2175,Z2175⟩,⟨(R u116 Z3105 116),Z6831,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4631,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1606,Z5380,Z1606,Z1606⟩,⟨(R Z2344 u125 125),(R Z5751 u127 127),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3449,(R Z6996 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,Z7271,(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R Z4846 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1900 117),Z5491,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2642 116),Z6074,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4031,(R Z7647 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5225 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2036,(R Z5575 u93 93),Z2036,Z2036⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6724,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z499,(R Z4399 u93 93),Z7814,Z499⟩,⟨Z1393,(R Z5326 u127 127),Z1393,Z1393⟩,⟨Z2210,(R Z5665 u100 100),Z2210,Z2210⟩,⟨Z3321,Z6853,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4702,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1695 65),Z5398,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2404,Z5777,Z2404,Z2404⟩,⟨Z3546,Z7061,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3825,(R Z7491 u28 28),Z88⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4867 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5516 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6358,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4231,Z7713,(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),Z5244,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2071,(R Z5596 u100 100),Z2071,Z2071⟩,⟨(R u121 Z2951 121),Z6745,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z550,(R Z4474 u100 100),Z550,Z550⟩,⟨(R u84 Z1437 84),(R Z5343 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2255,(R Z5687 u100 100),Z2255,Z2255⟩,⟨Z3372,Z6878,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z4784,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1737,(R Z5421 u93 93),Z1737,Z1737⟩,⟨Z2454,(R (R Z5801 u107 107) u127 127),Z2454,Z2454⟩,⟨Z3639,(R Z7130 u28 28),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R Z7205 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4808,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,(R Z5443 u100 100),Z1787,Z1787⟩,⟨(R u121 Z2541 121),Z5850,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z189 u100 100),Z3868,Z7548,(R Z189 u100 100)⟩,⟨(R u30 Z1081 30),Z4895,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1973,(R Z5539 u93 93),Z1973,Z1973⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6530,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4295,(R Z7750 u28 28),(R u65 Z415 65)⟩,⟨(R Z1282 u93 93),Z5271,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2136,Z5625,Z2136,Z2136⟩,⟨(R u57 Z3030 57),Z6799,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 Z589 80),Z4570,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1566,Z5365,Z1566,Z1566⟩,⟨(R Z2294 u100 100),(R Z5719 u107 107),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3425,Z6950,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R Z7249 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R Z4829 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1829,Z5470,Z1829,Z1829⟩,⟨(R u116 Z2599 116),Z6002,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z289,Z3986,Z7605,Z289⟩,⟨(R Z1128 u94 94),(R Z5207 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2010 71),(R Z5560 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2850,Z6658,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4374 u93 93) u100 100),Z7779,(R u78 Z478 78)⟩,⟨Z1373,(R Z5312 u127 127),Z1373,Z1373⟩,⟨Z2185,(R Z5652 u127 127),Z2185,Z2185⟩,⟨(R Z3120 u128 128),(R Z6839 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4655,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u80 Z1638 80),(R Z5384 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 Z2377 126),(R Z5756 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3495,Z7012,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,Z7283,(R u1 Z44 1)⟩,⟨(R u84 Z945 84),Z4851,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u117 Z1911 117),Z5496,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 Z2649 116),Z6126,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4048 u127 127),Z7663,(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5229 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,(R (R Z5580 u93 93) u127 127),Z2047,Z2047⟩,⟨Z2914,Z6728,Z2914,Z2914⟩⟩,⟨⟨Z515,(R Z4415 u93 93),Z7823,Z515⟩,⟨Z1424,(R Z5330 u93 93),Z1424,Z1424⟩,⟨Z2243,(R (R Z5671 u100 100) u127 127),Z2243,Z2243⟩,⟨Z3328,Z6859,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z742 71),Z4768,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5405,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2411,(R Z5782 u127 127),Z2411,Z2411⟩,⟨Z3570,Z7091,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,Z7505,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4871 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1953,(R (R Z5521 u93 93) u100 100),Z1953,Z1953⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6382,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4259 u93 93),Z7724,(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),(R Z5248 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2078 u100 100),Z5601,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2956 121),Z6753,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4486 u100 100),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1443,Z5347,Z1443,Z1443⟩,⟨Z2259,(R Z5693 u100 100),Z2259,Z2259⟩,⟨Z3378,Z6887,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z4788,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1755,(R Z5425 u93 93),Z1755,Z1755⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5808 u107 107),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3645,(R Z7136 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R Z7217 u28 28),(R u1 Z15 1)⟩,⟨Z873,(R (R Z4814 u93 93) u100 100),Z873,Z873⟩,⟨Z1803,(R Z5447 u100 100),Z1803,Z1803⟩,⟨(R u121 Z2548 121),(R Z5856 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R Z7578 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1090 30),(R Z5194 u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1977,(R Z5544 u93 93),Z1977,Z1977⟩,⟨(R u126 Z2812 126),(R Z6550 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4307,(R Z7755 u28 28),(R u65 Z427 65)⟩,⟨Z1317,(R Z5278 u107 107),Z1317,Z1317⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5631 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6810,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R Z4594 u107 107),Z599,Z599⟩,⟨Z1584,Z5370,Z1584,Z1584⟩,⟨(R (R Z2316 u46 46) u61 61),Z5732,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3434,(R Z6972 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R Z7254 u28 28),(R u65 Z32 65)⟩,⟨Z907,Z4836,Z907,Z907⟩,⟨(R Z1839 u52 52),(R Z5478 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2625,Z6018,Z2625,Z2625⟩⟩,⟨⟨Z296,Z3998,Z7613,Z296⟩,⟨(R u7 Z1137 7),Z5212,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R (R Z5565 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2855 117),Z6713,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4383 u93 93),Z7791,(R u78 Z483 78)⟩,⟨Z1381,Z5316,Z1381,Z1381⟩,⟨Z2191,(R Z5656 u100 100),Z2191,Z2191⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6843 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4670 u127 127),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1659,(R (R Z5389 u107 107) u127 127),Z1659,Z1659⟩,⟨(R u126 Z2386 126),Z5761,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,Z7019,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R Z7322 u28 28),(R u65 Z65 65)⟩,⟨Z969,Z4856,Z969,Z969⟩,⟨Z1925,(R Z5508 u127 127),Z1925,Z1925⟩,⟨Z2656,Z6150,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z4194,(R Z7693 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R Z5234 u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,(R Z5587 u100 100),Z2052,Z2052⟩,⟨(R Z2928 u128 128),Z6737,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z522,(R Z4434 u107 107),Z7831,Z522⟩,⟨(R u84 Z1428 84),(R Z5334 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2247,(R (R Z5677 u100 100) u107 107),Z2247,Z2247⟩,⟨Z3339,Z6865,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z749 71),Z4773,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1715,Z5410,Z1715,Z1715⟩,⟨Z2426,(R Z5790 u107 107),Z2426,Z2426⟩,⟨Z3591,Z7102,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R Z7523 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4876,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1957,(R (R Z5525 u93 93) u100 100),Z1957,Z1957⟩,⟨(R u117 Z2749 117),Z6406,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4267 u100 100),(R Z7736 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1223,(R Z5252 u100 100),Z1223,Z1223⟩,⟨(R Z2082 u100 100),(R Z5608 u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2963 121),Z6757,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4495 u100 100),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5352 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2264,(R Z5700 u100 100),Z2264,Z2264⟩,⟨Z3385,(R Z6891 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z809 80),Z4792,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1759 u100 100),(R (R Z5430 u93 93) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2485,Z5817,Z2485,Z2485⟩,⟨Z3656,Z7145,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,Z7223,(R u65 Z19 65)⟩,⟨(R Z888 u20 20),(R Z4818 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5453 u100 100) u127 127),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2570,Z5958,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3895,(R Z7590 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,Z5198,Z1112,Z1112⟩,⟨(R u7 Z1987 7),(R (R Z5550 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2818 126),Z6586,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,(R Z4322 u100 100),(R Z7763 u28 28),Z440⟩,⟨(R Z1337 u94 94),Z5285,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2164,(R Z5637 u127 127),Z2164,Z2164⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6821,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z625,(R Z4610 u107 107),Z625,Z625⟩,⟨(R (R Z1602 u93 93) u127 127),Z5375,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2321 u61 61),Z5741,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,Z6985,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,Z7262,(R u1 Z36 1)⟩,⟨Z917,(R (R Z4840 u100 100) u107 107),Z917,Z917⟩,⟨Z1893,Z5483,Z1893,Z1893⟩,⟨Z2633,Z6050,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z315 7),(R Z4014 u107 107),Z7624,(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5221 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z5570 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,Z6719,Z2878,Z2878⟩⟩,⟨⟨Z490,(R Z4392 u93 93),Z7800,Z490⟩,⟨Z1389,Z5321,Z1389,Z1389⟩,⟨Z2202,(R Z5661 u100 100),Z2202,Z2202⟩,⟨(R (R Z3234 u61 61) u64 64),Z6848,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4686,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),Z5394,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5772,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3519,Z7044,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R Z7357 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),Z4862,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5512 u93 93) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z2693 116),Z6206,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4200 u93 93),Z7701,(R u71 Z333 71)⟩,⟨Z1197,(R Z5238 u107 107),Z1197,Z1197⟩,⟨Z2058,(R Z5591 u100 100),Z2058,Z2058⟩,⟨(R u57 Z2946 57),Z6741,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z544 u107 107),Z4462,Z7843,(R Z544 u107 107)⟩,⟨Z1433,(R (R Z5339 u93 93) u127 127),Z1433,Z1433⟩,⟨Z2251,(R Z5681 u100 100),Z2251,Z2251⟩,⟨Z3353,Z6870,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4779,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1729,(R Z5417 u127 127),Z1729,Z1729⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5796 u107 107),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3632,Z7123,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,(R Z7528 u28 28),(R Z162 u20 20)⟩,⟨(R Z1049 u53 53),Z4883,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1962,(R (R Z5530 u93 93) u100 100),Z1962,Z1962⟩,⟨(R u117 Z2758 117),Z6430,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4278 u107 107),(R Z7741 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1239 57),Z5258,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z5615,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6769 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z581,(R Z4518 u107 107),Z581,Z581⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5356 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2281,(R (R Z5707 u100 100) u127 127),Z2281,Z2281⟩,⟨Z3412,Z6895,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z823 1),Z4797,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R Z5434 u107 107),Z1763,Z1763⟩,⟨(R u80 Z2493 80),(R Z5827 u127 127),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3665,Z7153,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,Z7164,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4804 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z5440,Z1771,Z1771⟩,⟨(R u57 Z2509 57),Z5841,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u84 Z179 84),Z3863,Z7541,(R u84 Z179 84)⟩,⟨Z1077,Z4889,Z1077,Z1077⟩,⟨Z1969,(R Z5535 u93 93),Z1969,Z1969⟩,⟨(R (R u117 Z2770 117) u125 125),Z6506,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4287,(R Z7747 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5265,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),(R Z5622 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z6794,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z586,(R Z4554 u107 107),Z586,Z586⟩,⟨Z1559,(R (R Z5362 u100 100) u127 127),Z1559,Z1559⟩,⟨(R Z2291 u107 107),Z5715,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3420,Z6910,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3729,Z7243,(R u65 Z25 65)⟩,⟨Z899,(R Z4824 u93 93),Z899,Z899⟩,⟨Z1823,(R Z5464 u107 107),Z1823,Z1823⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5990 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3947,(R Z7596 u28 28),Z270⟩,⟨(R Z1124 u94 94),Z5203,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5557 u93 93) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2834,Z6634,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z472 78),Z4351,Z7772,(R u78 Z472 78)⟩,⟨(R Z1363 u28 28),Z5304,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2177,(R Z5646 u127 127),Z2177,Z2177⟩,⟨(R u116 Z3106 116),Z6832,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z4648 u127 127),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u30 Z1608 30),(R Z5381 u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2345 u125 125),(R Z5753 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3488,(R Z6997 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,Z7272,(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R Z4847 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1903 117),Z5492,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2645 116),Z6082,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4038,(R Z7648 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R Z5226 u93 93) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R (R Z5576 u93 93) u127 127),Z2041,Z2041⟩,⟨(R u116 Z2905 116),Z6725,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z500,(R Z4403 u93 93),Z7818,Z500⟩,⟨Z1421,(R Z5327 u93 93),Z1421,Z1421⟩,⟨Z2212,(R Z5667 u100 100),Z2212,Z2212⟩,⟨Z3323,Z6856,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4703,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1698 65),Z5400,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2407,(R Z5778 u127 127),Z2407,Z2407⟩,⟨Z3547,(R Z7085 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,Z7494,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4868 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5518 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6362 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4235,Z7714,(R u7 Z340 7)⟩,⟨(R Z1207 u20 20),Z5245,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2072,(R (R Z5597 u100 100) u127 127),Z2072,Z2072⟩,⟨(R u121 Z2952 121),Z6747,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z555,(R Z4475 u100 100),Z555,Z555⟩,⟨(R u84 Z1438 84),Z5344,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2256,(R Z5690 u100 100),Z2256,Z2256⟩,⟨Z3373,Z6880,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z4785 u93 93),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1743,(R (R Z5422 u93 93) u107 107),Z1743,Z1743⟩,⟨Z2459,(R Z5804 u107 107),Z2459,Z2459⟩,⟨Z3641,(R Z7132 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,Z7208,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4810,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5444 u100 100),Z1788,Z1788⟩,⟨(R u121 Z2542 121),(R Z5851 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z194,Z3875,Z7557,Z194⟩,⟨Z1082,Z4896,Z1082,Z1082⟩,⟨Z1974,(R Z5540 u93 93),Z1974,Z1974⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6538 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4303,(R Z7751 u28 28),(R u65 Z421 65)⟩,⟨Z1288,Z5272,Z1288,Z1288⟩,⟨Z2145,Z5626,Z2145,Z2145⟩,⟨(R u57 Z3031 57),Z6801,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 Z590 80),Z4571,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1568,Z5366,Z1568,Z1568⟩,⟨Z2295,(R Z5722 u107 107),Z2295,Z2295⟩,⟨Z3427,Z6955,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R Z7250 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),Z4831,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,Z5471,Z1831,Z1831⟩,⟨(R u116 Z2602 116),Z6006,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u78 Z290 78),Z3988,Z7607,(R u78 Z290 78)⟩,⟨Z1129,(R Z5208 u93 93),Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z5561 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2851 u53 53),Z6674,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4375 u93 93) u100 100),Z7783,(R u78 Z479 78)⟩,⟨Z1375,(R Z5313 u93 93),Z1375,Z1375⟩,⟨Z2186,(R Z5653 u100 100),Z2186,Z2186⟩,⟨(R u126 Z3204 126),(R Z6840 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4662,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u80 Z1640 80),(R Z5385 u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2380 126),(R Z5758 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,Z7016,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,Z7284,(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z4852,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1914 117),(R Z5498 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2651,(R Z6130 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z326 71),Z4189,(R Z7689 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5230 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,(R Z5584 u93 93),Z2048,Z2048⟩,⟨(R u116 Z2916 116),Z6731,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z517,(R Z4416 u93 93),Z7824,Z517⟩,⟨(R u84 Z1425 84),(R (R Z5331 u93 93) u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2244,(R (R Z5672 u100 100) u107 107),Z2244,Z2244⟩,⟨Z3333,Z6860,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),Z4769,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5406,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2413,Z5786,Z2413,Z2413⟩,⟨Z3572,(R Z7097 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R Z7512 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4873 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1954,(R (R Z5522 u93 93) u100 100),Z1954,Z1954⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6386,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4260 u93 93),Z7729,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1219 84),(R (R Z5249 u100 100) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2079 u100 100),Z5602,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2957 121),(R Z6754 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4490 u100 100),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u30 Z1450 30),Z5349,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2260,(R Z5695 u100 100),Z2260,Z2260⟩,⟨Z3380,Z6888,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z802 80),Z4789,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1756,(R Z5426 u93 93),Z1756,Z1756⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5810 u107 107) u127 127),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3647,Z7138,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,Z7219,(R u1 Z16 1)⟩,⟨Z882,(R Z4815 u93 93),Z882,Z882⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5448 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5861 u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,Z7581,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5195,Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R Z5546 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2813 126),(R Z6554 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4308,(R Z7759 u28 28),(R u65 Z428 65)⟩,⟨Z1322,(R Z5279 u107 107),Z1322,Z1322⟩,⟨(R Z2160 u58 58),Z5632,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3048 121),Z6811,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z615,(R Z4598 u107 107),Z615,Z615⟩,⟨Z1585,Z5371,Z1585,Z1585⟩,⟨(R (R Z2318 u46 46) u61 61),Z5736,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3437,Z6973,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R Z7256 u28 28),(R u65 Z33 65)⟩,⟨Z908,(R Z4837 u127 127),Z908,Z908⟩,⟨(R Z1843 u52 52),(R Z5479 u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2629,Z6026,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z304 7),(R Z4002 u100 100),Z7614,(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5213 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z5566 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2863 117),Z6714,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4387 u93 93) u107 107),Z7793,(R u78 Z484 78)⟩,⟨Z1384,Z5317,Z1384,Z1384⟩,⟨Z2194,(R Z5657 u100 100),Z2194,Z2194⟩,⟨Z3231,(R Z6844 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z705,(R Z4672 u127 127),Z705,Z705⟩,⟨(R u1 Z1663 1),Z5390,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),Z5765,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,Z7027,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R Z7333 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),(R Z4858 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,(R (R Z5509 u93 93) u100 100),Z1928,Z1928⟩,⟨Z2657,Z6178,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z330 71),Z4196,(R Z7694 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5235 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2053,(R Z5588 u100 100),Z2053,Z2053⟩,⟨(R u57 Z2939 57),(R Z6738 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z540,Z4451,Z7834,Z540⟩,⟨(R u84 Z1429 84),(R Z5335 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2248,(R (R Z5678 u100 100) u107 107),Z2248,Z2248⟩,⟨Z3341,Z6866,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),Z4774,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R Z5411 u127 127),Z1723,Z1723⟩,⟨Z2429,(R Z5791 u107 107),Z2429,Z2429⟩,⟨Z3613,(R Z7118 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3837,(R Z7524 u28 28),Z141⟩,⟨(R u84 Z1017 84),Z4877,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1959,(R (R Z5526 u93 93) u100 100),Z1959,Z1959⟩,⟨(R u117 Z2751 117),(R Z6410 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4271,(R Z7737 u28 28),(R u71 Z366 71)⟩,⟨(R u84 Z1226 84),(R Z5255 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2083,Z5610,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),Z6759,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4502 u100 100),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5353 u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2265,(R (R Z5701 u100 100) u127 127),Z2265,Z2265⟩,⟨Z3386,Z6892,Z3386,Z3386⟩⟩,⟨⟨Z811,Z4793,Z811,Z811⟩,⟨(R Z1760 u100 100),(R Z5431 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u80 Z2487 80),Z5818,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3658,Z7147,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7231,(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R Z4819 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1817 u107 107),Z5454,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5962,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3915,(R Z7591 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5199 u107 107),Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R (R Z5552 u93 93) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z6602,Z2825,Z2825⟩⟩,⟨⟨Z456,(R Z4324 u100 100),(R Z7765 u28 28),Z456⟩,⟨(R Z1339 u94 94),Z5286,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2166,Z5638,Z2166,Z2166⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6822,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4614 u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5376,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2323,(R Z5742 u127 127),Z2323,Z2323⟩,⟨Z3445,(R Z6993 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,Z7265,(R u1 Z37 1)⟩,⟨Z932,(R Z4842 u100 100),Z932,Z932⟩,⟨(R Z1894 u53 53),Z5485,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2634 u52 52),Z6058,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4015 u107 107),(R Z7633 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5222 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R (R Z5571 u93 93) u127 127),Z2030,Z2030⟩,⟨Z2888,Z6720,Z2888,Z2888⟩⟩,⟨⟨Z493,(R Z4393 u93 93),Z7808,Z493⟩,⟨Z1390,Z5322,Z1390,Z1390⟩,⟨Z2207,(R (R Z5662 u100 100) u127 127),Z2207,Z2207⟩,⟨Z3317,Z6849,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),(R Z4691 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5395,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5773 u127 127),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3521,Z7045,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3822,(R Z7359 u28 28),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4863,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1946 u46 46),(R Z5513 u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u116 Z2694 116),Z6214,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z334,(R Z4206 u100 100),Z7705,Z334⟩,⟨Z1198,Z5240,Z1198,Z1198⟩,⟨Z2059,(R Z5592 u100 100),Z2059,Z2059⟩,⟨(R u57 Z2947 57),Z6742,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4470 u100 100),Z7845,(R Z545 u107 107)⟩,⟨(R u84 Z1434 84),(R Z5340 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2252,(R Z5684 u100 100),Z2252,Z2252⟩,⟨Z3355,Z6874,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z791 80),Z4781,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1732,(R Z5418 u93 93),Z1732,Z1732⟩,⟨(R Z2451 u127 127),(R Z5797 u107 107),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3633,Z7124,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z163,Z3859,(R Z7530 u28 28),Z163⟩,⟨(R u117 Z1053 117),Z4884,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1963,Z1963⟩,⟨(R u117 Z2761 117),Z6434,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4279 u107 107),(R Z7742 u28 28),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),(R Z5259 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2097 57),(R Z5616 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6771,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z582,Z4526,Z582,Z582⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5357 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2284,(R Z5708 u107 107),Z2284,Z2284⟩,⟨Z3413,Z6896,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z825 1),(R Z4798 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1764 u100 100),Z5435,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u80 Z2495 80),(R Z5831 u127 127),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3670,Z7154,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,Z7167,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4806,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z5441,Z1773,Z1773⟩,⟨(R u57 Z2521 57),(R Z5842 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u84 Z181 84),Z3864,Z7542,(R u84 Z181 84)⟩,⟨(R u30 Z1078 30),Z4891,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1971,(R Z5536 u93 93),Z1971,Z1971⟩,⟨(R (R u117 Z2771 117) u125 125),Z6514,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),Z4288,(R Z7748 u28 28),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R Z5268 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R Z5623 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),(R Z6796 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z587,(R Z4555 u107 107),Z587,Z587⟩,⟨Z1560,Z5363,Z1560,Z1560⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5716 u127 127),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3422,Z6912,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,Z7244,(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R (R Z4825 u93 93) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,Z5466,Z1825,Z1825⟩,⟨(R u116 Z2589 116),Z5994,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u78 Z287 78),Z3951,Z7598,(R u78 Z287 78)⟩,⟨(R Z1126 u94 94),Z5205,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2848 u53 53),Z6638,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u78 Z473 78),Z4358,Z7777,(R u78 Z473 78)⟩,⟨(R Z1364 u28 28),(R Z5306 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,Z5650,Z2180,Z2180⟩,⟨Z3107,Z6834,Z3107,Z3107⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4650,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5382 u107 107),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2346 u125 125),(R Z5754 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3489,Z7009,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7273,(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R (R Z4848 u100 100) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1905 117),(R Z5493 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2646 116),Z6086,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4042,(R Z7649 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5227 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,(R Z5578 u93 93),Z2042,Z2042⟩,⟨Z2908,Z6726,Z2908,Z2908⟩⟩,⟨⟨Z503,(R Z4411 u93 93),Z7819,Z503⟩,⟨(R u84 Z1422 84),(R (R Z5328 u93 93) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2215,(R Z5669 u100 100),Z2215,Z2215⟩,⟨Z3325,Z6857,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4707 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1700 65),Z5401,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2408,Z5780,Z2408,Z2408⟩,⟨Z3550,Z7088,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R Z7502 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4869 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1951,(R Z5519 u93 93),Z1951,Z1951⟩,⟨(R u116 Z2703 116),Z6370,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4246,Z7715,(R u7 Z341 7)⟩,⟨(R Z1208 u20 20),(R Z5246 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2076,Z5598,Z2076,Z2076⟩,⟨(R u121 Z2953 121),Z6750,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z561,(R Z4476 u100 100),Z561,Z561⟩,⟨Z1439,Z5345,Z1439,Z1439⟩,⟨Z2257,(R Z5691 u100 100),Z2257,Z2257⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4786,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1744,(R Z5423 u93 93),Z1744,Z1744⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5805 u107 107),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3642,(R Z7133 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7210,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4812 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,(R (R Z5445 u100 100) u107 107),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5852 u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,Z7558,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1087 30),(R Z4897 u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1975,(R (R Z5541 u93 93) u127 127),Z1975,Z1975⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6542 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4304,(R Z7753 u28 28),(R u65 Z422 65)⟩,⟨(R u30 Z1305 30),Z5275,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2151,Z5627,Z2151,Z2151⟩,⟨(R u57 Z3032 57),Z6802,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 Z591 80),Z4582,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1569,Z5367,Z1569,Z1569⟩,⟨Z2310,(R (R Z5724 u107 107) u127 127),Z2310,Z2310⟩,⟨Z3428,(R Z6961 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R Z7252 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),Z4833,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,(R Z5472 u127 127),Z1833,Z1833⟩,⟨Z2611,Z6010,Z2611,Z2611⟩⟩,⟨⟨(R u78 Z291 78),Z3990,Z7608,(R u78 Z291 78)⟩,⟨(R u7 Z1132 7),Z5209,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5563 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2852 117),Z6690,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z480,(R (R Z4376 u93 93) u100 100),Z7787,Z480⟩,⟨Z1378,Z5314,Z1378,Z1378⟩,⟨Z2187,(R (R Z5654 u100 100) u107 107),Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z6841 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4666,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u80 Z1649 80),(R Z5387 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2382 126),(R Z5759 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,Z7017,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,Z7289,(R u65 Z63 65)⟩,⟨(R u84 Z950 84),Z4853,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1919,Z5500,Z1919,Z1919⟩,⟨Z2652,Z6138,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),Z4191,(R Z7690 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5232 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2049,(R (R Z5585 u93 93) u127 127),Z2049,Z2049⟩,⟨Z2920,Z6734,Z2920,Z2920⟩⟩,⟨⟨Z518,(R (R Z4419 u93 93) u127 127),Z7826,Z518⟩,⟨Z1426,(R Z5332 u93 93),Z1426,Z1426⟩,⟨Z2245,(R (R Z5673 u100 100) u107 107),Z2245,Z2245⟩,⟨Z3335,Z6863,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z746 71),(R Z4770 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R Z5407 u127 127),Z1706,Z1706⟩,⟨Z2422,(R Z5788 u127 127),Z2422,Z2422⟩,⟨Z3575,Z7099,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3831,Z7513,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4874 u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1955,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1955,Z1955⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6390,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4263,(R Z7733 u28 28),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R Z5250 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2080,Z5605,Z2080,Z2080⟩,⟨(R u121 Z2961 121),Z6755,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4492 u100 100),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1461,Z5350,Z1461,Z1461⟩,⟨Z2261,(R Z5696 u100 100),Z2261,Z2261⟩,⟨Z3382,Z6889,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z803 80),(R Z4790 u107 107),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1757,(R Z5428 u93 93),Z1757,Z1757⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5815 u107 107) u127 127),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3649,Z7140,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,Z7220,(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R Z4816 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1814 u100 100),(R Z5449 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5867 u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,(R Z7588 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5196 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5548 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),(R Z6558 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4311 u127 127),(R Z7760 u28 28),(R u65 Z430 65)⟩,⟨Z1328,(R Z5282 u107 107),Z1328,Z1328⟩,⟨(R (R Z2161 u46 46) u58 58),Z5633,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z6813,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4602 u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1600 u93 93),(R Z5372 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5738,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3439,(R Z6982 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,Z7258,(R u65 Z34 65)⟩,⟨Z910,(R Z4838 u100 100),Z910,Z910⟩,⟨(R Z1844 u52 52),(R (R Z5480 u107 107) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2630,Z6030,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z308 7),Z4006,Z7615,(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z5214,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R Z5567 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2864 117),Z6717,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4388 u93 93) u107 107),Z7798,(R u78 Z485 78)⟩,⟨Z1386,(R Z5318 u107 107),Z1386,Z1386⟩,⟨Z2196,(R Z5658 u100 100),Z2196,Z2196⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6845 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4674,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5391,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5767 u127 127),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3506,Z7031,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R Z7355 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R Z4859 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,(R Z5510 u93 93),Z1931,Z1931⟩,⟨Z2659,(R Z6194 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),(R Z4197 u93 93),(R Z7696 u28 28),(R u71 Z331 71)⟩,⟨Z1177,Z5236,Z1177,Z1177⟩,⟨Z2054,(R (R Z5589 u100 100) u107 107),Z2054,Z2054⟩,⟨(R u57 Z2940 57),Z6739,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4457,Z7836,(R Z541 u107 107)⟩,⟨Z1430,(R Z5337 u93 93),Z1430,Z1430⟩,⟨Z2249,(R (R (R Z5679 u100 100) u107 107) u127 127),Z2249,Z2249⟩,⟨Z3351,Z6868,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z4775 u107 107),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1724,Z5415,Z1724,Z1724⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5793 u107 107),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3619,Z7120,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z156,Z3840,(R Z7526 u28 28),Z156⟩,⟨Z1023,Z4878,Z1023,Z1023⟩,⟨Z1960,(R (R Z5527 u93 93) u100 100),Z1960,Z1960⟩,⟨(R u117 Z2755 117),Z6418,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z367 71),Z4275,(R Z7738 u28 28),(R u71 Z367 71)⟩,⟨Z1232,(R Z5256 u100 100),Z1232,Z1232⟩,⟨(R u57 Z2086 57),Z5612,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6760,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 Z579 80),(R Z4506 u100 100),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5354 u100 100) u107 107),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2267,(R Z5705 u100 100),Z2267,Z2267⟩,⟨Z3388,Z6893,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),Z4794,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),Z5432,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u80 Z2489 80),Z5820,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3661,Z7148,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z7235,(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z4820 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,Z5456,Z1819,Z1819⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5974,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z247,(R Z3927 u100 100),(R Z7592 u28 28),Z247⟩,⟨Z1118,Z5200,Z1118,Z1118⟩,⟨(R u7 Z1992 7),(R (R Z5553 u93 93) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,Z6610,Z2830,Z2830⟩⟩,⟨⟨(R Z461 u14 14),Z4342,(R Z7767 u28 28),(R Z461 u14 14)⟩,⟨(R Z1340 u94 94),Z5289,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2171,Z5640,Z2171,Z2171⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6829 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4619 u107 107) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1604 u127 127),Z5377,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2336,(R Z5746 u127 127),Z2336,Z2336⟩,⟨Z3446,(R Z6994 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,Z7267,(R u1 Z38 1)⟩,⟨Z935,(R Z4843 u100 100),Z935,Z935⟩,⟨(R Z1895 u53 53),Z5488,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2635 u52 52),(R Z6062 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4022,Z7634,(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z5223 u93 93) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2031,(R Z5572 u93 93),Z2031,Z2031⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6721 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z496,(R Z4395 u93 93),Z7809,Z496⟩,⟨Z1391,Z5324,Z1391,Z1391⟩,⟨Z2208,(R (R Z5663 u100 100) u107 107),Z2208,Z2208⟩,⟨Z3318,Z6851,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4698,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5396 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z5774,Z2401,Z2401⟩,⟨Z3524,Z7046,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7366,(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),Z4865,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1947 u54 54),(R Z5514 u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6218,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4218 u107 107),Z7707,(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z5241,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2064,(R Z5593 u100 100),Z2064,Z2064⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6743,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z546,(R Z4472 u100 100),Z7850,Z546⟩,⟨(R u84 Z1435 84),Z5341,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2253,(R Z5685 u100 100),Z2253,Z2253⟩,⟨Z3357,Z6875,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z794 80),Z4782,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1734,(R (R Z5419 u93 93) u100 100),Z1734,Z1734⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5799 u107 107),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3635,(R Z7128 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,Z7532,(R Z164 u20 20)⟩,⟨(R u117 Z1056 117),Z4886,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,(R Z5532 u93 93),Z1965,Z1965⟩,⟨(R (R u117 Z2766 117) u125 125),Z6446,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z387,Z4283,(R Z7743 u28 28),Z387⟩,⟨(R u57 Z1248 57),Z5260,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2099 57),(R Z5617 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,Z6772,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z583 80),Z4534,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1553,(R Z5358 u100 100),Z1553,Z1553⟩,⟨Z2287,Z5710,Z2287,Z2287⟩,⟨Z3415,Z6897,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z827 1),(R Z4799 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z5436,Z1765,Z1765⟩,⟨(R u80 Z2498 80),(R Z5836 u127 127),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3672,Z7155,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,Z7181,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4807,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R Z5442 u127 127),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5846 u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u84 Z184 84),Z3866,Z7547,(R u84 Z184 84)⟩,⟨Z1079,(R Z4893 u127 127),Z1079,Z1079⟩,⟨Z1972,(R Z5537 u93 93),Z1972,Z1972⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6518,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4291,(R Z7749 u28 28),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),Z5270,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R (R Z5624 u107 107) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z6798,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z588,Z4562,Z588,Z588⟩,⟨Z1564,(R Z5364 u107 107),Z1564,Z1564⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5717 u107 107),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3424,Z6913,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R Z7248 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),Z4828,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,Z5468,Z1827,Z1827⟩,⟨(R u116 Z2598 116),Z5998,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u78 Z288 78),Z3982,Z7601,(R u78 Z288 78)⟩,⟨(R Z1127 u94 94),Z5206,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5559 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2849 u53 53),Z6642,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z476,(R Z4371 u93 93),Z7778,Z476⟩,⟨Z1372,(R Z5311 u127 127),Z1372,Z1372⟩,⟨Z2183,(R Z5651 u127 127),Z2183,Z2183⟩,⟨(R u116 Z3117 116),Z6835,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z683 78),Z4654,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1637,(R Z5383 u107 107),Z1637,Z1637⟩,⟨(R Z2347 u125 125),(R Z5755 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3491,Z7011,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,Z7274,(R u1 Z43 1)⟩,⟨Z943,Z4849,Z943,Z943⟩,⟨(R u117 Z1909 117),Z5494,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2647 116),Z6114,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4046 u127 127),Z7656,(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5228 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,(R Z5579 u93 93),Z2044,Z2044⟩,⟨(R u116 Z2910 116),Z6727,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z514,(R Z4412 u93 93),Z7820,Z514⟩,⟨Z1423,(R Z5329 u93 93),Z1423,Z1423⟩,⟨Z2242,(R Z5670 u100 100),Z2242,Z2242⟩,⟨Z3326,Z6858,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4722,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1701 65),(R Z5402 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2409,Z5781,Z2409,Z2409⟩,⟨Z3564,Z7090,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,Z7503,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4870 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1952,(R (R Z5520 u93 93) u127 127),Z1952,Z1952⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6374,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4255,Z7723,(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),(R Z5247 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2077 u100 100),(R Z5599 u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2955 121),Z6751,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4478 u100 100) u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u84 Z1440 84),Z5346,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2258,(R (R Z5692 u100 100) u127 127),Z2258,Z2258⟩,⟨Z3376,Z6885,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4787 u100 100),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1746,(R Z5424 u93 93),Z1746,Z1746⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5806 u107 107) u127 127),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3644,(R Z7134 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,Z7211,(R u1 Z14 1)⟩,⟨Z864,(R Z4813 u93 93),Z864,Z864⟩,⟨Z1791,(R Z5446 u100 100),Z1791,Z1791⟩,⟨(R u121 Z2547 121),Z5854,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R Z7568 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5193,Z1088,Z1088⟩,⟨Z1976,(R (R Z5542 u93 93) u107 107),Z1976,Z1976⟩,⟨(R u126 Z2809 126),(R Z6546 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4306,(R Z7754 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5277 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5629,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R Z6808 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z596,(R Z4590 u107 107),Z596,Z596⟩,⟨Z1571,Z5368,Z1571,Z1571⟩,⟨Z2313,Z5725,Z2313,Z2313⟩,⟨Z3430,Z6964,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R Z7253 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),Z4835,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1836,(R Z5475 u107 107),Z1836,Z1836⟩,⟨Z2613,Z6014,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z293 78),(R Z3996 u93 93),Z7612,(R u78 Z293 78)⟩,⟨(R u7 Z1135 7),(R Z5210 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5564 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2854 117),Z6698,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z482,(R Z4379 u93 93),Z7790,Z482⟩,⟨Z1379,(R Z5315 u100 100),Z1379,Z1379⟩,⟨Z2188,(R Z5655 u100 100),Z2188,Z2188⟩,⟨(R u126 Z3207 126),(R Z6842 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u78 Z696 78),Z4667,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5388 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z5760 u107 107) u127 127),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3501,Z7018,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,Z7291,(R u65 Z64 65)⟩,⟨(R u84 Z952 84),Z4854,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,(R Z5502 u127 127),Z1924,Z1924⟩,⟨Z2655,Z6142,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z4192,(R Z7692 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5233 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2050,(R (R Z5586 u93 93) u127 127),Z2050,Z2050⟩,⟨(R u116 Z2923 116),Z6735,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z519,(R Z4422 u100 100),Z7827,Z519⟩,⟨Z1427,(R Z5333 u93 93),Z1427,Z1427⟩,⟨Z2246,(R (R Z5674 u100 100) u107 107),Z2246,Z2246⟩,⟨Z3337,Z6864,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z748 71),Z4771,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z5409,Z1712,Z1712⟩,⟨Z2423,(R Z5789 u107 107),Z2423,Z2423⟩,⟨Z3579,Z7100,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R Z7522 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z4875 u107 107) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1956,(R (R Z5524 u93 93) u100 100),Z1956,Z1956⟩,⟨(R u117 Z2748 117),Z6398,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4266 u100 100),(R Z7734 u28 28),(R u71 Z364 71)⟩,⟨(R u84 Z1221 84),(R Z5251 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2081 u100 100),(R Z5607 u127 127),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2962 121),Z6756,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z574,(R Z4494 u100 100),Z574,Z574⟩,⟨(R Z1473 u61 61),(R Z5351 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2262,(R (R Z5697 u100 100) u127 127),Z2262,Z2262⟩,⟨Z3384,Z6890,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z804 80),Z4791,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1758,(R Z5429 u93 93),Z1758,Z1758⟩,⟨Z2482,(R (R Z5816 u107 107) u127 127),Z2482,Z2482⟩,⟨Z3651,Z7141,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7222,(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R Z4817 u93 93) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5452 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2560,Z5954,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,(R Z7589 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5197,Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5549 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),(R Z6566 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4316 u93 93),(R Z7762 u28 28),(R u65 Z431 65)⟩,⟨(R Z1336 u94 94),(R (R Z5284 u107 107) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5636,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3071,Z6814,Z3071,Z3071⟩⟩,⟨⟨(R Z621 u14 14),(R Z4603 u107 107),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5373 u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5740,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,Z6983,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7261,Z35⟩,⟨Z915,(R Z4839 u100 100),Z915,Z915⟩,⟨Z1871,Z5481,Z1871,Z1871⟩,⟨Z2632,Z6046,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z4010,Z7623,(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5220,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z5569 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2876 u127 127),Z6718,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z486,(R Z4391 u93 93),Z7799,Z486⟩,⟨Z1388,Z5320,Z1388,Z1388⟩,⟨Z2198,(R Z5660 u100 100),Z2198,Z2198⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6847 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4675,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5392,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),Z5768,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,(R Z7043 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R Z7356 u28 28),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4861,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1937,(R Z5511 u93 93),Z1937,Z1937⟩,⟨Z2665,Z6202,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),(R Z4199 u93 93),Z7698,(R u71 Z332 71)⟩,⟨Z1182,Z5237,Z1182,Z1182⟩,⟨Z2055,(R Z5590 u100 100),Z2055,Z2055⟩,⟨(R u57 Z2945 57),Z6740,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z543 u107 107),Z4459,Z7837,(R Z543 u107 107)⟩,⟨(R u84 Z1431 84),(R Z5338 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2250,(R Z5680 u100 100),Z2250,Z2250⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4777,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1726,(R Z5416 u127 127),Z1726,Z1726⟩,⟨(R Z2449 u107 107),(R Z5794 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3620,Z7121,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z159,Z3854,(R Z7527 u28 28),Z159⟩,⟨(R Z1046 u53 53),(R Z4882 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1961,(R (R Z5529 u93 93) u100 100),Z1961,Z1961⟩,⟨(R u117 Z2757 117),Z6422,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4277 u107 107),(R Z7740 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1235,(R (R Z5257 u100 100) u127 127),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5614,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6761,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z580,(R (R Z4510 u100 100) u127 127),Z580,Z580⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5355 u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2280,(R (R Z5706 u100 100) u127 127),Z2280,Z2280⟩,⟨Z3390,Z6894,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z817 1),Z4796,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),Z5433,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2491,Z5821,Z2491,Z2491⟩,⟨Z3663,Z7152,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R Z7238 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z4821 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1820,Z5461,Z1820,Z1820⟩,⟨(R (R Z2584 u52 52) u58 58),Z5978,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R Z268 u14 14),Z3931,(R Z7593 u28 28),(R Z268 u14 14)⟩,⟨Z1121,Z5201,Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R (R Z5554 u93 93) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2832,Z6614,Z2832,Z2832⟩⟩,⟨⟨(R Z462 u14 14),Z4347,Z7769,(R Z462 u14 14)⟩,⟨Z1341,Z5295,Z1341,Z1341⟩,⟨Z2173,(R Z5642 u127 127),Z2173,Z2173⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6830,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),Z4624,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5379,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2342 u125 125),Z5750,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3447,(R Z6995 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,Z7268,(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z4844 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u53 53),Z5489,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2638 u52 52),Z6070,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4030,(R Z7645 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5224 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2035,(R Z5574 u93 93),Z2035,Z2035⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6723,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z497,(R Z4396 u93 93),Z7812,Z497⟩,⟨Z1392,Z5325,Z1392,Z1392⟩,⟨Z2209,(R Z5664 u100 100),Z2209,Z2209⟩,⟨Z3319,Z6852,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),Z4699,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z5397,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2402,Z5776,Z2402,Z2402⟩,⟨Z3545,Z7048,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3824,Z7379,Z87⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4866,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5515 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2697 116),Z6350,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4220 u107 107),Z7708,(R u7 Z337 7)⟩,⟨(R Z1204 u20 20),Z5242,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2070,(R Z5595 u100 100),Z2070,Z2070⟩,⟨(R u121 Z2949 121),Z6744,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z548,(R Z4473 u100 100),Z548,Z548⟩,⟨Z1436,Z5342,Z1436,Z1436⟩,⟨Z2254,(R (R Z5686 u100 100) u127 127),Z2254,Z2254⟩,⟨Z3359,Z6877,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z4783 u127 127),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1735,(R Z5420 u93 93),Z1735,Z1735⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5800 u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3637,(R Z7129 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3861,Z7535,(R Z165 u20 20)⟩,⟨(R Z1070 u93 93),Z4887,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1966,(R (R Z5533 u93 93) u107 107),Z1966,Z1966⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6494 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4284,(R Z7744 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5262,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),(R Z5618 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),Z6774,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 Z584 80),Z4535,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1554,(R Z5360 u100 100),Z1554,Z1554⟩,⟨(R (R Z2289 u100 100) u107 107),Z5712,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3417,Z6898,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),Z4800,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,Z5437,Z1767,Z1767⟩,⟨(R Z2501 u128 128),(R Z5837 u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3674,Z7158,Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37139 ok37139)
