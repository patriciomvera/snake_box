import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s27397 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 8486484142194890063896) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 8855473095452583051340) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 828755799856988180) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 837753102634795032) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994520702000933650442) (lf 1080976068271767580) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854109071898132620) (lf 8855473108646722584676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419363537) (lf 7453376403172240179226) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7748434236364146507923) (lf 963869282075574283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9150503889449974857772) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 1103490771094913056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 108864000032838) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416393367) (lf 1117019160485757030) (lf 12416393367) (lf 12416393367)) (node (lf 483373) (lf 9150548929844295155764) (lf 483373) (lf 483373)) (node (lf 69825498701911) (lf 828750301493461000) (lf 69825498701911) (lf 69825498701911)) (lf 3244321))) (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 810742494416699420) (lf 55528357404707) (lf 55528357404707)) (node (lf 15503777987) (lf 9150593983432754987092) (lf 15503777987) (lf 15503777987)) (node (lf 16040878283) (lf 693636812295585814) (lf 16040878283) (lf 16040878283))) (node (node (lf 253963) (lf 98959536390151) (lf 253963) (lf 253963)) (node (lf 3288702989) (lf 1144031961552699420) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 134699301601288) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 828753601907441700) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235077) (lf 837769590141796363) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 8486529189186280128556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134471) (lf 134701315325990) (lf 14430134471) (lf 14430134471)) (node (lf 17248952545) (lf 8781560015069509140550) (lf 17248952545) (lf 17248952545))) (node (node (lf 120409073901723) (lf 1143997876691763224) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 9371972909123995729972) (lf 12819325103) (lf 12819325103)) (node (lf 193520556703776) (lf 6272559594774731063308) (lf 193520556703776) (lf 193520556703776)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 954862082686615580) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 9371927891819419615318) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 891813891356016662) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 123154362794012) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1080990361923141660) (lf 4228243495) (lf 4228243495)) (node (lf 16174948559) (lf 134699570495500) (lf 16174948559) (lf 16174948559)) (node (lf 8523800679) (lf 101166210678822) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517438318590189256710) (lf 1026922976333217803) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7010591510958326464662) (lf 9150404814656219037748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950549) (lf 134704134553680) (lf 16711950549) (lf 16711950549)) (lf 3227913)) (node (node (lf 10477894764999764770828) (lf 9150395792063801491480) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12752191648) (lf 9371927874227233570870) (lf 12752191648) (lf 12752191648)) (node (lf 1892579) (lf 828747003226963980) (lf 1892579) (lf 1892579)) (lf 3277119))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 1144014369366392860) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 8855446081551400173658) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735759) (lf 909809594409762838) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14027071633) (lf 918828891043889196) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 9150395803058917769260) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 1103472078725873686) (lf 5704933395) (lf 5704933395)) (node (lf 9372063017957162926262) (lf 108863999754288) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 18143619768329) (lf 1026938371845161046) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 8486421107193269551156) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 1103496271471706186) (lf 120410684874907) (lf 120410684874907)) (lf 3227925)) (node (node (lf 12819095707) (lf 9371864807339775852568) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 9150539925943575281722) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7453376395475658784780) (lf 1892455) (lf 1892455)) (lf 3244363)))) (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 8486511163792654336024) (lf 3422871587) (lf 3422871587)) (node (lf 15369674949) (lf 8043744303011894837332) (lf 15369674949) (lf 15369674949)) (node (lf 1071983720075411622) (lf 909828289731313684) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112709673787525) (lf 963853892201398296) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234467) (lf 1008922871206674460) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 9372026978707803340900) (lf 5436465227) (lf 5436465227)) (node (lf 140753663525072) (lf 84669375430682) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 29139004497941) (lf 1008905279020367883) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 8855392013067104190508) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832804037) (lf 134701180649508) (lf 14832804037) (lf 14832804037)) (node (lf 140204310388927) (lf 111063023288394) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805780617) (lf 1144050653854679160) (lf 10805780617) (lf 10805780617)) (node (lf 368669) (lf 8486484157588052852788) (lf 368669) (lf 368669)) (node (lf 52232909938767) (lf 7305658325498614562824) (lf 52232909938767) (lf 52232909938767)) (lf 3162407))) (node (node (node (lf 873787397950718084) (lf 3359079) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348927598900822020) (lf 954857684640038940) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466157489704943750) (lf 9150611997831264501844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857723248842) (lf 720658410730946582) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 647215) (lf 100059182235659) (lf 647215) (lf 647215)) (node (lf 130303739076749) (lf 1080983764853276700) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416656582) (lf 1103490769484300296) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859763) (lf 101166076379172) (lf 1859763) (lf 1859763))) (node (node (lf 954846693886673028) (lf 981884783385329718) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957911) (lf 8855473077860397006892) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650839) (lf 1103496269324222506) (lf 16577650839) (lf 16577650839)) (node (lf 3187075) (lf 1071965570348073030) (lf 3187075) (lf 3187075))) (node (node (lf 119859250970779) (lf 8855211858086892765208) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819292319) (lf 9150666023434607001652) (lf 12819292319) (lf 12819292319)) (node (lf 17248821409) (lf 7231790286609372577804) (lf 17248821409) (lf 17248821409)) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1026919677798285340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 9150593984532266614870) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574823) (lf 101165136936982) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957261) (lf 126452897726492) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 1144046255204073500) (lf 12819226795) (lf 12819226795)) (node (lf 14027432081) (lf 1103473178103300116) (lf 14027432081) (lf 14027432081)) (node (lf 7986798647) (lf 891803991993270310) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782161559) (lf 1144016568389681163) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 7896044232040197341236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040033) (lf 1103489673596534846) (lf 2040033) (lf 2040033)) (lf 3178765)) (node (node (lf 4228128799) (lf 7822257240352062128152) (lf 4228128799) (lf 4228128799)) (node (lf 17181376672) (lf 8855464076158700388406) (lf 17181376672) (lf 17181376672)) (node (lf 1859747) (lf 828753600296828940) (lf 1859747) (lf 1859747)) (lf 3178821))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508069) (lf 981886979388424220) (lf 12416508069) (lf 12416508069)) (node (lf 1495237412451287052) (lf 9371972930014716657754) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114718415) (lf 1071939182069088278) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 1008900880973791243) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 9150404810258172526636) (lf 3691405347) (lf 3691405347)) (node (lf 14295916739) (lf 134702523662358) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 909835981346619440) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261021641035644936) (lf 1117010364392734806) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1531963) (lf 8043735278220454035508) (lf 1531963) (lf 1531963)) (node (lf 990912328639266970) (lf 1103512764549021776) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293463)) (node (node (lf 53328528777233) (lf 8855392002071987912728) (lf 53328528777233) (lf 53328528777233)) (node (lf 8338874188302428700867) (lf 9150566947541339553850) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 76972794036236) (lf 57731273252903) (lf 57731273252903)) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 8855464059666025971736) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 8265123246295321624660) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 1071957876316946452) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112159850864772) (lf 1035911484024225803) (lf 112159850864772) (lf 112159850864772)) (node (lf 837765199746654370) (lf 1117009263874179100) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 9372063008604333998182) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 101165807943712) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 1035926877187244043) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098977826827436180) (lf 9150548925446248644652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 1103496268921569316) (lf 1761367) (lf 1761367)) (node (lf 140754603065534) (lf 12348883038) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 1269787) (lf 918817891967795224) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 8412724202890844700724) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424664121374) (lf 101164197412872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3228009) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 1026915279751708700) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712327) (lf 9371981933915436531796) (lf 1712327) (lf 1712327)) (node (lf 130857051963562) (lf 7305658333195195957270) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433745) (lf 112159246352412) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1035951066443415580) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 134699302060040) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007269) (lf 828755801064947750) (lf 2007269) (lf 2007269))) (node (node (lf 954862087250813060) (lf 1080963975187660854) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802102669479) (lf 9372062976718496792620) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761493) (lf 134703462531120) (lf 1761493) (lf 1761493)) (lf 3318163)) (node (node (lf 18143888236557) (lf 7527082313574408159256) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 8265096208204882935862) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 666609716973174796) (lf 6913040483) (lf 6913040483)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 1144013269854748700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698520779) (lf 8855473100950141190230) (lf 14698520779) (lf 14698520779)) (node (lf 110621361578709332299202606) (lf 855766399552307222) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288604689) (lf 136348502523932) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 7527082324569524437036) (lf 16040583343) (lf 16040583343)) (node (lf 16175079633) (lf 1103486372243030036) (lf 16175079633) (lf 16175079633)) (node (lf 16712130775) (lf 891813892698193962) (lf 16712130775) (lf 16712130775))) (node (node (lf 6715326495144419672198) (lf 1008922871206674439) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136901614297269) (lf 8486340042399976734772) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 1103490773510832196) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 6375596059) (lf 8855274908481676066840) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 9371981917422762115126) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 101164465389580) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3162439))) (node (node (node (lf 1187977) (lf 3506559) (lf 1187977) (lf 1187977)) (node (lf 12349391012) (lf 1080966172666970140) (lf 12349391012) (lf 12349391012)) (node (lf 130306155323595) (lf 8486529217773582450784) (lf 130306155323595) (lf 130306155323595)) (node (lf 1974385) (lf 101165404913690) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 819754097288069172) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 9150422824656682041388) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 134700241502230) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 936853188446388286) (lf 2105589) (lf 2105589))) (node (node (lf 84122774184073) (lf 1035947767908483083) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276699) (lf 8855392017465150701620) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 828743704423596040) (lf 14832853197) (lf 14832853197)) (lf 3522841)) (node (node (lf 10625756950164884652048) (lf 8265105198911463276568) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55530505150469) (lf 8855464078357723643962) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029808136231) (lf 675621314274443284) (lf 61029808136231) (lf 61029808136231)) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 9150620972045170425880) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 9371927890719907987540) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 8781587009179482718228) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 139275) (lf 1143997877296545816) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 1026938369496236060) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1103464381204840456) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 7674737335355692335136) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190675) (lf 1116991671687872523) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 9371927868729675431980) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 1103486373450989606) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249067233) (lf 891817186803892286) (lf 17249067233) (lf 17249067233))) (node (node (lf 85232590831888008332066826) (lf 1026904284635299864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732696719070832476190) (lf 9371954894725486215220) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 193520556818512) (lf 5682263784414951669772) (lf 193520556818512) (lf 193520556818512)) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3260783) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 1144008871808172060) (lf 11611185285) (lf 11611185285)) (node (lf 14027366537) (lf 8412697199984778100822) (lf 14027366537) (lf 14027366537)) (node (lf 1941677) (lf 7305676347593705472022) (lf 1941677) (lf 1941677))) (node (node (lf 1433759) (lf 117656804573212) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 1035953265466703900) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473473078771728) (lf 134699570036748) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8523817079) (lf 891813892429758502) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447000599) (lf 1144014369366392843) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 8264961099116549947444) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040023) (lf 16442523696) (lf 2040023) (lf 2040023)) (lf 3547567)) (node (node (lf 1946378253) (lf 8264952076524132401176) (lf 1946378253) (lf 1946378253)) (node (lf 12819308705) (lf 9371900852629469298742) (lf 12819308705) (lf 12819308705)) (node (lf 15504023779) (lf 828744804203675660) (lf 15504023779) (lf 15504023779)) (lf 3391803))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 1008906378532012060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 9372026971011221946454) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175194319) (lf 891795195900248086) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715085) (lf 139646432673803) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 8264952087519248678956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 134700107284500) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 855777394668585002) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551422750854) (lf 1117009264881107028) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 7822338320538517733428) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224209946) (lf 1103496271203270726) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244303)) (node (node (lf 10805829787) (lf 8412634115505134338072) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 7822338323837052616762) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 101164465766412) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293511))) (node (node (node (lf 352267) (lf 83571943637016) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 963882476215304220) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 8855473106447699329120) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 101165405372442) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 918833289090400308) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8265060173910305767468) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 134700510019610) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 107764488405060) (lf 2007261) (lf 2007261))) (node (node (lf 101715631349911) (lf 1117015860944044043) (lf 101715631349911) (lf 101715631349911)) (node (lf 104466155454618) (lf 8265105214304626065460) (lf 104466155454618) (lf 104466155454618)) (node (lf 1008927827197329612) (lf 828744803935240200) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3391773)) (node (node (lf 10805780625) (lf 9150548914451132366872) (lf 10805780625) (lf 10805780625)) (node (lf 11953940565911115702276) (lf 9150539935839179931724) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407143526567) (lf 720657310548230164) (lf 131407143526567) (lf 131407143526567)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 9150566928849641881624) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 9150621000632472748108) (lf 14295867589) (lf 14295867589)) (node (lf 135805189808295) (lf 101165002260500) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000833945388945089052676) (lf 954846692946640920) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 1117004865827602460) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854107422429315212) (lf 9150621013826612281444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153054011731837136) (lf 7674737332057157451802) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1220629) (lf 981883683873701940) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 9371864818334892130348) (lf 3557072917) (lf 3557072917)) (node (lf 1531270608053633044) (lf 134700912590880) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 1071965575314260038) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805780629) (lf 1117019159478976523) (lf 10805780629) (lf 10805780629)) (node (lf 483357) (lf 9371909858729212428340) (lf 483357) (lf 483357)) (node (lf 53332690001951) (lf 7674566185375712411656) (lf 53332690001951) (lf 53332690001951)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 819749693805658140) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503843527) (lf 9371954912317672259668) (lf 15503843527) (lf 15503843527)) (node (lf 16040878251) (lf 828750302432985110) (lf 16040878251) (lf 16040878251))) (node (node (lf 385035) (lf 98965106622492) (lf 385035) (lf 385035)) (node (lf 11068262641749675245580) (lf 1008926169741606940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893198023) (lf 134702523547656) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 765702103586127908) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 954863185621057590) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512780695877238806) (lf 8855464070661142249516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134423) (lf 1103512761730449446) (lf 14430134423) (lf 14430134423)) (node (lf 2105585) (lf 936857580453101638) (lf 2105585) (lf 2105585))) (node (node (lf 120409073868947) (lf 6641602569237720039448) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 8855473082258443518004) (lf 12819325087) (lf 12819325087)) (node (lf 15101304993) (lf 666609713886167052) (lf 15101304993) (lf 15101304993)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 963869282075574300) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 8412724221582542372950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 909828289865531414) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 123151744991243) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1117019159478976540) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 1103464382010146836) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800663) (lf 1071957877524906022) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279781031942) (lf 1035930175722176523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 9371765743541136310324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101239449) (lf 16443179102) (lf 15101239449) (lf 15101239449)) (lf 3260681)) (node (node (lf 1302559) (lf 9371756720948718764056) (lf 1302559) (lf 1302559)) (node (lf 17181425848) (lf 8412724203990356328502) (lf 17181425848) (lf 17181425848)) (node (lf 15504007363) (lf 7453178237092054122508) (lf 15504007363) (lf 15504007363)) (lf 3309887))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 918836583665713180) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 9150593986731289870426) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 936831192845123606) (lf 17114718439) (lf 17114718439))) (node (node (lf 936836693155217544) (lf 918828887084204043) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3691421747) (lf 9371756731943835041836) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1103473178237517846) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 12348801072) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 1035945571099918422) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622837) (lf 8855355988668131672116) (lf 16711622837) (lf 16711622837)) (node (lf 120960977617098) (lf 134703731163210) (lf 120960977617098) (lf 120960977617098)) (lf 3162391)) (node (node (lf 12819095703) (lf 8043735262827291246616) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 9371900854828492554298) (lf 15235342531) (lf 15235342531)) (node (lf 57731273482279) (lf 8781541968785162420236) (lf 57731273482279) (lf 57731273482279)) (lf 3342667)))) (node (node (node (node (lf 286731) (lf 3391835) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 9150593950447406153752) (lf 6644097059) (lf 6644097059)) (node (lf 14295801989) (lf 8265105231896812109908) (lf 14295801989) (lf 14295801989)) (node (lf 1108012517094375590) (lf 936849887495585812) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552868493) (lf 963853888912556043) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550774955) (lf 1026937269984591900) (lf 12550774955) (lf 12550774955)) (node (lf 5436465223) (lf 9372063007504822370404) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 828753601639006240) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 1026919680147488820) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 9150539918246993887276) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832803989) (lf 134702523777060) (lf 14832803989) (lf 14832803989)) (node (lf 140754603131118) (lf 114361558089808) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 12416458905) (lf 774702701744455704) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 8855419039062914973748) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 747672311242735624) (lf 69825364451415) (lf 69825364451415)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 963864884028997660) (lf 11611185315) (lf 11611185315)) (node (lf 14027382981) (lf 9371972926716181774420) (lf 14027382981) (lf 14027382981)) (node (lf 130857723248810) (lf 7305649325995941199894) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 81605370723245044590002182) (lf 102258473926663) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129753983303844) (lf 1117012562409111580) (lf 129753983303844) (lf 129753983303844)) (node (lf 1712209) (lf 1103492968507588616) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 101166076461092) (lf 1728691) (lf 1728691))) (node (node (lf 954862087250813074) (lf 1008906378532012043) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015777091751) (lf 9150620983040286703660) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 134701583761450) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 936859779476357194) (lf 3195139) (lf 3195139))) (node (node (lf 119859250946194) (lf 9150359763266782461976) (lf 119859250946194) (lf 119859250946194)) (node (lf 17114325175) (lf 9372026952319524274228) (lf 17114325175) (lf 17114325175)) (node (lf 141302345375905) (lf 7305577262904345001996) (lf 141302345375905) (lf 141302345375905)) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1035926877187244060) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 8855464093750886432854) (lf 13893214411) (lf 13893214411)) (node (lf 69826572574799) (lf 1071957876451164182) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731785) (lf 126450682527755) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 1144050653250650140) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 1103475377126588436) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986667575) (lf 91266445197350) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 1035940071326973963) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 8043618184630142189620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843353) (lf 1103490773108179006) (lf 1843353) (lf 1843353)) (lf 3195149)) (node (node (lf 6375612447) (lf 7896044216647034552344) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 9371972910223507357750) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7453232280287582666764) (lf 1876069) (lf 1876069)) (lf 3195205))) (node (node (node (lf 1188963496369373188) (lf 3408255) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11208532105) (lf 1008908577555300380) (lf 11208532105) (lf 11208532105)) (node (lf 1495239061920055308) (lf 9371981937213971415130) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17114718383) (lf 720660609083113498) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 1026915279751708683) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 8412553061706957799468) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 1103486372377247766) (lf 14295916691) (lf 14295916691)) (node (lf 25233924200) (lf 1071965570347876400) (lf 25233924200) (lf 25233924200))) (node (node (lf 1261025489527685128) (lf 1008926169741606923) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 34638576050203) (lf 8265096207105371308084) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 16442523742) (lf 120410617757850) (lf 120410617757850)) (lf 3326231)) (node (node (lf 53328528744465) (lf 9150539907251877609496) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613893) (lf 9371927876426256826426) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 5903633724897170210836) (lf 61029808365639) (lf 61029808365639)) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3375457) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 9150611964845915668504) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 8486484175180238897236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 7453376399873705295892) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891648401540) (lf 1080947482513244184) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1417261) (lf 1144030862041055260) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9372063014101892137072) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 101165808025632) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 1080962875676033076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296204436) (lf 8265123224305089069100) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232641470535) (lf 134701181108260) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204243271870) (lf 130854232637544) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 50031738724379) (lf 954846689523630104) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672815) (lf 8486511179185817124916) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658223678075989245982) (lf 882780300735184904) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 1035922479140667420) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027382921) (lf 9150666041026793046100) (lf 14027382921) (lf 14027382921)) (node (lf 1974509) (lf 7674593214670058078230) (lf 1974509) (lf 1974509))) (node (node (lf 1695889) (lf 112155286536203) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1080987063388209180) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192721) (lf 1103463281961631756) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007253) (lf 101166210220070) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 1080963973643681803) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 6863008549512073887796) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711868629) (lf 134703730999344) (lf 16711868629) (lf 16711868629)) (lf 3350935)) (node (node (lf 2214830107) (lf 7822230218754297856024) (lf 2214830107) (lf 2214830107)) (node (lf 105015911309471) (lf 8486457137089800208438) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 666609717644263436) (lf 6778806339) (lf 6778806339)) (lf 3408183))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 837769590141796380) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198019) (lf 9150621006130030886998) (lf 13893198019) (lf 13893198019)) (node (lf 13503584176538181550126) (lf 7674728322658879438870) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5436088337) (lf 136347495137291) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 7822230229749414133804) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206673) (lf 1103489670777962516) (lf 15101206673) (lf 15101206673)) (node (lf 16712130743) (lf 936849888971980842) (lf 16712130743) (lf 16712130743))) (node (node (lf 7895918115861830975622) (lf 1008922871206674443) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515703) (lf 8855274923874838855732) (lf 1515703) (lf 1515703)) (node (lf 52232909840411) (lf 134703328510020) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 4228112407) (lf 9150422813661565763608) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 9150666024534118629430) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 76972793659404) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211591))) (node (node (node (lf 1253513) (lf 9059926027) (lf 1253513) (lf 1253513)) (node (lf 11141415048) (lf 1116994970222805020) (lf 11141415048) (lf 11141415048)) (node (lf 114912724082829) (lf 8855464099248444571744) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913489) (lf 909828290133966874) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 819754091852234763) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 9371783753541599313964) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 134700241584150) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 104465953521726) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462613) (lf 1080983766396960858) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911211163) (lf 9150539922645040398388) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 7674512142180183867400) (lf 15101305045) (lf 15101305045)) (lf 3162395)) (node (node (lf 10625756950164884619280) (lf 8412679151501408124952) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042021381) (lf 9150611983537613340730) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798918) (lf 6125039689778361270292) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 9150666008041444212760) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504384708614) (lf 8412724220483030745172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361844068098150) (lf 828747003898052630) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 253969) (lf 94560953008135) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 1035945568885194780) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1103469878763061256) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 8781541979780278698016) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235091) (lf 1144013270459334708) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 8412724198492798189612) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672326) (lf 1103490771497566246) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105599) (lf 104460584730686) (lf 2105599) (lf 2105599))) (node (node (lf 85232590957989897477251082) (lf 1035911484024258584) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732696719070564040734) (lf 8486529193584326639668) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 193520556818464) (lf 5903624713299868942348) (lf 193520556818464) (lf 193520556818464)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 819754091852234780) (lf 15369347237) (lf 15369347237)) (node (lf 1613961) (lf 8486484176279750525014) (lf 1613961) (lf 1613961)) (node (lf 16175177957) (lf 7674611229068567592982) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695903) (lf 117653515763723) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1080989262411497500) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 134702523580428) (lf 14027448525) (lf 14027448525)) (node (lf 8121147495) (lf 909828290939273254) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832446984211) (lf 954865384644313146) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642742935) (lf 8412535051706494795828) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761433) (lf 134706147213360) (lf 1761433) (lf 1761433)) (lf 3383707)) (node (node (lf 18143888187405) (lf 8412526029114077249560) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248542905) (lf 8412679167994082541622) (lf 17248542905) (lf 17248542905)) (node (lf 1876195) (lf 7305586270103599759372) (lf 1876195) (lf 1876195)) (lf 3162431))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 1026920777309929500) (lf 11745419427) (lf 11745419427)) (node (lf 1679437) (lf 9372062999808240975958) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 891795196571336726) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940557) (lf 810742494416699403) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 8412526040109193527340) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 134700107366420) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 7453376411968333201450) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1144030862645379156) (lf 1253401) (lf 1253401)) (node (lf 1515701) (lf 8043699249423435006004) (lf 1515701) (lf 1515701)) (node (lf 1558295504352788506) (lf 134703462727750) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260687)) (node (node (lf 10805829783) (lf 8486421091800106762264) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 9150503897146556252218) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 101164465848332) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342663))) (node (node (node (lf 614411) (lf 83564762955787) (lf 614411) (lf 614411)) (node (lf 32438613270563) (lf 1008918473160097820) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510062301325) (lf 9371981940512506298464) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792662138960) (lf 1071957876719599642) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161207443) (lf 954862086109429812) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 8412634126500250615852) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 1103472079396962336) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 909835988728627270) (lf 1941725) (lf 1941725))) (node (node (lf 10805780631) (lf 1144037459110920203) (lf 10805780631) (lf 10805780631)) (node (lf 104466155389082) (lf 8412679166894570913844) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690034775) (lf 7305586267904576503816) (lf 53332690034775) (lf 53332690034775)) (lf 3440925)) (node (node (lf 15100813465) (lf 9371909843336049639448) (lf 15100813465) (lf 15100813465)) (node (lf 13758931139) (lf 8486529206778466173004) (lf 13758931139) (lf 13758931139)) (node (lf 127008828350631) (lf 828753600833699860) (lf 127008828350631) (lf 127008828350631)) (lf 3473749))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 9371927857734559154200) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 9150666036628746534988) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365720846534) (lf 81370840170516) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017446539126980612) (lf 954846689523597323) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 1144026463994478620) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 9371981942711529554020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140753663541484) (lf 8781541976481743814682) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46731190509587) (lf 981883680853491723) (lf 46731190509587) (lf 46731190509587)) (node (lf 1387137825643986964) (lf 8265096202707324796972) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681532436) (lf 134700912672800) (lf 186922681532436) (lf 186922681532436)) (node (lf 1720444884563640382) (lf 936859785516154954) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12416393365) (lf 1144040757645852683) (lf 12416393365) (lf 12416393365)) (node (lf 434221) (lf 8265123228703135580212) (lf 434221) (lf 434221)) (node (lf 69825498701903) (lf 720650713478463496) (lf 69825498701903) (lf 69825498701903)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 837764092583575580) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 8486529211176512684116) (lf 15503909063) (lf 15503909063)) (node (lf 16040681643) (lf 7674566193072293806102) (lf 16040681643) (lf 16040681643))) (node (node (lf 385055) (lf 98959536390155) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 1026940568519524380) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1103486371437723656) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 90166933192740) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283269) (lf 954863182198259723) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503480342) (lf 9150611975841031946284) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577650887) (lf 134701583302698) (lf 16577650887) (lf 16577650887)) (node (lf 2105569) (lf 8781587036667273412678) (lf 2105569) (lf 2105569))) (node (node (lf 102265185853586) (lf 7527046284777389129752) (lf 102265185853586) (lf 102265185853586)) (node (lf 17114325179) (lf 9150620987438333214772) (lf 17114325179) (lf 17114325179)) (node (lf 123709890896033) (lf 828743704692031500) (lf 123709890896033) (lf 123709890896033)) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 981883680853491740) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175202411205714526218) (lf 8486511197877514797142) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906480301) (lf 936849887629803542) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 125353386082332) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1144040757645852700) (lf 7449600047) (lf 7449600047)) (node (lf 15101206733) (lf 1103469879568367636) (lf 15101206733) (lf 15101206733)) (node (lf 8523800631) (lf 7453376409769309945894) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615582834835) (lf 1116994971229945914) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 7527109350565335220276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040021) (lf 16443179112) (lf 2040021) (lf 2040021)) (lf 3293449)) (node (node (lf 2214846491) (lf 7527091320773662916632) (lf 2214846491) (lf 2214846491)) (node (lf 140750240546976) (lf 8855446061760190873654) (lf 140750240546976) (lf 140750240546976)) (node (lf 15504007331) (lf 828750301761896460) (lf 15504007331) (lf 15504007331)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3416479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 954865381221548060) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920104516) (lf 9371954915616207143002) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911055) (lf 8781587010278994346006) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 954857684640038923) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 7527091331768779194412) (lf 3557187619) (lf 3557187619)) (node (lf 5839151123) (lf 1103475377260806166) (lf 5839151123) (lf 5839151123)) (node (lf 206716307161192) (lf 12348882992) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10330320810210796666888) (lf 1035945568885194763) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515673) (lf 9150503893848021368884) (lf 1515673) (lf 1515673)) (node (lf 120960977617050) (lf 134703731245130) (lf 120960977617050) (lf 120960977617050)) (lf 3227927)) (node (node (lf 1318945) (lf 8412670144302153367576) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 9150548933142830039098) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 909804096851623948) (lf 61029942616135) (lf 61029942616135)) (lf 3391821)))) (node (node (node (node (lf 548875) (lf 3440987) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 9371954879332323426328) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 8855401042256591503444) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720617126) (lf 101165002637332) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835717) (lf 1008889885857349643) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550791339) (lf 1035944469373550620) (lf 12550791339) (lf 12550791339)) (node (lf 6376005711) (lf 9150666050922397696102) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 7305658338692754096160) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 1026919677798285323) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 8043744281021662281772) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14295802005) (lf 1103489671851704356) (lf 14295802005) (lf 14295802005)) (node (lf 1153061708850118846) (lf 114361558171728) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12416393353) (lf 810731499300290584) (lf 12416393353) (lf 12416393353)) (node (lf 69823216705591) (lf 9150566944242804670516) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 891813890416492552) (lf 69825364418639) (lf 69825364418639)) (lf 3227943))) (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 981879282806915100) (lf 12148056227) (lf 12148056227)) (node (lf 1630405) (lf 8855473099850629562452) (lf 1630405) (lf 1630405)) (node (lf 130857723052202) (lf 7674584207470803320854) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1187975) (lf 102263641554972) (lf 1187975) (lf 1187975)) (node (lf 129753983303820) (lf 1144034160575987740) (lf 129753983303820) (lf 129753983303820)) (node (lf 62128917192783) (lf 1103496267042521096) (lf 62128917192783) (lf 62128917192783)) (node (lf 1108019663920054450) (lf 7453376408669798318116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7822230218758660702340) (lf 1026920779659116598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091735) (lf 9150666019036560490540) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 16443179056) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227907) (lf 130849266532446) (lf 3227907) (lf 3227907))) (node (node (lf 981886983952621714) (lf 6715425574329711493144) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325167) (lf 9372062981116543303732) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214430625952) (lf 7453151215494289850380) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 56628540137507) (lf 1080962874132037660) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410282221763) (lf 9150611998930776129622) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574767) (lf 7674701301061115166742) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288473609) (lf 131950455947292) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 6715425585324827770924) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 134700106907668) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114800375) (lf 1071947978162028582) (lf 17114800375) (lf 17114800375))) (node (node (lf 118209782145171) (lf 963886877550231636) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 8264979113515059462196) (lf 12416639157) (lf 12416639157)) (node (lf 2039961) (lf 134702925856830) (lf 2039961) (lf 2039961)) (lf 3244301)) (node (node (lf 2080595991) (lf 8264979098121896673304) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 8855473083357955145782) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 828755799320117260) (lf 57731139018789) (lf 57731139018789)) (lf 3227973))) (node (node (node (lf 1188963496839159814) (lf 3441023) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416508041) (lf 1026922976333217820) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082885) (lf 9372026973210245202010) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452495) (lf 828753601236353050) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5570224147) (lf 1035922479140667403) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 8486340038001930223660) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1103490770423824406) (lf 14698602707) (lf 14698602707)) (node (lf 16712130745) (lf 6980091952) (lf 16712130745) (lf 16712130745))) (node (node (lf 1261025489527668744) (lf 1026940570868416602) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11584834533905444192282) (lf 8412670159695316156468) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305051) (lf 134706147213416) (lf 15101305051) (lf 15101305051)) (lf 3408153)) (node (node (lf 10625473221738958618640) (lf 9371900836136794882072) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042021443) (lf 9150593969139103825978) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808365607) (lf 828744804740546580) (lf 61029808365607) (lf 61029808365607)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 9371972893730832941080) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 8855419056655101018196) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 7674737328758622568468) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112161729937549) (lf 1116976279532273688) (lf 112161729937549) (lf 112161729937549)) (node (lf 26941055131685) (lf 981902372551442460) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1103458883646619656) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 882793494874718240) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 1080962874132037643) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 8855419034664868462636) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 1103512761596231716) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249067257) (lf 7453376422963449479230) (lf 17249067257) (lf 17249067257))) (node (node (lf 50031738740763) (lf 981868287690506264) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672799) (lf 8855446060660679245876) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 74773770780680) (lf 1843297) (lf 1843297)) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 1080958476085461020) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630345) (lf 9372026969911710318676) (lf 1630345) (lf 1630345)) (node (lf 1941733) (lf 747680007824130070) (lf 1941733) (lf 1941733))) (node (node (lf 1302663) (lf 116557292929052) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 1117015860944044060) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 1103472078054785036) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007221) (lf 855785095410728998) (lf 2007221) (lf 2007221))) (node (node (lf 30238247673875) (lf 1116992772206690358) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642841255) (lf 7527091336166825705524) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430150809) (lf 134704133701680) (lf 14430150809) (lf 14430150809)) (lf 3482023)) (node (node (lf 15944730714125) (lf 7896017195049270280216) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866551) (lf 8855392018564662329398) (lf 140200551866551) (lf 140200551866551)) (node (lf 6778806307) (lf 8781316788803793485836) (lf 6778806307) (lf 6778806307)) (lf 3424567))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 10847144912192639614982) (lf 918834384642424860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698537163) (lf 9371981935014948159574) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 7453376400973216923670) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 139646432673799) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 7896017206044386557996) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948497) (lf 1103490770289606676) (lf 16174948497) (lf 16174948497)) (node (lf 17114783975) (lf 101166479032362) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026202252887867526) (lf 1035944471588290644) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 9150422829054728552500) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224275530) (lf 134703328591940) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162383)) (node (node (lf 6375596055) (lf 9371783742546483036184) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 9372026953419035902006) (lf 6644359235) (lf 6644359235)) (node (lf 1603338648727093284) (lf 891813890684928012) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3227975))) (node (node (node (lf 106507) (lf 98965106622475) (lf 106507) (lf 106507)) (node (lf 12349390984) (lf 1144016568389681180) (lf 12349390984) (lf 12349390984)) (node (lf 112713566560397) (lf 9150612004428334268512) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 936849887898239002) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 837768495797583924) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 7822338316140471222316) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1103490770692259866) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 936856486981271620) (lf 2105565) (lf 2105565))) (node (node (lf 10268893333) (lf 1117012563415990362) (lf 10268893333) (lf 10268893333)) (node (lf 102816351084699) (lf 9371900851529957670964) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 666607517949919240) (lf 15101305037) (lf 15101305037)) (lf 3195163)) (node (node (lf 10805829785) (lf 8486466127796380549144) (lf 10805829785) (lf 10805829785)) (node (lf 11953868503918561476612) (lf 9371972912422530613306) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118798886) (lf 828750302298767380) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 9372026936926361485336) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854511622) (lf 8486511196778003169364) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040960171) (lf 7010456384819777716246) (lf 16040960171) (lf 16040960171))) (node (node (lf 385041) (lf 94567060045852) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 1080981565829988380) (lf 3288703013) (lf 3288703013)) (node (lf 14027448523) (lf 1103472077786349576) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 8781587015776552484896) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283283) (lf 1144013269854748683) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579116744491030) (lf 8855446056262632734764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12618104422856248672278) (lf 1103496269055787046) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018097) (lf 7674755370644922777670) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590957989897410068490) (lf 1080947480969052184) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 8855464075059188760628) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457250336) (lf 6051198665889813790732) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 837768490630152220) (lf 12148056197) (lf 12148056197)) (node (lf 1712265) (lf 8855419057754612645974) (lf 1712265) (lf 1712265)) (node (lf 16175177933) (lf 101165136478230) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695919) (lf 119852807454731) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1117018059967332380) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 1103490769752735756) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147479) (lf 936849888703545382) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447049751) (lf 963872583899070522) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 8486322028001467220020) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711868569) (lf 134703329247300) (lf 16711868569) (lf 16711868569)) (lf 3178761)) (node (node (lf 2214830101) (lf 8486313005409049673752) (lf 2214830101) (lf 2214830101)) (node (lf 17248542881) (lf 9150548930943806783542) (lf 17248542881) (lf 17248542881)) (node (lf 15369789635) (lf 7674521151578461880332) (lf 15369789635) (lf 15369789635)) (lf 3211583))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 1035927976698888220) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 8412724223781565628506) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735783) (lf 8781541974282720559126) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805715081) (lf 819749699241558060) (lf 10805715081) (lf 10805715081)) (node (lf 1369155862660497424) (lf 8486313016404165951532) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6107603027) (lf 1103512760522489876) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 7674737340853250474026) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 1144030862041055243) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416622745) (lf 8265060178308352278580) (lf 12416622745) (lf 12416622745)) (node (lf 12765570287405265141786) (lf 134703462809670) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293455)) (node (node (lf 12819112095) (lf 8855355973274968883224) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 8265096210403906191418) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 855760901994168332) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162443))) (node (node (node (lf 1155085) (lf 810731504870522904) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 1026932871938015260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 9372026976508780085344) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792662138928) (lf 855768597904474138) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013756563) (lf 954862082686615563) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8486421102795223040044) (lf 12550824083) (lf 12550824083)) (node (lf 186922681647172) (lf 1103473178908606496) (lf 186922681647172) (lf 186922681647172)) (node (lf 140753864851676) (lf 936857586492899398) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 101715094462601) (lf 1035953265466703883) (lf 101715094462601) (lf 101715094462601)) (node (lf 102816283967642) (lf 8486466143189543338036) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825498701915) (lf 7674521149379438624776) (lf 69825498701915) (lf 69825498701915)) (lf 3522845)) (node (node (lf 15100813457) (lf 8265123213309972791320) (lf 15100813457) (lf 15100813457)) (node (lf 14295802051) (lf 8855464088253328293964) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941383) (lf 7305658332095684329492) (lf 135805726941383) (lf 135805726941383)) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 8412724187497681911832) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 9372062994310682837068) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720846502) (lf 855785094202769428) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95117487743109) (lf 963853888912556039) (lf 95117487743109) (lf 95117487743109)) (node (lf 102815948431523) (lf 981901273039798300) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 9150666049822886068324) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837136) (lf 8781587012478017601562) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46732801122323) (lf 1008905281637974068) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740181) (lf 8486457131592242069548) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916693) (lf 1103475378200330276) (lf 14295916693) (lf 14295916693)) (node (lf 1720444884563509310) (lf 111063023206474) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 101715631349897) (lf 1117024657037197319) (lf 101715631349897) (lf 101715631349897)) (node (lf 434205) (lf 8412697181293080428596) (lf 434205) (lf 434205)) (node (lf 69825498701855) (lf 828753600028393480) (lf 69825498701855) (lf 69825498701855)) (lf 3227941))) (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 918828887084204060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023109831) (lf 8855464092651374805076) (lf 127008023109831) (lf 127008023109831)) (node (lf 15235375275) (lf 720658410059857942) (lf 15235375275) (lf 15235375275))) (node (node (lf 647199) (lf 100064618266652) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 1035947767908483100) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 1103489669972656136) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 891813892295540772) (lf 1859795) (lf 1859795))) (node (node (lf 810731505810817156) (lf 963870384875814966) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957927) (lf 9371972904725949218860) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430036119) (lf 1103490771766001706) (lf 14430036119) (lf 14430036119)) (node (lf 3162371) (lf 108858631241798) (lf 3162371) (lf 3162371))) (node (node (lf 119857371898002) (lf 7822194189957278826520) (lf 119857371898002) (lf 119857371898002)) (node (lf 12819292335) (lf 9371981916323250487348) (lf 12819292335) (lf 12819292335)) (node (lf 15101206689) (lf 7010429357724455305228) (lf 15101206689) (lf 15101206689)) (lf 3326257))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 1008905279020367900) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175256455500754599946) (lf 8855446079352376918102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 101165136855062) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 125351036682251) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1117024657037197340) (lf 11745452199) (lf 11745452199)) (node (lf 16174948557) (lf 1103472078591655956) (lf 16174948557) (lf 16174948557)) (node (lf 7986798679) (lf 7674737338654227218470) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 1144016568994218042) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 7822257255745224917044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745049) (lf 134706147819630) (lf 1745049) (lf 1745049)) (lf 3326217)) (node (node (lf 2214846487) (lf 8412535036313332006936) (lf 2214846487) (lf 2214846487)) (node (lf 17181425824) (lf 9150593966940080570422) (lf 17181425824) (lf 17181425824)) (node (lf 1859779) (lf 738667311682322444) (lf 1859779) (lf 1859779)) (lf 3547567))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 963872580610506780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104460) (lf 8486529214475047567450) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040911023) (lf 82470352175126) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 981879282806915083) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 8412535047308448284716) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 134700241125398) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 104460584468528) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1261025489527685140) (lf 1080981567373705302) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 2039993) (lf 9371864822732938641460) (lf 2039993) (lf 2039993)) (node (lf 120960977551514) (lf 134704133898320) (lf 120960977551514) (lf 120960977551514)) (lf 3277079)) (node (node (lf 53328528777241) (lf 8486457120597125791768) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 8412697184591615311930) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 909804097522712588) (lf 61029942616103) (lf 61029942616103)) (lf 3490125)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 8486529178191163850776) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 9150548947436481200212) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 101165002719252) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 94567664820356) (lf 1035911486239457304) (lf 94567664820356) (lf 94567664820356)) (node (lf 12550758563) (lf 1080980466318344220) (lf 12550758563) (lf 12550758563)) (node (lf 7449747535) (lf 9372026979807314968678) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 828755800662294560) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 1035926879402246196) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319124) (lf 8265105209906579554348) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002017000365523092) (lf 1103490771363348516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140754603131070) (lf 1071971072872398928) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 6789122479188201341064) (lf 837753097467166744) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705583) (lf 9371927873127721943092) (lf 69823216705583) (lf 69823216705583)) (node (lf 105784551419033653416149022) (lf 101164197330952) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260711))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 1008900880973791260) (lf 15369281699) (lf 15369281699)) (node (lf 13356277897) (lf 9150621005030519259220) (lf 13356277897) (lf 13356277897)) (node (lf 129757540335786) (lf 828753600967917590) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1302673) (lf 102258473926667) (lf 1302673) (lf 1302673)) (node (lf 129753983254668) (lf 1026943867054456860) (lf 129753983254668) (lf 129753983254668)) (node (lf 62128917192781) (lf 134699301978120) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 8781541981979301953572) (lf 2040053) (lf 2040053))) (node (node (lf 954862087049461892) (lf 1035927978913873974) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 9372026947921477763116) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255893) (lf 134703328297008) (lf 15101255893) (lf 15101255893)) (lf 3252619)) (node (node (lf 18143888236565) (lf 6862999526919656341528) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325151) (lf 8043735279319965663286) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 7674512144379207122956) (lf 1859683) (lf 1859683)) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 1116991671687872540) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 9371972927815693402198) (lf 13758980291) (lf 13758980291)) (node (lf 13503521126143398363182) (lf 855766398881218582) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957257) (lf 131948911755275) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 6862999537914772619308) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 134702523645972) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130791) (lf 93465468076074) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782210711) (lf 963886874261880843) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 8412553066105004310580) (lf 12416639157) (lf 12416639157)) (node (lf 1117015867253227672) (lf 134702925938750) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3260685)) (node (node (lf 4228112411) (lf 8486340027006813945880) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 9150620988537844842550) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 765688909446594572) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3342661))) (node (node (node (lf 1122437) (lf 3473791) (lf 1122437) (lf 1122437)) (node (lf 12416491657) (lf 1035930175722176540) (lf 12416491657) (lf 12416491657)) (node (lf 121510062301387) (lf 9372063002007264231514) (lf 121510062301387) (lf 121510062301387)) (node (lf 9372026984762097385646) (lf 828755800259641370) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10134659219) (lf 1144008871808172043) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 8855274919476792344620) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1103496267982045206) (lf 14430134467) (lf 14430134467)) (node (lf 1153058410315284664) (lf 891817192172601406) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88520954929301) (lf 1035947770123173978) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276715) (lf 8486457135990288580660) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853205) (lf 5460866824533992112136) (lf 14832853205) (lf 14832853205)) (lf 3490073)) (node (node (lf 87046200935750735069642768) (lf 8043744270026546003992) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 8486529196882861523002) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 7674521155976508391444) (lf 56631493189671) (lf 56631493189671)) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 8855473066865280729112) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512300269574) (lf 9150566961834990714964) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642341) (lf 8781541973183208931348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112161729912964) (lf 1143997876691730439) (lf 112161729912964) (lf 112161729912964)) (node (lf 3288703019) (lf 1008923970718318620) (lf 3288703019) (lf 3288703019)) (node (lf 6375989319) (lf 1103463281693196296) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 7453376406470775062560) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83418980840616371454885892) (lf 1116991672695062580) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638307680295) (lf 9150566939844758159404) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 134702523793446) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249067249) (lf 7674737351848366751806) (lf 17249067249) (lf 17249067249))) (node (node (lf 85231410240267290920763402) (lf 1008889885857382424) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 9150593965840568942644) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332689952801) (lf 5534689831825006821388) (lf 53332689952801) (lf 53332689952801)) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 1116987273641295900) (lf 12148121765) (lf 12148121765)) (node (lf 1712325) (lf 9372062998708729348180) (lf 1712325) (lf 1712325)) (node (lf 1941709) (lf 828755799991205910) (lf 1941709) (lf 1941709))) (node (node (lf 1695879) (lf 116553869918219) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 1144037459110920220) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540220432) (lf 1103475376589717516) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 882806693175001126) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 1144014369970962486) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 7896026217641687826484) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843415) (lf 16442441776) (lf 1843415) (lf 1843415)) (lf 3514795)) (node (node (lf 1946378261) (lf 8043591147639215128600) (lf 1946378261) (lf 1946378261)) (node (lf 9371806279240076607646) (lf 9150539923744552026166) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6913024067) (lf 5682272791614206427148) (lf 6913024067) (lf 6913024067)) (lf 3522871))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 954863182198259740) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698504387) (lf 9150666042126304673878) (lf 14698504387) (lf 14698504387)) (node (lf 17114734831) (lf 7674737329858134196246) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731940489) (lf 139647037456412) (lf 9731940489) (lf 9731940489)) (node (lf 1369121227842879504) (lf 8043591158634331406380) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8855446076609906966672) (lf 1103496267847827476) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114783959) (lf 101166479114282) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551489900678) (lf 1035944469373550603) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622839) (lf 9371783757939645825076) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 1103492972668338246) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211535)) (node (node (lf 6375858207) (lf 7896125281440327368728) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 9372062982216054931510) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 909828289194442764) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260743))) (node (node (node (lf 221195) (lf 126452897726475) (lf 221195) (lf 221195)) (node (lf 12349374600) (lf 954875276826345500) (lf 12349374600) (lf 12349374600)) (node (lf 121509793849485) (lf 9371972933313251541088) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856716849) (lf 101165405290522) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 837768490630152203) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 7896125292435443646508) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 134700509937690) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007277) (lf 107764488323140) (lf 2007277) (lf 2007277))) (node (node (lf 88520954929289) (lf 1035951066443415563) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466155454634) (lf 8043744285419708792884) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832804045) (lf 666607518621007880) (lf 14832804045) (lf 14832804045)) (lf 3277083)) (node (node (lf 15100813471) (lf 8855401009271242670104) (lf 15100813471) (lf 15100813471)) (node (lf 11953940561512599404548) (lf 9150666026733141884986) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143526599) (lf 7674566191972782178324) (lf 131407143526599) (lf 131407143526599)) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 9372062965723380514840) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 8855446078252865290324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906463915) (lf 7674539171474529533974) (lf 15906463915) (lf 15906463915))) (node (node (lf 647185) (lf 94560953008139) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 1117010363385823260) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1103473177297993736) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 87967910314016) (lf 2007219) (lf 2007219))) (node (node (lf 99516071190661) (lf 837769595309211702) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578662) (lf 9150593961442522431532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104419007622332438) (lf 134701315244070) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105593) (lf 909835982688829510) (lf 2105593) (lf 2105593))) (node (node (lf 120407194820755) (lf 1116976278524887064) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325111) (lf 9150611980239078457396) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457250336) (lf 6124985642184786214924) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 918833285130780700) (lf 15369412773) (lf 15369412773)) (node (lf 114362498449544) (lf 9150566962934502342742) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175177901) (lf 891795194289455126) (lf 16175177901) (lf 16175177901))) (node (node (lf 927837191354318982) (lf 123151744991239) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 1144039658134208540) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 1103496267310956556) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 101166210596902) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 981886982408585274) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 8855256909476329340980) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843413) (lf 134703463465030) (lf 1843413) (lf 1843413)) (lf 3211529)) (node (node (lf 2214830093) (lf 8855247886883911794712) (lf 2214830093) (lf 2214830093)) (node (lf 17248493729) (lf 9371909859828724056118) (lf 17248493729) (lf 17248493729)) (node (lf 15369789603) (lf 6272586616372495335436) (lf 15369789603) (lf 15369789603)) (lf 3244351))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 1116992771199516700) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 8486511200076538052698) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192058031) (lf 7674755344256643710998) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940553) (lf 837764092583575563) (lf 14026940553) (lf 14026940553)) (node (lf 1369155862660481040) (lf 8855247897879028072492) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 5704933443) (lf 1103469879702585366) (lf 5704933443) (lf 5704933443)) (node (lf 16577650871) (lf 93465468452906) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 1008923970718318603) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 8412634130898297126964) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 1103512763877933126) (lf 121510733373595) (lf 121510733373595)) (lf 3326223)) (node (node (lf 10671579287) (lf 9150503878454858579992) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 8855392020763685584954) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820014244) (lf 882782499758440460) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195211))) (node (node (node (lf 42334217805837) (lf 819738704125280280) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 1035940071326973980) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132676) (lf 9372063005305799114848) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792259289136) (lf 882790196339834906) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14161240211) (lf 963869285364187188) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 8855355984270085161004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681647124) (lf 134700912214048) (lf 186922681647124) (lf 186922681647124)) (node (lf 2089087) (lf 108863999950918) (lf 2089087) (lf 2089087))) (node (node (lf 10268893321) (lf 1080990361923141643) (lf 10268893321) (lf 10268893321)) (node (lf 483381) (lf 8855401024664405458996) (lf 483381) (lf 483381)) (node (lf 53332690001999) (lf 675614717204676616) (lf 53332690001999) (lf 53332690001999)) (lf 3178785)) (node (node (lf 1008894837821472912) (lf 8412697165899917639704) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369543875) (lf 9150611993433217990732) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941351) (lf 747678908312502292) (lf 135805726941351) (lf 135805726941351)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p27397 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cce02f8f32a0f30b447fc4fef80ba076c0bc815080cb3fbc03250778b8e00a283ac05d03b605dc0a85073856e034416b4fcf85321ca23cbcfcf0f2d40b603b81cf06d60b04103831b205a0a0280fc64508fd01b6066806c8b13162c2c4901f073940b63cb88630f7a40b2214c061085141c631c82aca0df195c38b87109f473f443e1c8110f851e361608057039e40b43c68fa28f7f1bd41e1478d8f1a21443df4b0d8b022c323f1c7c50fc51dce4308772a0db039c0ae813ea0d70094209506983b602fa7f9cff30501320633c84b88eb71734640425380ae094a055c75b0155419e24f80bea0cb3f8404250638fa21cf2830c0db0129417e06d808ea0bb19dc16e475781561f7c3ab505b87a2111a7e3cfc70155416615d8fa28fbf218c3ef505780ee0b043aac05301561d54430873d00d200147d24fc9809202423eac0ab1f9205023acc0ab0eaa1d6443088510e7a1f540338007082d40be05587550eb22184428873d0faa40bc20b505586760eda829c1cf00ee414a3c8c31b0f21414e075831b1f79414626480bea09f00b4042504d819a12443974fd58912014c7ea504b80a61062824c0cd092e17a4397504781561d5443087e9096d411624b872ea087014c00380668ebf1d7c055503180a640c2820c049011d40fe0298161028140f62cb8f4ea0773fb43f6472f80a61cba81cc733083940de0f283c6a06b1d5405547418e822144819c7a305b940c6055875510c21cf40344fa59f4a094a80fd01f015540be0038068909721944258696a04b014c812502d86d60e5a815cfed0f4540a60b080cb204f014c036502580620192811c0531f814086029803300cd3ece2cb84b88f23014c7e888110f22094400780051f653f4602987450ed23f427e3cfc704ad407e3ad87c190761f027dbc01501563edc395479b90221e6a3e6c8510f9940760778ff48fb71f143ed4fe19fc202aa80dc75701553d3e05584b91e9e1d527f7cfef03d9406602980c30102019c80bcfed0e9909f61b5827ca02b138c2bd8556a02715ec63b501180f209f2807c50d087d1ee643287b8a01b1fcc3e287528ea31e6c4088750a01710942964f9989ba3e6239bc7370ff940267b6859aa00f1ae4373480b90ca202a42bc85910ad1d763ae80aaa00b201c40d88708fef21943fb500386a60f0a800c6c30b021c1a7ffc6131e953e7606c8f9c9ffb11e4049486790d2219c7c84fcb9f960eda7fdc0e11ff3128405f4fc381ae3f0a7fbc0af1f393fd602e81e3065a05427f9c0ab1f6e1e5a7f8c8510f193fbe3c08fed90a21d027f5c16103d93ef602a80ab1f92050a3cac0bb076d1ca613f87950e523ef27f4c7971f9e0b627f3c67505b91d2e431874a9fcb3cec40f4fad8ba21a5c7d6881e9fc7218c3cb4fc79f8e1e327ebc0571fad3f863aa88610e913f0e01f808e8f1328cc525822515711cce3ed80ab0e661d7a398c7890f221ca4398873d0fb23f0a7efc75901551cbe05587550eb21ca4397873d0faa3f0e7e180689fbb02ac20c87591fb721443ea4fd98f2220443ec4fd7840e094a7eac3d108313f4e0758fc49fa30194001813e85b70b6c0554fcf90c61e827e6c49d017d3f2e0ee83c89f8b3f14055476590a21d927e4c7651f8f21443ac4fc58eb63d7c09f42db8eba0b6c3d2c7310f493f0e00384188ec721843b14fc180ca3e7e0558f9f0e791dde41d87769f5f3ebc3c44fbf839a04fa7dec79f05ad3eee43087888eeb218c3ba47d190c21f427dcc0ab0eea3ede43187569f6b03440f680ab1f3e1dfa3b3c76710761e3a7d9c13f00ca3ec63b18faf90c21cf27d6c86910913eae0688fa09f531cc43c84fa781a607b27d2c79101561cc43ae4fa3840e09420d6c0f703593e8616b80ab0f3e3e7e43087549f3b0114047484581620eda39ac73510893cf679e86e49e8308fc60047b78d723d0239cc7390f6d086610b82190d593e6e1c18a309f3313fc7cbc7fd0dd21cde39b885c8e771cec4334f9580e609d27c9c1e70b353e4635c87069f1f21543d5c8650f553e3635a8f8c8e771cec42986e89f1b0bb41874f8b8d721ba27c4c21300513e1e2cd84db102e3e163fc84fe9f071b1438347b190d21ec27c0c7f710ca20527bfc1390641213642686968ff321643fc4f7d81fe03f4356476f8e6e1dba7bdc7f5101321a44044f798fea200643488009eef1b2c09c851c9eeb0b241484f738c6e15c4228847e90831c0c33d886710d221027b8c6e51edf16647b6c85710b2205a7b5c4db09f93da61d2837898071bd42b981ff03ba0f0a2d5c3df0b55300635a835b06192ffe077812697fb2ff45ff86110c2e300a5ffcc050c2630025fecbff17fa18545fd4f6785b21e24430879e8f7721843dd4f658e361bf27b1c0b3017607fa7b0c7d71ebf20ec3b34f5d85de0c327adc0b70051084e10882130d5913de07a84f68b3b15f42ce4f5981ba076c0bb81fe9eaf03bc0944f558aea12127a9c6450df93d4625a87d11e9f21843f445ab894611622d2c5ab0b4a1bf2123c49d08b108d6123823500513d3610a82909e971b9c2e88f4990aa208643288209e8f19142ba86fc9e8b1aac35181df03c20d127a1c6011e65134e25f84d3017d3d063738f3f8e0a3cf64298f3b90d2219a79cc6bd0dd13cde35f86e89e6b13a427580289e67085416382669e6315ec797c4e30aa9) (q (ReplayFast.packedGroup 6 0x452644889570956442c4c286b90a6225942c08f3910a63cec38186470ce625fc8a0c6330d071c8c341513b92e215662be8558a25f01dc03d84d909ce44ba448c4ab020645144b88891102a1fdc28283eb22812246081913b0b2e232c7c98891229213fc26d853b12c9452688589850d723e5a8a3c85d0dd1451603b807b1c9e450e26e8f859f0a20328a0d1411ee6252a8a0c3eb095e0fbc4bf897d0c76432a89fc723079144ee88589850d7244ec89ec8550dd144ee081807700ea1de489cc1c1119544de39186fca26b205440b87f710ae13fc34686e8a26716fc2de8028a263139c2b1512f8ab625c2896c6570e1544ae1c38910a25323b4893c3891195449611f830ca24711442b141239122048c488512180ee01ec2b6857312e2393c4ab511f851618aa88ec07b00ea15c44a5911308ce25fc2558688a237191c38551198b76176288bc28b06ed442e8858943074a232c88ac389070e23b4488828b05de0dda889c07b00ea443a888c3a50e1d443e2578466a21b4054884880ca2170e0c465510990ae1ba273ec7250df90db6173838d06d9393e26e855a9c43015c3ec8fdb1f523f7c00582528ad315c42b4439d86d60e7270ece1d039a393a70ece211c3a075473e4e2183a6073c0eb8e209c9f07440e78e4ea20f1d2c3e9510587a2440e20c906300d10e5e15b8396a20300cc87fc0cd00d143f62e08628a1f70adc3ae87c3072d43e6019841921ef418c03350f5807e0242879c0f720e943c62768562a16f077c07b81a4a16b074c18d813e9fd313b42b685629cc307640d247878c6a42da114c1a5035203fc2b14117852a08147f440158ec21e1c00a8229022d395673084971ca941de85a866e9cab10c472a4f2b8b9241da78ecf2b091a125c78e4f2b9e56122c78f50ef804a03cc07a842921db17dc2fe86aca1d73f5c1b590e7a1ce1e2a1f1c32906660f861f183e10d5943a63ed84169fe701e415e836b1fe5439e7f18280a1cb3ebc12950e3a032094a41bc837101a1552870c57b03dd437e7d782509fb33f6412a50dd85da0c3286dc48d1035436636b90d78e321c3a86ac02d08c6019c869d0170105434602580ef061605cc09350cf8c6e18ba866c6690e15432e2dd85d6a0d3017483450c9818600b403350c78aee1bf2862c3a3017d430e094813101e60c32860c66f0b8218ba85fc3cd082d42f632c80bea0f3078c02e9078a177094c0098418a1730cfc19b86aca16f16ec317422987da08a27eccfd9083942d62e0860aa16700b40d881c500c942c623180829bcf37842f48de685530aa437e447b81b611ec04850af8cf21d063a08068a15b1d048134f67856a179c33a8f6704a542ae28c8142a1530b4433750a78de60f22852c67905b9428e31785bb0b920922850c3d708513f3e15980791f9d427e1dd86fca13b084c124509b80d23ebc82c5099806201a284bc5e9212b0f3420c50938c720aaa848c0ef02a1423e2d88f4aa11b1344344508b898e1a227f4c2b31fd209fa844c6370df9421e01180f9061e09227dfc7631f7d42167f680669ffb036c7fe50839fda409a840c1c5035e058c01780648e5301e414a82050e5141fe07081fe87bb3ec40334227844e0e1c04043db87ba0f6c356507d83a2206a836c0671f623efa832c0cd056600c414a820504fe3f1c3cc505b877a1bf2829c8190b310d261a48152a09f3f1c3d1504d82c23efa825cfa90e8a01a2824c15b204d40fe7f187bc86931b7c1a1434186821a941a4503584ae40667ec84189f8f3fb4034406d80a601b2394c2b30e513ece03a90649f4b015c7d2486980ae3f1a432c07b2099218e15a90488e630164398427d80f209f2430c0cf096921662468fb290a30adc16e484f80f6416a426c2c120a5212603a9018908f071c836483f838e40fa41ec48b209520ee03a904e80d3014c034406b80a601aa033c05300cd065e03b819684a3015c128408580ea021213fc07904fd066603b8198833b01dc0ce441b80b2106a20cc0590831020603a8080888b01ec222441780b2105a20fc059083d107602c841c833701dc0cd425580ae095212cc05704b1095e02b8256828701540a1414180aa050209fc055027d110e03d8442810701d40414465895e1192140c0790501111e03d8446906f2164426482b90b220aa402c85910091ed642c87b49047216441147e590ca1f923cec8650f391de64328778802b214400a483190a220c23c3c8510f0d1d8642887609037218481a472790c21c9a3eec861106d1f1e43087dc8efb1f1c3be47718f8e1dc240cc81b1031201e40d88068ffb206c3fe47e790361f9a416c8471059209642388248e5b21a4396482990d220a23e2c7c5107d20d63e288348fe71f143f947cf8f8a1f3a408c811107920ce4088832901f20ec407478390761e0a395c8630e551f2e43187ca8f0b218c3c24697909e1a5a396c8490d2d005639680148e571cac00a47278e4e0052032c0cb00a6019283dc053038a03340b1802f035e019282cc05720b13efe07580551f7d176635885d886231ad41884f4380be3d0a133c05f04cd054602e815082af01740ab415980ba05620aac05d02a9054e02e81528baf1ac42eb45df8d62177a2edc6b10bb5177635885dc8a1f1acc287430f8d6a0c3a189c6b506250c3635a830c8ddf1abc377501d82e640727aec6b51eb9) (ReplayFast.packedGroup 6 0x479a90dc6db0a59486614f8084a42f216c375521584060942909c6490be53f5e47f88b9870e22e215dc2bb1fad48464339006913b0e1c44e520f86fe2512483c37f074a24f2460c8c1070e241a104c20b04121cb2906c5b90bb11e4616087908c1b245c1c388d08c13183435086089f8300b47e0520b801a107a904ced105323b82903c6b90e0548162288628a407080c8f3517f839a45fa900c56f0df9440e0098005220504de31d85d6826b04dc09a8fb6a20f441c04150f98da60d5c8cc4e23879a43e26fad02b05b135e60ae8d789afb35f40b081631bd935f66fa815f1c451d9e12c8767028535ce6be815d1ae536160b08e909aeb017402d8d7f1aea36128ffc36723f935d60ae8d74a3fb017c02d8274a3f7363c723815f1c1925f64be8f270bce3ca24bec5e90be23cb2409c97d102547e60308efea3ef1c1c829d05310e147d636691b8a3e705840b18deea3e30e941e3488190fa0dfc44051c7a38a471a8f7c06100be47b62dc860a9ef3136c8f58f791eed47ae0868970a0871d0c3eb9043082d47a631286270c090e5e0e48396a3cf0ad47d247318e62094a8f2c1df0a4e05fc0a951e38406478616182529f8f12d47e387eca3bf1f343f051dd8cca17043025055859a41528edc3d908b1476636c870c833b154c0ce51d780aa07543ae51d581b2023a8e9c3e70d5905be0b78152a3a301342868412a39f074c0a151cd8ae2112487851cb8f8a193a7a9c6b51ea513360fe84cd0b5947268e489e51332043454549e58212043c4f251c9937629240858b6ca38f21e4441810f10f947168e288a3021a22d28e2c10b021223ea8e1c05d017d470632e86d50e1546fe35d86e4a37b1b7c35651bb8d260c127c7c6d90756462a347c6170d1e20942e8868b0d261b9c7c783048d1f1eb442d83050d1e1b9a8abc1dd22ad46e61b39198a36f114424151b58b72175a8d9c6f50de6112c24051b18afa15528d7c3ff081a00a2835c01920d5210e02480969047208c42151ad8d9e46628d5c7ab060946a62d78f4aa34f08dc18950e5a1ca01a28d2c07304ed468e76b8ddb05323b928d0c8010a39467e0858970a33b1c7c36686eea33704e472351998e3e1bba8cbc1fb0791465631d86fca327191c38251918caa1a128c7c38d0f6d463626e84fe9eff1b2c7bf518b8e361c3a882c4912209462619087398e721b9a8c3c6bf0642461637487398e72217a8c1c7fd10ba3cda8c0c57d0aad086e10d821d0d5945fe07587d4a2fb01ec249881aa2f70b040eb8fde823f0d7408f8312a2f307841b981a4a2ef1b04382517583ba02fa8b9c20f0521219e4338852a2e313742ab516f8c2e17547a486e6a2db3ccc139516b88be11746d451698cfa459e39a885aa2cb3cdc8b1c8550fee13fa8b0c3d1092243de87b8416864b038406c8dae863b0c743478324a2bf154c221515d809604b28adc60104cd1d3e3bb874f010545662ca84b4a2af0b2405f51498c6e18aa89dc74300cd44be07380eb1b3144a6395873ea24300bc03347d580aa1f5288ec04f0051445638c870aa217170c36e86aca023191404582ac8f2f0acc16b879720213eb61598205052a09fa4c2c4990bca10624c1c1df01ee05624bfc39f05ea0dda4becf3b0e0525de2d885d092e3136c27f494389b6250a4b2c5b11f59255e40c88709287400427f87f910d9244638f83c891db0d74465c237061921de2b98e7c8e3b1c74377477989da1592098c0f1034904ae09880190255048e3bc88cb0246260c43b8389070e0e0c476891112860d7c88a82ef05160c3c18683a306fa012c11880f10052069c2e384570c5d252e357871f0df9224631986fc903b036c26b44698c761a22232c0db0125090e2be859a8247442c4c2812310aa3e2a091c1230c66202c121897722421c848944243824618cc1218891226d090e40587e52216261403b807b0dea090a091c80b0fca442c4c2807700f6048c37d86f5224225dc121d11d2275048e4bf880b0fca048c03d846912ee090c4ab912f0a1e0fac23284031295090e121897d0c2e202c3f2910b130a1ae403b807b1c9e444c37289711296217422888190a5e0fac7b984ab119616840de881d0ac514be3fb88210b9e1a4427e4469848625f43f2807b00ea14bc4a5853f12ae0fbc234452f848625f44bf861710162084091910b130a01dc03d914912ae44bc28783eb0a5e173c4b2869122ae448c4b851578b1615728a4c80b00ee01ec727897108a2455c1f59148a2af01ec40580771c9e25c47f4896522ab136c3fb84fca24f139c28742438246449c47688cb070e0e0c488894304860bbc18851538dbe14b28a8c6df0689453e3918684a29b08fc1895149898a3dca0a4c6df02920d12091d14912e2048c4bb81030ef2232c1c389110d6a1c9437e8573228a255a8a4c779024645244bb514b8e4a1ad437e51498ada1c94894512b85160df2894c6fd11231ad444847798c7244a2091c1030ef2048c4ab881d228a25c403d8075225621543f28467129644e62b89122a257442c7c58984903b45144b8910b130a136427684ff12ca1fdc2c0877d902a1662091c77d1196079c091477d8ef2040c03b807522721df440e85a0912344ac46547799122255c88589850d724524372885510ba20643bc914b11951de63bc810300ee01d42cb9138a2973e4c091c3870245))) (q (q (ReplayFast.packedGroup 6 0x41429c5c57b0b354e261f08428a70f011409653858c7604dc21b86889e7f3cfc374510d8d7a44329c1c4ef04694e0638d8710a6ff03ec0aa470d8daa1c329bec8051e614c8e40a886b26454dee1b19124a6f308fc2ed537789de1ab2991c6c30b024c8a9bac58125554dce271857b1eed4dc6134860aa35746ac435536f871645da9b6c85b105a17d29b5c6d522214da6086918c82930d540a4535b85c60c822add35b0ab53dbe7b786e8a30313748c053678482177a9b2c6c50e094d8e17186bf063d4d869a98376a6bf16047bc4bd18d721afc35d8bd0a6bb1b34888535b83223da259bc6bf0d7a2cda9acd359171e15ec5c153598b0215f45bb535789ae10fa9aac37926a70bec17e80289ed33da488853518482176a9a7c6d722214d3631186aca6971a8c888c71b22214d2635586a3076a0d123bec57b0efa3cc27e9c0551fa549461cf82f5069649441aa8152a68f162c9035169a2d2401a9a2c6490c2a19ea95ec64125794d0e2c08f3ca59f138c96753419f8610fa987c5811f252016402880ca4ff49fc38d930ea67f0ae47d0485f90be3cda747ced31d1e165c76a4c398afa30e299ec58b0afa3122983d30715b94cee1c48a50a6731acc31e8577226d4cde7e184849887162c62153358d520dda804d0090dd14cce1c28a268b7f16fc11785d8a6631b6c356532f85ea0ec41bb532d8ade139c02792af8096143a7c8d2af1f210f9e31d83e6a6571c8c34453299ede401a993c4dd09b630fa518c38714613dee1f78f7aa64b043427f53238e061a1c2cc5321870a28ba98fc385145944f6171884b22794c761f7852ea637092c30552f784ca4bda58cc38516314c6608589c2a62f1a6434d8604a62b14646d8531389a24502988cad307122902987c3a524b94bb641987d8904f4bb4413530d870e289a985c38914754c262c08702a60f0e24525530587122922414c82910a53ffe2d886bb1ffd4c0e36e8346a603158435652ff899616b2343c4ab0c8e1a1a97ec047012d474e1f291d2a5f70e145144a31870a28c297cc2f5073e0de297bc6dd24a14bd60238090a5e7184c8df52f181b60242977c2ab055a1a2411c84d501214bb63fe8504a5d709dc87a82aea5d344d42d043e787ce0f642eb52e7893a129434352e5a35e175a971c4f503461592970c38715154b7e1f78f6aa5bb1b6c30252db84760aaa92ed25d0e1d4b6604682aca5ab4b5496bc38706fe22ba96ac8a5070623da969c6d70d594b4679889fea59f162c2aa4c398b0230e2884c6b922114b361a98340a59703c4093477d90161df2964c2e306094b1e2778028a58b04347cc52c38e361c2a960c38314894afe3fe8826a5271854955929310d94af620291b4a577192430a87b6a5730d1495bc1df01ee069a95ac69509fd4ace30b867ca4ff1c6c93f52b190aa1baa93fc3a524fd4abe1c5819106f14ab61c38abaa287450c95252ab8d82192438152a9870e2afa708ce110cee382a604c57d0b023022953c10f021a2682952c4dd23614a8e01482fd254313c43564f7b89ba393c7bd84fc988b162c622529f8a5e215294ec57d24214a6e06a9046a533042c7cc4f979f2e14127b6cf6d0dd5219e43386e8a52f16042cd44c98992101c2425295882209142ee4e079c0e38443808e0ca527215c803529199b233443808cdca2ef19248bb528f83b202fa946c10d021e265a945c5e91e794a261aa8340a50f08ec2ef528584761762941c8550dc94a0611d82aea4ff1894388527d96a60e0c526527b81e204ba93cc37f131d49de6828d6b0b2e359a45ac387116949d69389273870e0dfc5355271969a0e0c523526fa4d649b61bf838714c949ae5208383168d49a61c583c696871ae435f8b429f8f033c7e34ff3839e3fca843c0ef210d484e3609212a087033c821505d81aa41728bdc05722f50e7615e839ca1df129c87752318c7248c290cc037243106760e8819ca36f15c48db50b1819242c2846c7212119422e31e908aa1ab032486a427d857a09f242cc0d310b1499e0688850a477122491d416f83b605ba82ac1e320a9479607b91e4a4cb18444bb515b859e456a8a6c35b2299211e02a88469077030c41d50f78e3643da8e0c717238111ee022847a9e9b0b1c7a65263808e0922930c17b1ec5497e2f88730a4b712bc2cc524fa4b6493a92ec6a506ed496e1c383850c72227a92cc387070a227a92bc10f10f5495639b8f38a4a718e431a88ea9ed31a947b4525185ea0d0a927c63911b647661c488a4a3731b3c8dc50f7875647623acc7590002003487b524d8d52182a925c5bb0c6a17628b3c67f22ce1baa924c2ef06f141ce14a90728e63440c3984bef8c2e18545f75247870e0e2457052458d8e1af43618c9093bb28444ee83ef13d121260168848a487080c1608250a1eb035c87a4171808203bc0b88128a483289c51883ef145148fe2738564a47b17140144f3d8d723cf4381523b879e1174221523986fa0eda91bc0f71fe948d61768126a4670834133523185160aaa7a7c2b701aa19e47a7401580760052917ce7d03fd47862f891e0a45b15dc287522b8d3a1a64296522989ba13f2911d22310b91cee39d8702a44f06f40f7522590ba0794911c8190b4148860ea91478a320502403c6bd0a36201c8a3521f8e960202842d0850f0148762f482b501a2388420f800d0026) (ReplayFast.packedGroup 6 0x4e443e8f390a8e214c47d88011eef136c28d4eef826a04f46ff8e8d0db223c447f86b70dd2214c3d88eef0d2a145c1914eef8d6e04f4460813511fe37fc36c88f10dd2217440c8853100221543fb805d00b63ddc43e8eef11f625c42cd810303ca506a777c13511fe1adc09e8dff0db223c4374885310023ddc2a3887c9d1b1b6447886d5121e23fc35b805d1d1a17c42f785e90dca215442983170a2e0c643964e8d8db23a344784ecd80c204e418d887d06ca3bba746c06100ba39648fc813906ca21f26ffc13d118204d447f806100ba246c2c08dff1cb23a3443e813923f20d4c4784e8d80be0184764805d1cb2219c77f831b06aa23c26ffc8c1026a23fc48d8581027a017c02e8dff1c6a3b2c47f8517123616043718e8d10fa04e4478873b0dba17944874e8d91fe246c2c08547251223ea6ffc06100be37f448786090c8e1cea6fec5f125153626433831b23423ce24c0c05d0636391a09ec13d11a347fc48b413d91a204d4a0991ff28321b6449a854f02b625a44ac86b700c2017c02e8d891c6204f44c08eb89b13136c030836527f625c43fa88010a3e0c6ca068eee9303018402d805f1b1206140c58dfd1d1a043c088806491a3504c8ff813512d2260428c854f06ca256402e801f002e2344097810f1bd9260609a941323fe25a446094190db224d44ac84db0d6e1b544c094151006146c40a8f79112a0b8c2cd81e5283e1fd4a0e93b90e361adc02f8dff030a1cb41e285eb0e123b32a0ec1e5112a017402d941ca83f07947bc889500ba016c4b8941d8206506a6c5d0211b15506e1b2818ea8332304a0991ff131204d46f9896912b2136c944854ea82f2054a0ac7f712e24fee08788d0a513018402d928910d621c43fb881909fa4fec2cc52898d6e018402f805d0e0e1c0c1c586470c124a2437048899132160444454138a8a04d44b491fd06a60d9449a8895027237ae44a88c1016a02b402e801f002e234409381ff03ce04246f5541180b6017c13980170042453c9ff863b049150361d2920e9be726242c0896889bf249c2c08936826b14c4368860d0dae1b6c36f86b7281a23c448d890f0dd2215442e853b0fee1dbc40c801f002e04b443e88c111f621d405a80ad00be07fc8e388a309fe14147c981e709be16142d0816702da37cc01980cf049e093409a540d8dbe5034a07c387114d503635b86e910aa1eac171805f00b614ec8e383052817087c13948c9870e2322a04c4ed0a59501e1a98274a80b018402f8eb92807146475f540185da3002460c05f00b609d41ad88c09cd30d948fe416b819e034c0b543179cd21c247288e67062e144c4254e4186ca3902894d12900d1461617191850645458e8b186e4a7ff18fc8a75155a2aa21529fed11f05164cd288fc639223d4fee1f584ab087d410e2459042a0bb0ae482e439d839e0e729fcc15d27f14a563229294a433031c90c51b78c6e46da0b7c0ef02dd04d602a81349f8b01547e250fb839243ea80cc5f1203247829fcc1c727bd4fde38c856d0b594fd638c83c8a7e7175c2df91aea7e30bcc18753cb83fa4d42224c4490ac54d461d783ad017d47be17c82f70dba47bc2dc93ab235e4d449e54f838afa3e0a9f7c65f2281024e06b8092a7db1aa43508344a78b1dd439f53778bfe1ab299ec6dd0c15318e026812c98174cf46058c62a48b13bc1f4510b8dbe4dda6c0d245278935f6176910a9af33aac6ed829b1dad35c66be8d811af235c2950c6db25414fae9e591bd89da46f29f4c1df02a54f9e02785d6a16300e485853e585de0c3a8d5c2e323554f8e0ef80f702a14f861ec802897d30dfc5f453df81ce050278ec4931e394f761f28458a7b70d1c1a181e302a54e0e35893d90d624f4c9c1517f8a3245fa9ecc2ed23790d261a4834097db1b749e586ac97cb2fb42c08be4a7af0d1c9eac0fb0d593bc67788f0aa7a71b7c95053d185e20bcc01453cb85ee4f2a7fec0491ff94f3e19486aca79b14a429186aca7970be40144f3f8d723cfa39dc6b90e7530fe34684fc9817160461f4c099812302a778cf0f0e023bc29c8c6df09e20be43564c118d560d0a605cc0b0b1630424fed39113fa162c4f853c9940a15ec4fd475980b21d629e3c14f22a503ce07980f50d592ef635c8bbc9fe7081c7f953c58d7631529dcc5ef0e5946ae8d58704a18b0e84862447188e21bf240fd3b9103d2f5635c86bf17a94f0e309861717454f0634c9110a77f2f443724c3d89ba136c61e53bd86b644fa9ddd3ad06194ee6271872ca76f0e9486c53b5965a08945d44f918d863e443814bbd8d861b145de53b38fbe1faa402c4e3100948f636d86ad200b170c91e45578b16155a200c4010a1d3e46802851c8aaf2154429880b1e763e442ab48678d72219a90bd2170ba14ec61a993aea65718f4263932aa75f1c8c1e15109a002442443651a1a342214a9d6c22d047a00a29d5c6dd04ca170c210860aa7533d2c9d3c21f18014e962208554a747403425a4809901245c29d0c7c70e91485e4129216a73f458c375539d870a2daa89ec6bf22794e6e26a9140900b1b2c09c88048d2f1b2c1718696900b20142ab53998156203c2c753978b62212a9cac3851651204e409859aa72715f42c08c3c961b15f458653918afa16044f7538f86c646729c6c1390d96138c2bd9015100b201428e50518976)) (q (ReplayFast.packedGroup 6 0x4f822f1c473103916de8aa8f8a8b3f17c42f38f008a3720843fb85d50606140a28ac1d901c23f3216cc0d505b212dc3f987a68a2700bc07481af019606649e2806689bf12441e88416843b0a4410e862882f3076c0bc81fe87a70754855434b8c7209362dd928482d716ec315413d8cae1a1205ac6570c5501462b7923e802f005c38d80b700a21c3c48388fe80a301443658017016e02d40b58139049a151447d813d0f661fdc8e28970849b05ac09c8715016e1c3c1c586cb05c60c843d987f723d6151445a40b5816a005c0b5c0b72222220205ac0510d96005c05b8139016a245c79c88530f6204f638d870f22220e2c47a82e7064102d600b80b7016a0dfc8888944816b014417180170e3604e405b918707161c3a028c017016e44447c7824d11e1005e46080171fae3ce442e8819016a246c2c0805110fa3e4c45140519e72214c79d90010b021cec162887510ba206440088550fee1af402f805b00a2056c2a388fb09b625c47b590090b32147428d813d038e034c2458fdf1f8a3fb46c48d8a816b005c7eb80b7016a05ac1e988c11e72214c79d84df0b024aac1a5873b1262191ca0844df86a624da1e9c8c106a6137c49b892f0e76191c1e9434b9e72214c79d86bd00c2017c02e858120021cec1c5864706960b844be8512863b032c423802f07b905ae05b80171fae02d4171831d06ca05aa289c06100be01747648e350bd6145c396416b802e23047eb85810e76191c79c88531e76018402e805b02d60f4c44792ab2822224a1e9c06100be18220b5cf3910a63cec80083930b021cec42e88190ede1ec435e8139064635fc72c8dfd09321cc40b581eb0b3d0c7605b80171fae02d418e836511310c7628988c0816b230479c88531e7621543fb80b5063a0f4c2a388990a2704e428940b5918202d402f801f0a2a24dc92885e28a2b3ce44298f3b00c2017c02e858120021cec77f8ebf0716191c6fe83410c1224ba18ec05f0b020c7480044e58b82447a00bc01712d202dc8cc801706ce25a200bc8d123fe139400b813902b637aa00bc01709ca02dc46091ff1be624d42f6805f00ba14541dc85b7069517b602e8d750bda37e40b08df08bdb057c0b18e26802f007c00b84e502b6049a28ac05d0a2a466c49a4515922e017c02e85f289cb02dc460805f00ba13942f681850d2a47fc48b8515126a17ce1a385b785ea483a28ac185020616dc4c48515128617cc18d94048d2b1394460854d1be517b627283650bd917ce26d86c300c2017c02e805b0a3a3e446bf8e351cb2200c24c85f101961fdc7118f6a8bdb1394460805d00b6063c0f2854d1be6245c28a85b78a8e256228ad4170b3513968ff8894863b260475f4209924e14ec43f413d81ce139428e41359c8e36146c740ed888218a205bc209016e0c7409e851501da1cec323805f027a1b8c10481350dc20184304451581da04f402f805d259a0e2c43343d5870a227218bc38511b9082605b820906fe0e1c4564209816a007c7b481a71ed203b405b88c1027a04d435b85b70ade15c42af86e910aa21743fb88190b3222d445c8017015a02444b88f6b021e22c4231845d1bc903b605b88c1027a04d41048317117203b436a88c881db1adc36c86e910aa145428c85ed01da17cc1ea869506fe24ea34ac6a3016a007c2b781a50ac90f561bf83d48be702d400f8f69034e16dc2b788b48b6f1a8c088d27f0ac503b63fb897101da043c4538873022109361bf891e8223044435b82e302b6018402d805106ca50146c6824d00d6212c39e85b70e4d03b607680e709fd17b636c88b9281e04e41c3887887ab24f42bd893e862f04d418b88c10b0202dc18ec38711ad082605b88c1027a04d4104831d0b020f5428983651111144e79c885d0ede144c08488d68bc70dfc4a3451382ce079c46b43d5863a04f44608f3910aa1fdc09a82090b0202dc02e801f002e0f4c2a3888911ae049c0848dec87a7256c4b8810f11ad0c7609a8317917202da104c0b7027a04d410486d9124e0b8c36a89630e361bfc35b806100ba1ba48c3885b10a60e2c41687b10e220c8c323824f063a17b418b85e31cb50c760eb8691062e125c1e984170fae1f041bf8398862f1adc35085f30c2618544b0938512cd082636c86d5016e230409e86b70af615fc18e892f12de0b8c79c918710a61ec4191820909b60c5c4aa42098582200428f82090e5a0f54871431d827a02dc35b831d0dd2214c3d888010a3e144c17183230bdb17bc89e45138db2503a18ec8c10af604f4371813500c2017434886950a260c7418b8e410a9d0c7638d86d90d6e1a844948f39230e216c1c5882d2702191c2f986130c2a25b49c28972862f1a8c05a801f0ade158c2b2927f034902de46081350d321a8c05b80ad00c2017447f8dff0e3638c42bd8903062e136c28a851311f615bc2b186fd0c66244c22888f909ae12bc72b4317826a23fc7188dff027a1c6c35b86e910aa216c429882d0f6217b418b86d911e21b5448786b70d420c8c18e869307161c4432385f50c261854485938512250c5e40086b70a3e1b6447886d5121e01742f885ef0bd20c5a2f6c6b70daa243c36c88f10dd2214c0308519027221f4746831906ca3b34384872d0bda3c0a746c13910fa0d94a024e319bfe1b64478813d026a23fc35b806100be01747468eef1c62) (ReplayFast.packedGroup 6 0x362633186d5258536161d283c29aff14bc9414d7d8b82109433192dc9af7198c3024d79808a025a6bac66321ed304611d86430bb12bf606e81fe95f71b5c3874af98daa198c3034af789da4f7257ac1cd038a07447134ae580a6015402c8d7a83e3165c0f84ab3923e409252cc617157126963599200931315f490349818d7a15ec7b8497d879e11148ef83f6812700fc0494973a6020df24b7c473008a11924b6c0f101ea1592420c6110c921b0442049678caa43f24b1c2cb1ff525863968a1e92b71a8c60849558bd2235a4a3c5e9058240d24a2c49924bd250e0618068913b0d4c44e493f8e364d44387493d8932080c1e6901892770c2c1e449378046049a10dc21b052108a60f08373045124be2a881a69253086c7ba491fa0560b5a48dc5e90e61244e1e8849108311e5e10282950f2d1ca66d18d9d0e523682487ca37070a293a485c0790566241e14a8fa092070acc16e47cf8f9e1d4a47cc9b9136a16044e148f581ee4fa2470c4a307be10a246ec5e723c61e4c41a861891af388420c88d1801a004c7d248c98936123c2cc48bf8c76453a0b5c63502d5194e24d86529173015402b832291631bcc15548ad8c7e0aaa44cc56d0ac9224e32585850e0505ce0b9888981de055243cc1e302ad21ce3fb91ea90cf07ec9fa48478d76423a411c63523691f061c38ad08da703346fa80688da30b3c9194363891212da188c311261a2b421a8c04f04910c461888b010e3e0c4458086d315f60d8c8ce8b0306a22b9437786cf0da22bf457b861115fe15242a6854515f2269457a85810272136c7c886470f3b18cc8a746d386c608fc18686a50d521bbc37985d886230c4457e861315f608fc925431186222bec30b86d315fd1c769e8802902320c3a369c8e1277a0d6c9d781dd0caa4e6c8a084c1017e0b342edc609086609d2280c10b0a090c461a88ae50d6a238411f85b90bb60fac20683ff08124f4457a831102063cdc42a87f70a02136426d86ad0db62bda1a8c79d16020d4436990dd1f1a012c38e8aff05da23849bd8afb0c222bf49d58265275a421c1a3479d85da0d3c3e0879d15f91f061a782ed11c21b741328347224a4eac186823d210e4eb238ec3510e391e76309912515f51c561cf93ae8c1f1ad46be45ed8c9218548c7455d8cf6208c2e7439190f21eda126c24d072215741ad8a47070a17b22aec55d0bdb18e4517455d870a291c7ae838114d50e4610f855d155e17b455891b9156a1ae41c88ab322de185c31c8637145e29ec1c28a4706b608f404b8ddb08c60a848b343918bda2ac48dc8ab50de6230431f8a2f0c1e0f0c1c5913f0722450432cc6471e7d17b637985ed0c662aca307c35b0e2917b62d886c10e5a18441c58f4b156a16361b383c28abb190c433439183ba130407080bf03fe0b347ca438f8dba170430342e18b1a02aa16ad2e70cb218a2169c1f504f30ea41e0424d849a214c79d827923720d9c38f8ab105a60b54559887922ed0b5638f88730d110b4e1698aaf043e1f02169c36723321a943508f4105a6176213cc27911122aba169ca4704764c8213cc847156a1ae412688531e76216c39a88551042230c45f85ed15660e3c5178385148e0d6c13c867b240e1c14959848d03ae0e2c16982d507821efc80d874b05c229ac8c78a592802195c10f8f9d0ba225dc8b785b515623e9485882651b910b8646093e51eba4924025822d01e2076401481a709e60a8e22b856284f32ad435c88470bda2acc5178385148e0b841ad824d10a61ec479d885b0e6a2154405879d1042230c323864b0c9a192455885c121fa18ac13c839114d64f947ae828f0096087c2e886910b6a1574383860f073e296418f832103aa3e9416a867f01920a8a307c35b1de5157622088c107161c04924819101e21574014845715450e461c08a2e85c31a4c17093a8871f17b45598847156a1ae412688530f623cec42d873510aa2084460829311260abc1559231051229ac1c787b722ee0dfc3238ab1148e170487e835b1196437418982e10d4a0bcc52c8045063e00a412583df0c1d0e3e46188bf071a0e3c1c88a5906a622643248ab1113b0994138489990a63cec42d87350cf6481c2f992b291270a4c35c88c3117e087c11b85d1148e16bc1bf8a6b0516447c4bf864714b219ec90387052566223e0eb83930be517b63918847156a1ae412688531e761a2434286470e0a0e2c2f68a2f070a291c1ad83c28bdb1c8c2f683c301c20d941a981ff14b207648c78a6b05160dea423cab511122abc30988469113446411d8867847e1a5638a8a2e849b093451788670d2a2acc4448ab5200e21d430b8ab1241a2aba444d1b906ce466455886a50d4230042ec8a47155e08943088eaa8d2b219c88c8aaf0e46093434486850d2a21cc55a86130caa2ac2439c367087a09da34aca2f200e2ad41b3869504ee3f0c6bc4867849a28bc4398ab111122ad497988669113087c51787c110cd2206396887987160f0a43ac615200d21ce8dc8f8b1569219e557823f0e2b0e14523424d849a2abc38a821f0f822ad480392f3108f185c5588ab3103b1c8c8c847c1918246e41b3871f15620f0c1e4838b03ba1cb455986890d0a0b447fd472da2ee3f94932471585563e2c55a8695a3720d9c87c8f3304e1195e1a68f8c8be703542468fa08bdb1c8c1e345eb809e)))) (q (q (q (ReplayFast.packedGroup 6 0x40c212bd3011b66070ca0d8d9f0586179ca0e8d9702c2366c0ec81dd1b3244bc6d88da700ee0c6c12b88690f1e033c7af8daf07a6507e2188daaa83b0b0c0e181db1b36032c870541b80a6070c55994171b2e077c0ed8d991b3601dc065917f90361e7c8bf5023a7ea36aa7d1c51908392ace7d181dd1b362acc0b08fd191ba35ba7d1c8dd1ade3f4403b8d9903b2366c0b08fa29fa335bc6d382c5038636941348da31b3a36c40668031093640c27d1c39b1b652ace46e8db1093607846cc8077038635bc065941720451d668268d9887373e8c6da8d6f0196369c0e180bb0172368c15b8ab3062a0e6c7e886ff0f4a0b74338866f0c0236ac3ac8db0956735bc6d382b701964a246ce803115660a546d08f431e6636ac2f08625220a36b27d1cd6f0196369c6d1867524ce1e8c9448fed204a36721cdc0cb1f460e6a3acc0cb0386146424b875928330adc6d1517f9fce368a811d17f204636aaa0bc2b91b45408e03b9023006650562168da8a82750543009412a82b1444013940d28274c546d554118c0250362538428a5db02a404e82b107a24bb42f082672466008c6ce803100d21cf43e884170a2250340f18158a5db0274882803127d1111624483cf0889497e6d483cd25d942ae6d186511b653fee00788dd84da3692007c00f0ecf10d46d5400f9b6210ec6d488dd1b3e36cc06e805b0bd20f3424b84190fb23f6c7d487ed05763684165800f1b2e076c8348ffb094a36bc6d68da304ab035433c8362801f367c6d985e9087636a41e68db1092e10643ec8fa9057636843eb8f5f11ba003c18d8da51b4e09bc0ee8d9d0ece368a007c255001e0f4a46ec43b1b66367c6da8e2725ba2372713d25f1b6523766ce90ab11b91d9e16580dd00b6258c6d78e27017d09660e9805506361d9c7ef8fbd1fe2003c12c47678012002c3b351e780f2081c8f3529b8cee4a6a0f9d0f303e5503e6cb833b1b4d503698a8d96a7ab03e49ea50f382b605840a88d968e8307540e881cb1b2e36646cd90f30e8235baa02c7d126323d0c7998dab27f7178420e503d891a40f29fac4311b5d4fa66d282691b394f7696e8d9ca7930da40d253c5830236929dccfaf04ad4c3615a8da2a23b12346d843db87b64472903cda5065e365a713c203056a122c06a84a51b6236b403d8e271b36072c3ee91e69c4f01ec24580591c4e1f647ed8fa91fbe09440ea81d1062a365c8798d989c4f0f4420c87dd8bd236ca3a0c0591b46035401880690e7a1f447dd87411b3e0ad4101930d04a236d418a84a51b6236b48be84df03aa07442888d97130636623a0cda301aa00c403487470fe61cf43e884870fba17843a08db5094a36c46d6807b09be144428c8d9702f6389c47a833b1b32369c0e792068fbb121c06a8fd51b5a12946da86770fba12e29d4c0dd064a35bc9cdc03127014e1624b8db0a703033c0344c8181aa32029bdc32f1b491f7624c883d083a1f742c18db0a5db1794855898525da1862990c1d91b354c661958da49f4b015c3af8fa50fc6004c22351e180264782986c0d5128b0b0c4a25301893636c28e5c6750bce0ad4973800b04a6472c3c952e7856a015c3ae88110c9d43862f390e521c14b761378da4a54f3664945c1d11b614396000800b21c941768138d6e8fbb0f346d48007001a122c06a82b9087640c46b74651a0ba179415c867701aa122c3d1879f0f4e3f6c3ee87f3083a194425c85811b611d066d182b901aa25146cf8741251309a46d247419b460ae433b80d51b3a00c43a05283a506366c7f780f71b32073c942c3b91b4d4a0e0e28d9925030d949f1525f8cea368a928c30d1f1a012c0944bf5957e0e0c5fa524d8c661a22904c723241148fe29285210d59483e91982769e6f3cdc5e54feb81963faa4f6d19b13d9483629586aca41318cc2188688934f269c9048a29021a2882904c10902162b4a4d3c9a71316043c4d15207856e40c2900c3cd130947e66b68d5d0be234828f1c04f08253a3602486b10d660f64746436388ba0d8a870c2c30ea9348e0e68f5f0eee1e0c0a090e10331346e68d85e70bd2357a68dcd230bca346a8efc1851945403680684b6a38b004420b499b93362a340868a4aa3374a9c98c8a50a3231aa431192389f0b087c918455589ba3e142aa518781fa069271ac6331c6945de21585d6a2df099413a5167895e16828aac643250144960169063128543de35286a90c0937569048dd4a1c709b430550dd8d4a4932855cd9d0b9a36a26bdc6d50b8235ea847c6410bad40d62798562a05740ac1439360a05700a40d19354a03316ec012828b05fa447c3c3837d094a068c22c4a0d8d5e1acc35a8ba9141a30ca7a4cf4924c9400637886f70d113f963098a169f434f0c5cd861517393e5607381d502813dc606780cd1a693da641085d49ea3191c88f4f4181aa0b5a423c303108d3bfe145897e9ddf093455b4ecd856a094a764d06300d53aae2458f5109bd3a3623a841288f311e47e44e5b819e408272cc45f1f8d390635886af0d6630a271ac65b0d0938c630a8a10985f2a440868a4e985330a46198611185d389e0a8802304cd37fe35886b31bfe185430b8c249bff1ac43598dfd984e184c6164df9958618445634df389aa1a22506c10d143527f64fe93c9141937c62e0862a9bd70d6c9d74de583b23da26c5c0f30051) (ReplayFast.packedGroup 6 0x36b4249855301561d7c40787e30b2614442c8c5c1088e50341e88daa8ad71c2419f9238897f164455980f701f621343808daf093a15ac25f8d6f019a368a25fcd99109a36bc24e8dad1b62154c24f8db50c123fec6cd8d9f109a36bc24f8dab0be22a9c0f484bf18bd16462958da70b22369419692828b23121c5598d9f00ae03dc6cc80770ece1d747ef875f1f523f6c3f185911b6a213c2518dab0be247842438418909f03dc6cc8ab3109e367a7d2c19d1b61213e6d6848700ee1d9c02b875f0fc6213c2a98db0909f121c22383d1079e50546d54591890e129c2528dab1b6236b42a9884e8a57164438080f71b32073c5598d9f00ee03ec07c8767196614ac2f090ed1b5620e46d086251b6236b424b85531f4920e63b3820721d514ae2c8870101ee366403b8767039e2acc6cf8057004a03e407d90390ebe1f8c41c877701ca32cc6d88ff31b5a154c0ce836b1b42188c356844707a236ac295940c9fe7366402b86251fe6368281cccb31b62125c2498dab1b5a408ea068621241920e62c8870101ee36640e78ab31b3e015c03b8767015636c4246849720451c0600f800f0182213405f84a11b5d164607b8d99039e2acc6cf876701ca007c0078db52072030442680bf1b5e127c6d58db10be21c042c888390ca516464268daf1b6212746d68553013e1ddc40781990b2216540f492611b3540e66da80f71b3201dc3b381cf1566367c02b93010eba20446d89039207b179c6d950398e021d9c3294ab3a6f62aca7b0c03120612ace07d80f9004632cc1338ab31b56180e2fd86030d592ace65980fb01f2008c13384331b6a178407b8d990ece2acc81c928b1ec140e624c884d1b5e12746d68db107a2154c20c87d31f631f7c2234f61996610cc46e8d6f1b6a12642f080770e5d2ace65980fb01f2008c13384331b6a007c00780bf156635bc85580df1b5d2ace00f800f017e030465980fb01f2008c13384331b6a12642f080f71b3201dc3b3928b0e5d1d9e0118cb305624384a0b8db51566099c3b38d9701f203ec21947678562007c00794171b6a008c8708ab304ce199405f85e10ece36ac05480e51ec23e8c0388d6f1f6204e40b0841d1b4a366c3ed82690e8e4ea46ce4fb1a44236c27d1c3d31b613d86158802321c22acc13385e10ece36ac054876b0fb63e8c6d84ab3a1c2368c15b941a8ecf43843b3941b05f243840128cb3058a0af46da8da10c02188c9e9940c928f007c06f90668ecf4384011915b282e36d22fcc1431ec2137a219c5f926ed0f7638586a10c5109661dc8d9a84af075c941832d1b4d093e0e5903c801f10cc6d7911d001e35bc12c8766801f003c6cd84331b5e213412b8d9f049e01dc00080091b32077c0f08d971b4e05841ee90b4849f003c6cd84331b5e213412782571b3e070c3aa8db10582369c0f181e1209e365c6cc912f204e1d0c0d98d22801f10cc6d7884d049e095c6cf81c3001e07640ee8d6f1b32415c6d3484d819e034c559424f84b236ac1278759886a35ba127c84d04ae367c160824f1b4e413c7d88758909b09646d582571b3e070c2168db31b520b0c0198db520620e6e03c807b0736368212cc2571b3e09646cb81e31b4e0b042198daf03b6366c069884d1ade122c39885f11b6a10cc6d782591b2e076c6cd80d30916077c6cc80770386095c6cf805703c6369c160881b0fd236c42cb884d1ade12d422d903d0ce202ac40780bb0172178433786ff0b2215442a98dad2062476c0198da8909b10cc6d7848b04b2365c0ef8d9900ee070c12b8d9f00ae076c6cd80d303c6369c1608fdf1fb6213212cd31504b1213621d8db3212e36a212cc4331b5e21346cd80d30916095c6cf8057038609646d381e11b3201dc4a3903904ae43869868d9e928f095c3ee8d9e84b310cc6d7884d1b36122c06982571b3e0b043ee8258909b10cc6d7848b04ae367c00781d903ba35bc6cc8db11b4e033c28c884c8867368c6d989471ade3fec6cd82571b3e070c15a80d1086636ac2f4938511ad3f6618d9242928f36cc12b8d9f0f1e43840658d9b03b6365c6d881dd1b4e507c18d85e90a32251c0098fd8a1c31e3c12b8d9f038610c46d585e911ae0b046d3904f228e3ec67d89026a09f07740f18d9b02c2365a161c2c321c141162e086250c0d1e3e6d88497283d0e6e3128dac84af070c12b8d9b1ff607640ee8d6f1b3236c46d380771b4a09a46d18d9d019a0adc018878f0735095e12b8fd0873736bc2188dab092e40c212bc39b02c2365c6d2832f04d2367401881df1b3201dc6d181e31b4e0adc6d882571b6a032c0e1904f20e636847998f430bc241146d5439b9b460e6c836c0d1019a2ace6cd8ffb1add0e6ea0e81c31b4a09b41348d6f1b66367402993210e8a36c43d294131b4e0adc8be8dad0736365c0ed8d9b20e63f9c6d086251b690e6e6d2826d2826369c15b8d6f26421d143d28db31b6241b41348d9d283a1d8c559839b1b6a366c0ec912f05ae488414a8dab1e863682a09d41d0ec641b40e181e303c2451c6cb912f1b562acc0a08db52826456a8a3c1c303c607846cb912f228e36c2a0ec73d26423f427f3c2b91fcd4c860368da2a0db4a246ce8da311ba35bc0188315019a019c39e87630eb236941978db31b2e41b41cd93211b311d660ee81e303c2366c3ac8d96a8374c646d3478f891a)) (q (ReplayFast.packedGroup 6 0x368c8368db30cea4a2408b8d9c8007017c00780031b5e3f346d6836304ae36aa1b1c0031b5e017c007906684af36c40018daf00be36cc6d1817d1ade003c05f84a11b6a179415c8865042b095c6d2400380be368c0be8d6f001e36cc05f8363073636ac3288db5042a12941338db11b5a0c541cb92070a3217e426f80030fb61d1c9c0436382fa35bc6d98da320da003400784a71b56180425184271b6a36c46d6826504be056424f8362894f368c32886651b69095e12b849f83aa365a21cc6451cf90b0e8798d9a82fb368c96e84a71b6a016c0be8daf01be003c21c849f017e36741618db30cea0ac48368ffb1b36179c10182531ece3fc414a87a31b42499c1648da6894f016c0be8daf01be003c21c849f017e41b416592dd0e510ce619c81a4887305f46d780df1ff6366c02d800f1b56129c21c8db5094202fc16782cb05a2367c6d08da705763fc43d1907327b910e66d5817d1b5e36cc33a92dd0872497a253c0df1b66016c00785e90bca367c6da82cf1ff105f61618db30cf23fec6cd84a71b2e05f43d387f310b236c20becffb1b3600349338da71b4a05f47fa452b856a122c2f48c810fda3f6c7f890ba894f0ad48368db31ff6366c0e384351b56122c4aa43d38916425210acdb5094a36b46d8807b00b22134243820d042a36746d082b3120e02f400783970e810e6e6d1867920da0e6c10682151b3a045c6d0439b894636b46d884a71b6a41b40068267072e0d8c7e8439783aa075ca07436380a601ec15c8487253640c48b5802b07ae3d6a19cc369072d085e0608068829b085c19c8266803f06040a981510a4614a49e7400d803e36ac9c28db106c6007c6d580e5029a365c1e9876b0fb6075428c87671b46105c836800d1f790d8e1cd8d9f029a365c0ea801f1b5614643b383151b463694836826d04d235bc6ce803100d21d1c1b190310fb61784905439b9b4605346cb81d5003e36ac28c839b1ade3fec6cd921d1b650e6e836814d1b2e075400f8dab0a321d9c0a185f11b6a0e6c0a68d970ece07546d2801f1b56146407287d51f7a058418d92851b35050e71088d1083d05063d290a51b65007e0a68d9700aa1d9c6598141033a050c6cf86011b6a36cc2958d9900ee07348bf81410286367c131801f001e030442680bf093e36ba295c0fd01fe180a0a1c143029a365c18d852b1b4e36940e382588a57368c2958d6f033a05042f0876720da43943aa452b828605346cb852b0586003c0a0819d029a365c7fd8d9b038e15ac4a38daf109a17846598da504de368c6ce8db32406472c03b8db51b3217f42fb8f7c8ad7178413182c91b46367c6d0906d23cd14ae6d3831b058723746cf419d886244746d74141a7ea36c4426814d1b2e07542468759004a0b0c2148511029a365c3b380e50a5605040ce87d48a57050c18a814d1b2e05842168da51b3636a401983631b3e0c6c94243638ece3ccc6d0807920610b0e0a18315029a365c01180bd090e127c25382671b6236bc6da8d9f03aa213421a82c31add050e0a68d9700aa1d9c0a184870946127c2538db11b5a36bc6da81d500f621343af87f3085a36a46d9867306c5050e0a18f5f0e8610d46b78da3085a44046d444bfa1fe00141284143829a365c0a181d51b61050e2958da7029a365c3b380e5004a050c2888435085235bc2f0842d086236946d48daf1b6600cc426911d1b4612fc33c8d9f206218041959141126514ae0a68d970ece039401281d3239e144421485e1086a35bc21684311b5236bc6d9911d0066213425f8da31b3e19e430090312282099449944bfa1ca21a20cecf5f000244ea0cac31b04a105363b380e5004a32cc07b80f901f6366403b814d032a12fc6da82d105960b3c6d18da71b42367c836836b00ae14ac2b58dab1b62408c6d6819d09263ee22b5c14d097e36d41678d9f0ad60b2c6d082070ece1f74129456b829a12fc6da82cf1b3e03dc6cc82d11b4e0b2c6d0836b040e1d9c873452b829a12fc6da82cf1b3e0b2c6d082d11b4e03dc6cc85e1107112fe6d184bf1ade014c07b8d9920da065403b876726021d743d2906d1fce36ca25fc0f71b32053425f8d9f059a369c1638da106d641b43cb826b1b3912fe836819501ee366403b8db1093612fc6b7903d20da480c9ee44bf832a0b0e1618db2832b03dc953414d81ee3664945801f001e12fc05f81951b360c940a68db51b4619dc24780c11566367c07b8d9900ee14ac9734195829a36d498081948a5705346da8ab3207a367a0cac0f71b3207145598d9f029a36d481e8ab31b3e015c07b8d9900ee1d9c00f800f097e02fc060875d102205346da8e270c9d053600f800f097e02fc060852b1b4e2acc6cf805701ee366403b80fb01f21d9c0128cb30b2615ac6d687010fc640e435686232322368418a814d040e41643c58ff11fc61f7c7ef8281032a16423f1c593097e1c0433786711966003c07b80f901f614ac6d3856b1b5a007c05f80c11b321d9c072833f076e0da46d182dd0f421dd47d247019966003c07b80f901f614ac6d3856b1b5a178487687011b5515ae31086250ad61ab2380c01f001e12fc05f80c11566367c07b8d990ece124446b81c51b363fec3988d6e8b27007c00784bf017e03042958da71566367c02b80f71b3201dc07d80f90ece009465986ff0e121ab46d881d10c42) (ReplayFast.packedGroup 6 0x19a49614b018cc643f431886391e990bfe07c82fe956713442a749e789424ebc89f80e1028104de2028136933718bc3148955859619ba128c64904a1252e1ac834f0255251e7458e2f02c2361a499c2cd04cd15762d885f0837b202c40a81bd0b350eae1d5855c920f0bb49c148dd8dae4b0a46bc1f90791177e31a85de91a30e3457848698fc628da432c71b1b09218e173884a909f13b489c484d891612da3e7c03907ea1f3c041483f8b5e1a2c8c9862a833301640cc421984ca17fc219821905fd20e65d4837f17ed204e8e8843e8a27058c289481189ce448a0bec5bb032a19042ef91b7008e0a940be466d8daa19b438547e387120e0c578430b861645723eec99b0fba042c08789bc8fbb279c0848b6e8fab036404a47c386ba0c3220fc4970a32107a3ddc0dd22ad1e5e249915e8f2703d496347918c72252a3c7c63f13491d9e02292f086c703c41b1476581b21d6602280908eab0e1c5c1474f8afa204a3a0cc0b18fd1cce31b920488731a6421c47318b920652394c6170f6d066690084990e65031601c80c503621d3c0cc4701895e19ea32dc8210f5646ec2e84651a7e616fc89991af26cd193e32a84e48bf31c8c31f86888bef196c85e45f187de173a2eed4010096195a212c4250b27099430445918c7e42322b5c237280115761a683c28aaf009400e8126897f12fc085810d149912fe547810916e1129e24f8a8702122da224fc10b021a2912213cb2d163e12bc580402b8056374c6e382951b9d106e563810917510e6e37983c286c707640d343398af63162198cc3b0b02317a192cc61272631b2161c725078509660ec8afc84af1a8c355834484a7171c88542518c2216c42ae42178c86177210ac4e30aad07ce31c8628833b18e4145862e832b1144867417d811e036c7b94143891a075c40d414185a245d208bc0f1034d02b670d81b11b7100ae0158ecf05363a92015c29f05323a8a009c0d321b5003e33784a50c5d00362398094801718dc87e40038016000ca0c8da68007000c18a80ad1b3e05f46b7800b1b460ae4159800f1b6a36846d58f3325da17fc8f48dac8007004c6cb817d1ade00ac6cd81610016000c060800d1b460acc15b8da11b4e409c8bc873d1f7e3662056d30d001500ae0058da3056e369c1598da1057236d415a8d9f0152004c6cb800f1b5600ac39e9315280900ae0018da300160ad46cf93a927d1003e00582b71b4e0acc6d082b91b6a0ad46cf93191e85002e001800b001e4474192400f801605f4001878f01c5002e005817d1ade004c6cb800f1b4a058412c400f8016004c6cb8003018205f46b78da3001e1d0c3a2802b0f061e946cd82d7038e0e247f5402b87723692007c003018205f482e400b9b46000c060817d1ade014c0098d971b4e074c0058fdf1fe2206c39e800f1b3e0c6c25f400f822e004c6cb8da703a605f46b7805300060304005881b0e7a003c6d48141005600c46ce820d000602c4056817d1ade003413385e100524f841eb8dad10ca36aa0a0c0131b2e369c0e9817d1ade014c00180c10016206c39e819c801f05f46b78033001d002e08b8da70026365c00180ad001a01e403d8001001636846d681411b3a083c2f58da9001e1cf47dd81952512367a007c003018205f46b7800d001e0e5c0338325058505060018da7022e05046cd832502fa35bc00080c1215e36ca0a0c17d1ade01dc6cc80090026365c0e98003018200340078161204a1cf43a181a50f761d8c3c183691b6220fc0f985810731045e6d381171b3e050c0a08da90012000418a80131b2e067439e8763085a3e8c6d5419d82fa35bc10b80028283368c0a180771b32002418a80131b2e074c001817d1ade00340078141064a366c0b0813f0ed21f0c19c4141800603040ce81410e8906760be83971add050e18a80131b2e074c00180c102fa35bc029881b1fbe1cf43b2819d02860e5c6d4419d8026365c00180c102fa35bc029800d001e0c946cd8da3209a43ec9e48d988287004c6cb81d302fa35bc00180c1015a00346598da5064e0cc40a18f611b39050e10683da822f004c6cb8da703a6000c060817d1ade1e4418a80131b2e369c0e98003018205f46b781611b360c946d181431b5210b46d581170002002c86f90fe828700cc1cb90310e7a002c7dd82508027067410a8da304ae367c15a819d0a22050c39e87d11f761f7412980130835050e0be8d6f00060304006800f028641240a841439b46095c6cf819d0a220c546d882b502fa35bc00184970286072c6cd8325270212fc00390e90f25050e00180c10285095e006800f278a4dec0a842158a4e36aa0cec00d001e4f140a94003800608546d84003873636840ce82571b5601846d180031b3e0ad40be8d6f20da014c00783631fbe01ec6d684a3017e0b2c6da84270bc24392213c0031b3e40f4091439b833a368c0018d9f056a05f46b7906d00a601e47ef836382fa35bc1b18daf1fda0e5c6d48257085a36aa1cbc03327010d8e12b941e833b095c0ce8daa84af0d8c053825686c7000c6cf87dd1b460ad40be8d6f20da1cc2163c17b02a5050e3ee814284af368c0018d9f056a05f46b7906d04ae17849c2873084af368c0018d9f02fa35bc6d985e90246218c6d8411780a6206c7ef9031205e1cf47f88005204e04e4128400380060b1c6d082cf1b6a))) (q (q (ReplayFast.packedGroup 6 0x4d52451c017235d225600b9156846b005c11a40bf802e02fa269c01709a500a600b80289107005c79a487f85de23b243ec32d10f120263228f648feb185c42141bd8d2217c20d9c57b037a46347c387f5036620220dec1b7037a45c242bc0f91fe9210e98e92b08b5735ec57c85ab1601177e14593350339051e04b8843008e177a080c2fd028e040240bd1390d4e08a62b88451032a08a42b342a3802e13cc15180288ea315b435386a10ac6188488a468f8d5a1a3600b8f2a8c1b046413e45738cc6139213ec017277508262b89088827b18cc09e4205a2221a8c2b68110816f18e437e406186e606a201bc03705360814040875104f9017e9ea8152802f47fc00b405b879a0fd2010c72503f60f1200bce6900be016c13a805f00b609cc1a9821f0042005c49a405d8d6615cc31c8e7c802f22547e2891700c2017483e8959021a4b243d787fd231a25d410480b72812005a104c53723d625a2010c3531f8a008483e82090e4a169c29b89270dd2214c3d8860d11f62534441892305c649a47bf460d8a6e249c7e2907d0dd221543fb91c712e23f5a104d07d06a612ac46080b7002e082445a88fa84131444030805d0c1a168429684d9238e4594104460d902a205c3fb88570dd21a3435f88f110fe4c9449140219f8a008227ec6370aea452a18bc72308d10086306806100b600848fe835311e21afc37488550fee0d9483e887d11f60c5c05b854f09fa0fac21f44fd80c2017427e84d90a590c5e83e853711f623fc8cf88a280431834010831687ab1cd42f9867a862f017c02d9407062e017c02d907d124609d402f805b06ca21fc08682730bf2087c11d89310d1e24b218bd1fd06a60c5a010c60d070e017c02d802104e608ec1ea40218d7e1ba442a882100c2016c4628021119a185c21f805f00b60faca0585d4a0fb151c83e460d9f8a1832010c06100b6008421f90910bf20d427e2c05f00b60d6c13a48a78dea0f220f4c1e91f89082645381e7041142be31c862aa157042c41350a58ade449a84bc48b082d42562a88458a123017c02d8272a11f026c033470d8e321c32843c1cb03dd41f6298853f002d41b62d8936ca0cf10246e9505d8e664166353913895b728c49828adaa0af28d41c38ade86eb1ab41ba821a924f1af435f892691af0d9446b504f95d60e24536504d880a423a54bcaa3152e162c55b4e29a1ea3f0c2ba901e970b4d647148b84a0931bc41e44fdda5860eda6e1c07500f6370a7e9c0771fa53d167a2860f022d1dd615c8774977f1af45df4e6b9e6a143a3dec42121ed1dd602c84991fb90e760e7839d06d61ef43ba819a8c1f1ab4279c4f509e600a21f2c3e50c1d2bd609981c715ea0754735504186ba0f0281ed21f0fa540e62478677097140d60ce84a5223d085e2dd8216a04b0e0c1bf8a4ea0470e1c5ce45c98c721724144862a9ff73ccc3154ff9851641c2630c15f18c104060d184f502013fce03b907c86e307841b891869beb03346fa91009c532e642c58b789887310c63b4d8b8d66431a596c1cb03aa38a2595c05b0082362a3bcc19f0ef12c965928b2d16621cb45954feb897e267408789be9fcf0e1c51547e38fc629cc1c08a369fa3123c94d4c939922324c3088c8a9f832cac59686111649388e24c8e229f7f00bc065816300cd3ef603c82b31fbd3ee638d91f0827b1c5c09e4fa5851605aa413c3ef104e17c27d1c481208211fa10bc23b042d3e4e25291da8d831b042be87069f1312bc33f4f7d880a374a7b6c66321f930be252845893db466c4f68a9302122dd25f1c66721f9278e5ab8a75021e2f8a115c22b047200a2253c4a713c6043c4db4b47968e3db44d74b478212042c5a34b739efa30bc085810916e53df64f5899f021e270220dc41b14353dce35482f925c93db67b68a65021a263a7b6c10f021227225a9cbdf14e2043c5a94f6785820af47584f6189da1de436b870f25a607848c34f5ba4fa0dfc1c38a709e870e1c1c18b489d9f2d241c18a42977f1afc35c8bbe9d4b2ef43658bd68243302c637411b823604840144b018b822c0263fc0e118fd144e0e285129d471b0c984444d889a40d216ac63305a9111622e84449adf19146b7478f8e461e3a21cc57508711eee02d87ba9c83122c85f42c783b60b1a200c577080111262b6844895f3170457c4dff9bfe39024a1c02d1285178e24e85e2816b18cc05a42d386aa0b4a266c6e30999389e31f82ae899315d4264466d8e3219b2710c56f2261374e31a90ca92cf18cc4b341ad83be06b223cc0db08f1371e17c93d69b6b03348824db38032421a6c0c6b527b1133635c8d8089931c942664089811213226d8d20f04e936be06c8fc89b5b03640484dab80963e221b7c49308ba165c91d93b310c1094e02e820f01de012c0148f7503c60dbc848825302a536a62ba8641098a101423f45cf8b62184c2e74d7f87de35fa6d3cf6d1f25369694f86ea9b471cd43804da18b0247da3dac7b5063d367e38d911b0e013676322837525b24d4a6cdc7230c7637ca4f3d3ff13ce17e26ccc6b12329173e2e78f6a9b2f40540d9938a9b0b46843724d6f880a4a1a659c10b22c531fe25081408b9f4afc2e74c6d821649544b847218e4215d497f46438c864b6a630c07500a6030c7e040fd85ea03f473043498692054262fc1cb0392484262cc93f1877) (ReplayFast.packedGroup 6 0x3ac6914fd185723f42408c5711021004e0e5801283e3072c0f8519391124fc40aa51918c8a022c157436186c247042ed4b2183fe03740708b2104e9461e09288c5062545f62d786a9274e1742871d0e3087d1c761b088ed0e3909f61ad86ab09d613a413e516d847609da57fca8107122bfa827ca8f07122c227cdd04f07023e6a7f2c41526352bbe5778a71070228d2577c38307122bba38ec71d004609f27e6c71b0dae3f323e1c23f11461f0a628cc890c26323a336c7190cd9228e35482f105e6228c9bc466d86b619b2625cc4b0c2631426e3cfe5142119b636a866d1b8d18361b0860d27c9047e11e811e94b345f430a8a58a26b079c89a916698f343d48b64c7398e6184c63c517fa30614128becac10c262aea891c6170ad1288e8918a22979b0d3c5e48613179910962128abaa2eb1b548888f5a96472c8c9e1517183ce168257dc71b12462bea8b5c1e725d1459630b8f5aa2bf0ad43694c43a31a25c46204c399872310a8aec1a10acd198626086612281446e30989f2988b10b42964331866215f462250eb91c24d02576d0eb14660e0c57650eb87120e04537465f84ee09d491982cf059a43aa205c40b07fa23b22edc723275e0f240ee83b70cbe098c2ed93ee815b02b40b345d38d22174a594cb290f7e446c344515b870e4bea8a3c365234944ee1c48acc93170e144c55133870a288a891c3852615133e26782aaa2330e1c1bf8a6ea1b3036415649a993520e244ce505781b64bd258dc3891ddd2abe557838916352b3e09580028993436426489228ad3415c89d9132833f13cc0cf8568944b28941c0838306fe2882512d119159e0e1c512511987120e1451e4dc7a316245c1e4416b82d61e1c334845895bf03cc0944481811612021ebc277065609ca1a7c34f249608fc2dd8c111b8e2b7c30a83d7260d2b7e1a7924b047e16ec60891231b8e44cc56f43d787ae0d3a6e3d1470c2a0d3c1c283870b76304451983d78c6a16ec6e986b10dba09948f683d722320d4c6e35157821a44ba8a3c34f0b763044891913b86020e1482b513387122932898c241045e00a288cd1190b7e0904014512f8dd221543fb87ab256a0c12896c3a70681449e05880bd09ad448e49f834ea23b01cc1ac8276a1d31ac42dd9390927f0d4c18b90e9275d23ee451893f0bad133e97a82ac846b08d42de88fa897b133c25e80be95332a641c38b7a94db0e1c53650fb8ada1bf262ec39f27610d3e1a78c5d21f61c8c92683530e46446e62c83c8a1f74ec41a74c5d869e43ec87491409887310c62e510b82de0d0287dc35321d60d3a879c4370a1d43ae391839b0d09087610e862c865b0cb41a350e987520e9c865414b8296470a873c16d13f9439635984e70d59436e2c08f6e929b1acc441894ca197130426a80be96432c848a043b38ac61be435643b187620ecc05f4b21a00210ca196c2ed065a054c077830e824b04945904c6d94ce162c53445fb8d4e17ec2964bf18d7215f47b74b298df61bd43424ab981e206aa1a7c34f0c2e184c55c8bf1070e2ca25f8c34f0c26185c55c8ac096534f0c2b5838916512c8e1c38ac095734eac132834f0c2e1b741a983e121b63d6a1e2c2f5073e4ae497c434f869e14dc55c8c4b078a0d3c5088abb18da14fc6134b21823a00a21e2cab9069e1c941aa81fb078a2fc255cc61516462ae41c38b9b0ad62c821e2c39f0789408e1c38ba096470d4c36e82652756436c1f083b5a1ca0ed232cc383169d0ed6524837f14d90d3e86583b518e61854638834f218d0f861cf835325ed0ed61da8abb07c215ac212c38916450f861da9022869f0d3c1f043b5a196439c30a8ab906a64bdc1c583b5157e442454c86590849439e865861521ce0d3c2b583e116430e2459050e7a19618541cf835325ee0e1c5cd43e19eba08f42b586b505ea1b7413283471b6609f44ba83e126792fbe1c18beea1cb0e0c1c38b4ea1b70bb432b90db01de0d1a870cdc727b5437e2c0873aa1b72314a0050cba1b62fc48658adb2802195c35a86dd0b824eac07988c4a1b72fc430a856b21b62e6c1c38ab8a1b70d4c2e0826522de10d499e4bf197e20e0c55d50cb8c2a2fbc1c18ab8a047408c55d50c7955e0e1c5c8496986b64f941778c01045a08f435a85c10f264cc2277c4ef12d143160fe83c8a17b03c409450bb83ce459a493c8f1124d42d61b2907c911f223c33d50919bd64ef4422c1dd108a07fa83ec725232d3d4e2ba8f52a0a3199433380bea05703641e350058e2e44b27ebc19327193f3646b89309f8b18dc6c54f87843e46a27b9c6d50cc61c4a7a2c1db02ad3cd61598eb082234d2c088435d86ba2192795c1fd017d39ae1ad8864802f005c7354e69802e4a3a6d5c0171e89183e00b860e89e7005c2794d9d802e36aa115c0170455046e00b811a98ff005c7b94c59802e31fa5f6c01718b12c0600b8d9c93cf005c4f34793802e1e4a4bac017200925a600b923c8bef005c2fb4963802e3f321edc01707b517ae00b85ea8283005c0a04959802e40aa4a6c01717d924fe00b9132926b005c9514931802e24fa496c01712c5249e00b93609247005c9a84917802e4f2a28ac0170a291c7600b871c8ca3005c3284907802e4f8247fc01727d523ee00b890691e3005c86248ed802e4f42466c01720a1231600b93ac9183005c9a948b5802e)) (q (ReplayFast.packedGroup 6 0x142c0d587e305de0a5c35b845707460e2c08e802b045a0d6c8c383fd06121ad4090811708a60df4478861f00e2416c21f81350956282c8fb8a1e835700ac08e822d06b6461c0d5850b084209f41fe823d12ea0fa41649193061208fc11b86b5177e114c22b8b15052e0e2c1d183a111e2045c91c80710c3e10fc82d84ab0542185c2058a1518d2313c63b857b0269102e61c813523ee281a150c325026a26a20d5c11d005608b41ad9187084209f41fe823d12ea0fa48d685e10592464c18482370d6a142c0d587e3052e0e8c1508457034d0a861e5837d0c3e1894229845720b623c409080c11dda399c7938e891e5a2bd403b8774852f0a8c14b41ab8a160474015822d06b6461c210827d07fa08f44ba83e90bc20f2c16491930612040c11b86b508a6115c22792fd03560a5c1d183a111e2045c91c80c100e2187c312905b161a27f463e8f2d1b2a388c79342979f960f020d5cbbf0dca216c39a92fd0bc221140d586f308162bbc20f8f751af2191c3db867d15e60a5c1508dce883f0f0470e8f191dce39446ee8f1b0686016424b841f018e45cc7ed8fbd1db1102e0d58bbf0dca21743b7838b078207941a191731af210cc13a8b0f00c6439a164c4ef005608f4298812901e249241c5830906fa0b24451823706b63d5c4b4822d0f26040c11f821f0a723a540388fc3087a10d405f81ff07921bcc37a91b3084a2ff42ed852d19262c9449d840a8a5b2f4452c8b130a59176e22a90f08a5b19746e38c730bb6079c2318dc4884b040c10f88270206087c2128bd1277e215442988210fee3cec29686c112da2c2461546c197a21b02296d3bf10aa20843bc87f70f6e191c29686a10c5211042fd4827964a209c414893b984a1cb45784827980a321c646882718651096081821f17a24efc42a885d10422064212893b12da2bfe55f8389164d25b693285d1176230c249dc103043e4aec4b686f51276079457f91630d2217445fd916718e12bfe5468389160d10968278aff1afe1092414cc91191630dc4148c06984b0e245614c1387122b2a605c3ef18652c268c68c688ef3323c4bb8c888d834aec3609163231a1a442e88c668d831b0460e8f83182517ee5848389209e463455444ef86b62114015822d0dea14c41848f57047a04a411b86b512da1e4c85e88450de61bd40948779004a13bc0388fc3087a10d421d81ff090a14b41e084590db642a47ba862c89df3a5413a85fb09dd1de601280b91fee1de48b98c0b24661b6c8054c0b84ea10f421a843b090a486c22c866f0c592c4e30b8615184a3e646334b0f9e36399c7658e89205a3b7a1fdc3fb119a10fa586cd911d2605847244af187122af23dec23f046e3e6c11b917d104a1ef2499c23715dd228e1d192488f7b216c9df87e286630cc4635857b18a91d061988c7a8cbb37f48bf8bcc8bb7371c639916b1bf9102e1c48ac685e3171c356402b86b61ad4a008f5d06260c3435286a905e246bc595802b1bd609c449985db0cba1ef2015c35b061a1a948d780711876102c015412198161d04090857b18b5102e1ad82710d6a0c4c18686a50d520bc4a0091af165601bc3558f5d108a430c83f86f30816108415591e907d100ae1ad830d0d4a466435a83130d520bc4a0091af165601bc45186ab1eba3f0c86191a9081610d41f482711e9a41fc87b84570c8e450c0158af1177e1b944298f3b15e63cf45868b0f268e2c4a579ca3907062bca5f7ca5917de2bba8d7c35b04ed450e3f18b1595de185c7cd4b09965e2c745849143162930ee49886a5187546a61898531218546867a68ed5059e18c2862c44f0f0d27264e481e714c92ca63918b28a17b3d8c1e483c10e3602f283fc9331c96099a277d2a109de00a27ebc3c918b20f0a7e5c36324913b568b9862f0de63f2c1cd4e9584ea27446d889330e4a392a73fd2f9073e23d41a04b1783ee0f22196c26506592bc64d58b1715d22bc458f8b111fae28da725c3430781049647681248bcf18e415745e58bca179c2f48f028bcb3ae42f28ec29bdb3764754829b1da9098e828826321fa114c05f4ddf801e18aa6c9c2cb052135e6346862a86bf0d7c48845a58b4a41fa63ece951cfe377c8598d92988f195c2ee90bd25f10d0e05880b903fd0cb617686dd06860ea417686dd0659303e017802d0005274613a8933078521161e488450785170e39290c4867319046c542ef8d6a0bbc9f285c31c950c9619c83248b8b26741c189d08b871aa42e185c5024b04941874bb7981e04e45db40ada33e042c3ff8ded0ee235e40564bf78c8a48ba5e3c139178d2fce55e838317e51e56563838317ed0c966238c7d0b160c9219cd39306720c9205ec0bd0f29466e07084d69eaf0c34187804b1ead435e7818ec30bd23c4a725c5070d5938f67258e450cee38f2414c611104f16c4413451b90521b9a0dec1bd0a353ed6257870122ce496c33f88c90572072c7da4bb98e8a1e9416f4bb38ba22ec634891629413282425789da975f1a8c86b46c197622ecc5dc86c1175d465e15b85f29fd73fac25f89e890c713744315185a1961a224ccc999070e26ea81cc6bf23091836177860c8bf71a842fd4ea581aa40e26e1c6bd1d4907c606981f080c30784030444d8ae211322c6c71f0b1913a603b8dc2880313a4200502f80b240ba894c0532251465617692509a47) (ReplayFast.packedGroup 6 0x38e36287050f6a21b205ec3310e8102b661c8bf4812f286c50c89611425023e0718c9280ff184450d402b8272315a007c00f0e360eac007835b0056219c007835b0056170c3368e6b024a08fc11e8097118a08b429f88ed061e02f436b86b70d4203d40788899020608dc6d9808f043e047c38d938f09fa41ac16183ad075e1c247ba84d30c5618c437d84410b5a07940c1806300fe02b44cf8a0313d6274c50982f313bd02b60948b13023901fe056879517e601fc99384ff0ff61ffc412877124ca05946298139179d02b60948a5916262f346fe8c4b027202b20c1c8e1087d01fe5488be116162fe460b8bb700fe064c6db4129883e04a46168c0d176a309c5ef8c150b6225dc173881e825330f49cf40bda31624c41d683af01790496007835b0056170c60086a5187504764ee811c812f003c1ad802b0b86009400e853f02520c3c3528096823f4ebc3308922823b27dc50b89e90b9e2842015c00f0e360d6c015811f06ba235c38e80970d4a232c1e180270305025e2e380271262025c334845303e5025e888918b12623dd40d3402b805608b4007835b1cd6025c36a8e950e3601c485e89230785025e0078e6b005604741ad938f012e153c11b822d06b6003c8c58f75075a08f435a812504fa0ff42e384ef0d5a0c2485285ab1b61060e3848f750306248a0d3c6690307114c177411d801e0d6c36b918b075a047404b8d7d1b6105d636b90cc823b1b5c8c583af075a44447e680bd8cd23f7204bd11100e242f4498400f817a0d6c83e80bd06b61ad400793e50232025c1cf81830781038e62886150c2e321204bc35b001e4f940818f5d043e02f430687c310fe151c08f807302b614ec0c1854d02ea0f2482086f30dea0e2c1d183a11b62171c01280270bc2108457283fb04ea025c13180c101c60a8c25581a7023a04841af8c13177a47dc58d411d977e047437281ab10aa216c32388210fee1cd431484410bf619fc15c83e9165a126c189865318861f144ae875e862730245d98c38823b047418983610c2e2bfa1b0cb2f07122b22189d1f71dde2abc1c4861716390476192811d0c2e313c164d01318d106ae37287b710aa216c3fb8735188619ec61a411d864a185c61c400f86b61ad400781198e4622443198b28801f02f41ad800f1f1a0464a00822d023e00a405e835b001e3e340c19401045a15ac9d585c7079241043798f75074e377a007c0bd001e01cc1ad83610cbd003e08e80bd06b60c3c18991a7023e1c740138073001e1bcc1cd8f75076e2742007c11d017a0d6c1878313234e047c38e8073001e3d3413a400f85920f7c2e3862b0356003c167827483571a942e383b70355047605e835b023a060c1e4411d884a12a41848237017a047c38e85c7004e01cc1ad86b50de61c7c16491d30dc2047413a8f750bfe18aa254c53b0179109605e835b2349102e1488dde823b060c82040bd823a1c9405e832d89a2493205ec35b017a469c08e8313047a195c9f2830f0d4a46648a6853711da0cb43f18bbf043e2fbc212432d8d521a942e187250842181458b9050817b047405e832d0a7e311a196c40b047e08dc08e80bd21f2087c1ad8537065a1f8c1a784cd084902f608e840b0a7e0c2411e835b0b861c9409480f10a5a0f0c1e481dd017a0df41d088f109a610d42d1914b0c3e187425440bd823a102c11b85490fc602f45e8840b047e0474116853f0e4a0d6c29683c90a9208f409480f501e2009408186b50a6e168c3708565165624cc58987bc817b0474392835b081614b41e183c90b8602f40a0826b086a1822296c40b047a0474116853f025203c41ad8309047e170c296837906fa228c27e828d11e2134c835843f08463a52296c40b047a0474116853f025203c411b835b0e4a0c241e183c91eea077491c82cd04e913c60ea8e768817047435a8c010d4a1aa429f8adf00de46ba179c1931ef504761ad811d0cae4f9484882f286bf2c4458f8ae916621b2c6d042f386b60474187835f27ca195c05e802b046e08f4476822d1eea0edc85482f31af21bcc42243b7817a1aa421090f721ba199c277826b076e3b5405783d926ad0d7e1ad811d0cae0c3c0158237047a23b435493e5045a392c148835f1c96102a1afc6a90d4a10840d5c60b23ba09ac7a691a1078213bc1ec919b087d04761ad81ab023a1c8c89f93af075207fc26a924c85e3442c1e0411d83560474623835f052f43e42a7411d85e206ac1cf811d005608f4116835b0a160a5a277c44f219d102e1cd8dde85e31514283811d06b606ac1af832d005608fc11b840b0d6e0bc410f87e3084b2bbc20fc6e510aa20847cd926515d9102e015823d06121ad434743e99bd2365474f90b31d110d7e1ad81ab0a624654278802b0dbe0c247ab8347046e46641328d8105e200ac11f82371f3645f4412885b0fc64bcc57642f1869e1f8a0d5c35b03564ebc89f81dd00560c2411e822d0d6a0bc435186a711062b7a178c1ff06862c840388db085df171c31842c98b8e18a431782cb1da90a8621d827483570b240d582a100560c2411e812901e2153c015822d06b61c7c1af83c3108a27447b187bb06f90a860d582c906b646b42a741ab859206ac2a286e1023a00ac116835b230e09f418486b505e106ae08e802b045a0d6c8c383fd04fa0b248c98237047a46b44ba842107d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0447886e9244a0f1a0f5c1eb047e0e1c1c28793246228e211fc1eb001e29441c1838916ae48c457141eb824a111c1bf8387070a3bbc11f81eb09860e1c1c281eb06fe401c42e881910a63cec42d873510aa1f9435c88912462444c44991671f121c044558c5f05723eaa0f5d00710ba20644298f3b10b61cd435c800f0ad2226c44f8a2711263ed48b38f890e0207ac62f933e847f1c8c0928447070e3bbc1bf900710a63cec11f85a10c7e1a1c3c7923114d1111e00784470ea2173a223c659200e217440c88531e76216c39a88550fca1ae411f800f024a1b0414988912462179c93a87bd00fa459c92d8f89095e224c326910f08d603442be82d7079e111c3ef87a08d83401c42e8819001e15a43e0925b0b0214c449a4659a28e04942d0863f115a389c3c38353103a219a2d0c00f0e2a0fb43f144e1801e2eac1f68ba687e7003c5b18b6107db18cc40e43619592235446c8fb4847f451c007924b06c20fcc11f8adb1dfe1dd211fc3f3070e0dfc1f68361069e003c9258969114604941a786eb10ba206411f8eff14c50fb61b083f3069e0fb21f9c36106a60d3c007812b24960fcc925800f06c20d3c4b488c50d7248c449943f3a392383a1b0c00f24960fcc1b084e11122185c4b044e186c20fcc007924b10c625741f983612496003c1c386eb10ba2064431837f1146049411f84c3a462298a11fc7f5246208fa1b0c12507e6003c9258b4306c210845c88b9d13762d7c52491c9226a2db2210c6171fd62dc449d8b6286c3003c5a1812507e6492c1b086e710ba20642108b9113762d7c85d8a488843492c00788c907e7003c92584c30c66453c32a8bd110ce0e1c1c285db2482269c7cb43ed801e492c4b083870dd621543fb800f02561b041f68421037a2a4a1f6d24b001e0e1c1c285a11c4e43d435c83ed246249b21f6c6eb10aa1fdc6d28d7f07e60fb40869325116644bc27082231aee381406691288b4322542ed44c3801e492c5a184c30c66453c32a88670bb62b6c2e783ef0c261f747cb44c3801e2d0c007812524961b9c42e881909862e444dd8a4915b6079c2d084ab0bf1130e0078933246221fa092d24b024a1cdc1a9872507860e7c26187750cb11cde26181252802492c56d44c38a7e04947c784c3024a0d4ca00872507860e2c1cf8737113a1e4c7ad837f070e4aec537496990fe176c1c38385112b49046d2487f90fe231239bc34f0e6e2312261c1252802130c38ac3530e2a289243fd00710aa176c98e85ce89870d4c39288ad078644fc2e183a9112a17dc2619140824b003c196924b024a21fc02e8adb00ba448a43fc54b0a6e492c43f896113762dec5b68b3b1492460c8cf487f865a049430b887e92c32b6c4aed2310ee924ee1f78f96824b14fc092493595aa0e245214933a4d635fc3794125801e492c092892395b6232e91883b4824b003c196924b11960dfc1c388632462187c936812514c5232e007832d2496232643190930ea20a2c3a048c596ea210c5b348a3870e2a3c4218a809123003c43fc87f0ad10d865ce8b71149a2d8c1b089be8d83264c360899090ff48c47ad4867855e31e415548638ad2176c56d87f51b4a10949208385147d194e3928653078d067e00c819e908f14446e144ef8b8e13ba422c6ab1b55086600782189053184c4234827801e4272127c0d3049d207e0e68fd28fff0bdc63f40c5838a03123fdc62d070a0e1c51647e3801e1f8c20fc41f070a4cea3f1c79d065a2f44372885d1032191c391800f0f6e0e2c3e083c703ca1684255924c883f107c51c432d8e460cb23e2c36500e6197a1afc35f15b11f0e0ec80508f8313f477747bd90b6368c37947bb851649723dac6470e011e5656c8ad5221a2b5a386c6630e191e4e1c3837f14e91e1e89f93af1ec6036444a41bd904206f23bcc38724f11dd61bf8a6c8d0f26243438bf08eab151c29889bf261e2dfa3a8ca3f070648c45a24741908649aa39bc6f30d7235fc935471d931a0e0c4d746f3947e0e0c5a246e180fa11048874659a802292477f86588d830fbc61f8d7e8d6f2d841f78b6e8cfb408c55f435f94420d7c56b41bd87de06f2336c3ef0ba919ae1c4838715b903b632380ec893f1cdc24f45058eaa2a82253ca67070e2d2224fc5052452127c25389948cc31c94801465d801e2892329c1f71e5518c61c68f828c5b2b5c1c48a448c3f0e1c1bf8a528c3b0e1c899460d874a41ba304c1fd0bed17ee27e8a468bb7456c98845cf884a28fa2d5c56b070e262a2b5c9a307122632296c69509fb0e241c38ad889531094229d333147d10961c487c088430e1c542441f870e2b8a0fac1f503f20bba1fdc6db12690fa62288733133602c41dbc4a11f450eae39290fa86c342ac3458d7e86bf15f46d3435d8d7a36121adc8cd09090cc631d908c8627112c05f430f807625f2184c8e1061102d614580b520090c26a06862c85e728bc516898114550bbe3358669017d09f62d8886284c71afc1739188847f2f645ef8bdd1392459a11ec4af130108de2719396845b0ebc0d24229945e28ac7988a2c83e7131412341ab84ba098420541a7981630120b5c16b07b21e1a0c1d1f31ae502d635080b482cb0a447ba866b0e2504a62d885f4824b1afc6bf411f8ea244e41148bae823b23242c2873a81eb316c50f813917ad02c605880b30cdd) (q (ReplayFast.packedGroup 6 0x2624323863710aa202c07684e309ba18a42ed84410a6208a41c2893481db262407691b0860b4cac05a4089820e02d411e87230112085493a823f20b244e439984ed0c8e463c86f84a6842b114440b85de811302d411e86f10ae21144512915d20b215c431b86ff032a44e439983e9051e1a8c35590510112183a083c0b50c6e401c42987b10d7215d4392823d2112362c34f86990d360c14083854b042a090c7ad831106fe463c2f6838d05ce0e0c3238a4b063e452487e824b208908562ed85ab0ff6289434f86b9042a4b1429b893487274c7c31643118d720c441c38b4724d63e645a543118d7228f45348a65258a263a182c0b50e4a15d4844869b0d3e08fc1218a230c3a44ea121c28b222e40d480888f0847f187c2604107820e02d20fdca4d17162dc45ca918d03f6460211ec2090d3a44e20fdc1af0485041e31b84cb0d06041c39040b58b9602d20dec581152904f62c0925a82772a24543863114c904765588a5d154e18c453740b5801e02d2083c1f70c1102d608e80b5020e185c309823f07da04ea083c13d023a02d4092821f037a07ec35f8fff02761b9c7a588550b6616d47b4838708a62a0453d8125043e1afc37388550f560dfc171838714c622cc182803b10a63cec42d87350e7222e431c84e50ae60a2c3238a85107e3cf433d88930b0e0e4c25981431f6e1f2408383f4827b04f430b811d016a08f411fc387150108f62c88385062104f60de811d016a04f40fd86bf05c6049410f8739117217047a586e7070e0dfc2d985b510aa216c45984531502298c32d8f690e6a017488f8573007629dc3238a85020e1ca479e91690cf61cac0eb8393091a035480d41fb870e29520dec3ed027b047405a8125043e3ffc09dc38714fd047605a811d0c2e184c1f9411d816a04745ae8b350d7e28fc092821f0dce2154429880b07123cec5688639027617047a586f30d220a2c0ce857308822d9c8d8883f16b60e2c22b8ff9008e256209dc0b5024a087c59a86bf0dce2154410897716c1047605a811d0bc204ec30b83f28277047439280b5166a1afc51f8125043e3d2c373869110a63cec09d8b590de632cc212828b0ae626c431c8b6703f649a441f413b947e0174212411d816a049410f8fff16c102d608e8387016a185c09d813d22ea4f0a09dc0b5023a04ec5a186130c2e13840de93c3172a15a47ad84e50c8e437c5bf853b0a6210820dec72307da18cc3448b9309561f144de8f8b03ce488a09dcb43016a185c196856900ba42d45b88feb127502d608e838702760474092821f070606f41c48fff016a08f411f8d89072b1c6c7ff8b5106c30e943dd423f944a4dac983423d96862e645d58ae316ae3d2c37385af10b61cd41ca40b58ce20fb42709307016a2d420dec125043e3ffc0de86e710aa20842ea83ef0a7e49ac35b8b750ae6176a0dec6bf166e2d0c9db8b3282771ae408e8125043e0e1c80383831ffe3d2c42a885b10a621741c485af10421cd479d88190baa0fbc09d81bd047a08fc1b083f10a6212c428184af0e02191c27290db1e85140e31c86b90d26401c42987b111723cec42d87350b5e242493a911f0516191c41f8f3d111e4aca258c6ff0d810fc65c98b51260e0e567a8870086c31d545ca423f8c661c8c4d283ed17262e245a893071ea2262211ecb3316722cf4566864f223e1ed459f41bda00e216c39a87410bb62dbc5b5864f223e1ed45b8413b8e4a14fc2ed926b0c720a2c41f838b1ff240ac267411d823a04ec0de86170c2608f409e8a590daa0dfc8888a70847b2b141f68ac8837b049410f813b023a06f429f823f1ffe1afc373885510b6214c42e865b1ed21cd4400881902060fac852853106c204f46c48ac115622a6c11e8aa686c32adc5628aa1155a0fb49b98360847f049410f8a611ffe297430e85730c3d06f6092821f047e1afc7ff86e710aa06f4546926d0bb615cc549423f9086295a09dc11d14a2049410f8fff1b12292a08ec125043e3ffc08e861702760dfc1c2823f14b215a47ad84e50c8e0e5402e824d21be14c454e43958c2e1ae454783ef0b6e455c54e853b133908fe1f68a6f146617e482b8ff88277292c1f68a4c823b049410f8fff0d721bfc8038f4b10aa216c42985af0d221a4c41087ab10161cd479d85d507d60fbc08e837f070a0c14081813b214a14fc298839507e20fb437f900710aa202c1ca885d103208fc258819d223e110432391b121be2a52258cf5b18da496a1f8ca6f14662a9c0ce844123610e565358a2f15462a5c9d2819c82770e142d78a29151a49b431c828b206a447c327883f0c8e199c547838b0e02194c544411d843e401c42a88210baa0fbc1f8885d10321ae47a585b50b661a4451d88a5114229042818a470a62290c88485811ede0d7408e8395072612c409d8fb68a070fbc29f8a4089872eec8848bc285e70fbc281423f945e0bcc2578a34824b492c11f81eb1f1e362409244c196660e0c51d44a9801e2194512446b8ef21c72092c46b0249111e42d87351b3d04960f5800f2496049409e8446824b07ac0078a25074a1c6c09286eb10ba206426085690a5a12a481b91668983003c3068a2488d718e443344478c26185c9ca8fa0847f003c49141eb83d6003c925892283d7003c09281eb069e185c44887230c660fb49268bd110ce12ac26a84c1144a) (ReplayFast.packedGroup 6 0xc241528097069e3a4c6c88e79161a42cc6ed4097824204d404b4309a0e20c24286843f119a1d9a12bc8cd080d08e60b78353039e429c206839f20aa0cf419a83a9071643e41a98d71047243942d78277043e025c1a79217076908e60d484e0839f05bc19e833504ba0ea41a983bd0d663d8c0ff938901c2073c21f8509016d073e13b8351087d05be1a9827521f2153c1a9816f27da09841cd8449275e08e413b81cf054a377a0e7c16f01760d4c87c83c10f7e098412b8293275e07643e192f9039e155c2148ae50cde070c9f6839b0c521164182845b08060d3c77c8ef31dca36447808f111bb600e406682b7092e3eca0e7d0f30a1e0ff420181ce84730d4c1cd83c104721acc7b185570b4a10a4807423988920d4c1e087bf04c205bc12b827704724ebc87c90f30a1e10b42018dad1ec619bc274834f011e12c47788e07062237e420d81090c222822274cef31dca36447808f111bb6392470782b7092e075c630444986a605bc12b825d0f7e112413b416fa1f2153c1a987bf11ea0f040ed815301f61594012801925f205bc130825d21f243cc287840304ee092414993af039f3d8c6d784590cde13a40e7834f0609073e7798ee51b223c3473c8f111e260ae402981cf0be5141601180190491140e75c84971d7d13f61a787b689e33fac4f686490fb913866b889fd1b1e3a4473b90811c1906f62be81bc8997436426744c98942266a260d1550b863f2410b44b198ea313455e8a13190e320c987895726e9101695e840488171ac420544a7a1f20fca240c39f078510162628da90c8210148758f54881b1c8c1d383a9230905ae6e9924b21d20ffc89841658d621b646e9924b0b7618d42068405045e19443ff860f028a1ab40b5934902c9102e36e91ef04ca16e487041ab835644b42054453808e4752227c5bb0e6511362cc8957255511261248351255d093636e824c88432c2c0878a36880f100c80f440192e23e0498743f3a48e243a1dbc387133d0876059844b076e08720a7c14f04ae454a1f8c55708010fa621d850e872b2c7c4d581e7146d0e4e47a856486bf1a9c35590e0863f23d40284311975218445d24305a04a2d541c38a7285d701cc8b742e784ca4c0a13ec8f91372496c4d8426380960922126d30301de4f6a11fc449017d08de01182f704ba4f6a114d03b204d0886124820f214508262278028839b084c01441b7a02e250a0d9c5cd2591067e0cf84f11c35067e0e681d11c8d05d642e881910b61cd442a87e522263ed209dcf49237d047e1c5872c82231c8c11e408985fa08aa00ac00f016a0054044932b022217041889164820f170431b8571020e11442268be3001606541448029033e414446684808223184c30b8b228113005430b83050ad1005600781110d66005405a86450aee3d94044805d023e04ec1c38a610d7e093209dc089002a044435980b50c8a15dc7b2805d0f26047e05a8a5116862e64373885510ba202c1c1881916ae08545c78d970a622e0a088c0150222047c38d836102761afc11f413b823e02d437388550fee04ec1c3837f24da29a48c688291b1229ba09dc71b0479047e04480b5027605d410a811f0d7e1b9c42a87f710160e1c5498aad156e13749b4913d134216bc0ce84411e6214ec28241758c8a15d473e869f0d36090a09dc0890f25047e1c38a608223005409d871b06c204ec08f80b524ea08fc93586bf0dd6369442a885d07d6202c40c81750366362476781111b2e0e0c5a541b39afa1bac42a823f0d7e06cc1c18b4b072a4a6410f91470e3906ce51e8a4504fa292a0bac71b041246dc34c808b17d904ee08f8089016a29445a18b75023a2e6410a8b8f2532270c0d9853b1705047e05a86450aea39f434f869b048602d4044811d0276047c11f926b0d7e1b9c42a8ecf0a96136c38e8cb3027228f4088826307161c3209dc72502ea132208eca5107062d5a00ac0150112107c05a871b1f89044651e8a3b148a292c52182e7046d005604480b5002a107c51283850c6e0e1c2ed86eb10aa1fdc4058111072613748c6855b105211047b68a32802b047404480b5002a28845718ad30dd6215451287f702222b5c8c681b7269e1e5200ac089060a289420f80b50c6e1bac42a885b0fee202c39a83890ad2176c4528a3b114214bc35f8111148a13748c6855b08823db498385b11ffe212c110829d05d619fc00a87e1088904462b88110823b289405a8089083e1c942ba93c1211102260078088820f023420391b6811302d431b900710a63cec42a880b0d72041c0448229060a04741c3838302760c7c4c4857d0c8e1c1c1c593fd1eb619245a885c101da138c26e8b490a6249aa18fc6b924ea09369188f87062104ee80388531e762e2c5a583110d52170488b936f1711047618282290112041c05a8637200e214c79d885510161ae4126831f131215f4323870707164ff47ad823f0c920e3408e85c101da138c26e8a670a6204ea18fd00710a63cec5548a4506fe29a418886a90b82445c9b78aa686230a2c277863704864b64460424d820e0932114c089020e02d431b900710a63cec42a880b0ff60c142b4822909fa0e1c1c4898906be19244d1866b0b8203b427184dd126a14d42ed42298ff6401c4298f3b10aa20842e586951312192411485af0b821e242e84229a00e214c79d87fb0d2a))) (q (q (ReplayFast.packedGroup 6 0x37c75e81ad049e035c75941ad84a6037c75e848d1d660adc1598eb51d620cfc3f687eb1fb61f7c3128ebb07a2117c26f87970886146473685511c5e0dcc0d6433f81be3af406084b508be1122129cec31d6601d402c80df1d7a123406080b3015e345c15c86771d4a093c3f687eb0fd23a2c7f6874b1036050c7f980dd0026075475a8e6d1b0e11bc717802d21923aec07b842702b6116c231815111ea3adc19f8af7042617aa06bc6791d8101c606b82748027361c9cd8ea080033afc00080131d763acc15c82b308a63b0a030cfed1285004e06f8ebd091a004c3f687eb1fda1f7c75980df1d7a0adc1598eb51d6201c46e480611d6e250c2178d8680c348ec2a8855300c239b2038ceb101be3af468b80d701b2361c745806d27363efc0ad89471d4237ec15282528027037c75e84711d65000606f8ebd1d7e12340388dc901ae036475984711b0e014c74580df1d7a123406087e900023fcc0ad89471cda149c47a400180a61fb43f48fed00260004033407181be3af475f848d018201c474580dd1b0e3acc01680690e8e1fcc238cc811d8111be6c3802d01be3af42468e5880e301d406f8ebd1d7e12342378071002511be06f8ebd01821fa425a8463085a3ada038c05300e2361a22cc17f1c5d114e3128eb081bf037c13a44498c4a3aea213c085053245e4758441183963afa151ccdb0df90a3e0078b6c82fb4b8c0be85bb032a0a3c20882a2881b003c2068ba4884b445c14584ef16020dea211c63905164ff42ef927f084302c4267441b86a60f22206c3871585102e8e4801516e5101e1678f331bbd10161c38abc87fb16048298ea287d30f3c23087972742020a1e2c50d18c509464dd89c304a226fa1cdcb950c222e421c9c9bb137a18444df431186563cca17cc311173d0b9e35d906d25e506ae00d893682d719cc25b416597a600545e44145869618d42dd8353001e00840b5924b0ca2025c0b2893f045e0be40a282e703550a362a5800f0a6e025a0a4c00f012d00861cf800f06a601bc04a8021012e1b7c7f483c4812b0bd47c78c5d00de0d4c1f0897f051a3bfc97c839f07361efc1f48393012a0d3c1a983c10faa07640078647015a02c40ff8149099a1b9c4298f3b07fa3c342038405083d101e784845f1bb510162128a7b0b0229e21fecf0b1e0e3764381845f16060e2454243e980de0d4c7c783e118ba25fc1468eff07d2025604a862887d302b405886371f450e4e0078eff094d07e62108ae083d7003c1f940958d4e1a842b183c480df0fa497c82f51f1e0ef4392835318ba003c4bf828d1dfe0e7c87c83c10a2a0e4c966915100de07e4734844b08aa02540f581211d523c2c7718dd9053e109a1f4d2f905ea0d4c1f0800f12fe0a3477f839f21f20f042298393259a454413588e100de07e4734845506c613a41a783f287270ef437a86f112fe189c17a828d25f24adc8de856108aa0e4c0fc8e68877b0e7c80142438b764a5414590c51182090a1c8c36713cd04661b386af0231046e22b811b21490d7e122823300510cf66078066866b1024852432591a22ba217fc15311fe0542108c21105fd098e24b82628613016403d84911fbd0bc615a92148593149c0aa42c3869e0052124c121002a087610e8c39189d083e107800f04910a5e38d836081db2154429880b1e7603b2063c0c71f79098e06682b512350976244845d10c1095e06a82db208e0a4c22d809284731d8c3e88519092e47149104237a7c614ec4c1421d98720b220e7c46f08e105be6fb8d8302be389209dc05300b2363205ece111c0502b6250866e812f0d4c00b8f8f012e1c9429f8331081602b4253834f0256383c4f684f1072102b61a98d6f0981025e833829680df005c037826b249501be00b806f20ce04aa037c01706a645b403784a7069e383c1a990f9069e153c3928261134e1014925848122e64bf48d1406fa0ce005e037812b02de005c7c7806f012e04ec1d383a909a601c405f848707160d4c73f859521f202f41a78e0f13da1edc3239313015a108c2c940bd86a62dcc6fd8e031c160ad406a80bd05260b5c3d387f31902383a05ec3531c06382c06a83a71f86000c13880bd22e608047e78e0082df0d4c16180168277501c04bc06f002e04ac04b40bd9c06382c70780d50cf232043f887a505be240c1498f751c01025e130866107520e7c1a98f8f04ca43e404b834f065a0e2c70780ada39227b47f584f10e51025e2698b731c160cb45b98e031c1e19e441c406f8a7e005e87c854f1f1e025c0378353002e1b749d582370b82253200bc13b06a6025c87c8071017a09c410f801705e20ea41d380bf1cfe3d8c09890a700a21034182834f015a3c4209dc353012e01c405e80170d6601bc12e826104d6220c0b78335067a1ab403883a9017e0e7c87c80bd0d660d4c7b18131214e014409d82ab25d6189c12b413b9f8624a410e8125027505be1a983c100de0974441826121f201c405e8f6304b2159497c93af0cde0c141a7843d1e223c4c7728f0d0cee0c9205ec35302dd005e359806f002e097405e83e882df300c45340178876005a04bcf8f06a645bc04b413b824237b4434409786a6025c13a40bd8d460d7a056c0bd064a04ec0564097a1f2153c1a981cf047205bc853840d073e415412e83a9074e0e2c87c85570262014413b821f04c6) (ReplayFast.packedGroup 6 0x276204dc50d1d6e000423187591b91020e18f94031c5d014621e82748093004c4fe8ebe807327d488d89f8806f08e475f40138092372401c8d8700263af401b8e8b02b600042d381ff03b63afc7178431086e3ae42818eb70a3205aa024c0131d7a00dc745815b000201242d381fe809300e46c3805300263af423c8eb7006e3a2c0e181d903ba076c7368ebf1d6a38bc03b815f1bf61d94759845b08e6033415b8ebb079e124c3ab8796807302ec009c013006e3a2c0ad80010072168c0ff4039802600dc74581dd0f7d004e0288eb9091600e401b8e8b02b6000468b80c50b2a035c06380831b0e026c024815b000200dc74580c501ae020c04d80a50e4a345c01c80c705260aa4759891f0025035e01c80371d16056c0ee81db0682035c87a8fc30a9214fc6b7800f081604ac6fd40d7806e3a2c0ed8e2f0072056c6c3815f0b5237ec3b28f9d1ea614fc0954083818a16540288eb9091600e401b8e8b02b6000468b81f7018e361c067808300933e743ea91d51bf6116c00c804902be12d475b8e2f0fda0f340a98fdb0a22105a041cd170002056c01b8e8b007203140fb80c71b0e033c39280511d72122c02c82a9245e3a841538082818f43d45fb8fc2818b014475c8059007200dc745815b000207fc0e181d903ba39b475f8eb500ee03147e18293232e3aca062c0511d7200dc745800102b607fc0ed8e2f1d7e14640ec8e6d00ee077475a81c31ec60d0c24580590072345c6c380cf02be37ec3b28f9d08b620249d78eb31fa20adc7618fdf0cde3f6c9fd408583a23afa041ceb312163ac2028c43504e9010e0a48156808303248068082807300e41508eb68073372401c8d8708c60e5c39f874b21620e2441d40399b92010400c80431d423b042e680c108c600e401b8e8b079a0fdc3e487d11d7e390428c8511058e38ba020cec1001e37242318039019212ac01b8e8b02b6000475982710cf2010473681d900a212dc3f5874b010a0a4c14c81ff1d6214fc392820f24f611a47f58dfa808319e423180c902b6010425b8051891a3afa020c463007203243f687eb0f9a1d2c8588085036a0a4c14c8dfb1d6204ac10784f90b960fe201bc15b006e361c0288e2f02ba37ec21a843b008210f475c8eb71d7a0f34245800f01a63b049658e6d01d6035c6e481b108c6031c8588081018a165c3a985551d661fcc12a40d780a238bc0ad815d1bf600dc6c38041087a3af421a8eb9001e4b2c73680770916071c02a8fc31d823acc138867904ae0a9479a408188c61f3a028cec102b6014401b8d87010202ee21e8ebc810323d428891e508763ae475b8ebf0a0639042cb8fdb0fda32047594051806e361c0ad8e6d00a237ec21d8eb7087a10d475e8eb91d7e0204026c04d086a3ae402c843d1d7a122c0698ec101f610ec75b8e6d1bf606bc0e280771a2e3afc2cb80c71b9202ec75a887921723acc33c825705660ae475886231d8502ee03b8f4f1d65013621d8eb71cda37ec75f843d086a3af475c800f009a02060d785111c821f5c3c181f080a3056c01b8d870082003c5ff404d812e055201bc1e502b6018c0b189471bf603bc75f8037009a149c164815311ea093405d8e6d2142238475b8ebb0862154c1b78ebc809b018c0f28ebf02c637ec4a380ef0196056c75c804d1cda017c27c850d00a23adc01983cd001e049c2ab80451b9206c41f487cf08c63aec22d82471d79017e007812a809b018c0f28503006e3afc0e581631bf6251c07780cb00a6056c00081df27c623d41a4851100be372403a804d03ce4adc0d291790aa20ec475893990b1e0afc4078ec30fde41e42528ebd1d76117c25a405f8262045c1d891cd0eb1013647a85230a224f8c75c80ef005a013475d805f078a3adc26f8461220d017e28886df1d72345c1868213009608d41ed88271d6e0a4c81e90be809b23d429193e30dbe03bc68b91d31b3a0c3403a88f50a22077c077805300020f1475b90bf0fa63f6c3a58fdf21620ac44b18ebc806f018c0f28ebf0396058c6fd894701de032c029815b1a2e1aac35286a901be372403a802d03360c5419b82f505ee0bb475a83c51d6e00dc75c850300be013485b8e6c809b00b475f81cb019606c41f4804d1d75017e05c82b100be3f7c2888fdb217d01360c88eb5005a3afc029804d01023ac47b380d6810301d4148862505263b0c04082c51fc100de0778d170a4e23d473681b107d23aec1ef88e11b3a181c7508625006e3ac20cdc0df1b92018c0f281631bf6251c077815b27c6222416485111d72140c026ce6d1d7e05ac75b804d0a1a04b447683cb07b2105c75d87d30aa63ec20b5c3cd224a105a06fc6a90d4a018c0f281631bf6251c0ad8d17008a037c444853115bd037e02280ef2469035e1b580770b120dac03b819b073a1ddc17040c788c64e8c85840c1886a3ae2059c4891d7501c62888e4080c3123c0b540018002037c75e8ebf0b2e3a2c06e827480033afc0008eb900e2372406b8e8b01ba01842378eba80c303746c3802d04a6037c75e848d1f8e3acc06e8d8700ea016406f8ebd091a030405980af1a2e116c23186250c423adc75883d923b60acc03087991fc61e6c7f6901b23ae432400981d11c5e056c0278e6d01ee0bfa030c2990566016413f8fad04023a842f58061018e07440ea8e6d01ee38ba06bc07500b2)) (q (ReplayFast.packedGroup 6 0x46008859f21ad00060088d87000200d475d8013086210b475e8eb71cb61cf43e38444802310d4000c03f00763ae40088e8b006a3aec0248dfb0026010c75e80011eb2361c01780cf22c100060218ebd007e0044745803b03b63ae401a8ebb0002345c2ca804102ee01346e480c908be3aaa026d0f5018e11f4714404180863af401a8ebb1d7212440208d868087004474585a700223a2c01d81db000205ec0ff404180223a2c01a8ebb009237ec009802f019e017c0338eb70e8e1fcc25a845b08be36bc6e4403f8a220044745803b03b605ec021403b9d7238bca018e2f006a3aec75c84df009237ec073801301d61f5a01bc03b217e1f5c3ed8f5f0e8e423c9ef40119d7e00fc75e8597006a3aec00980371d72004475b805f086a361a01bc03700223ada01bc0351d760f4475f803f1d7a165c06984930026117402f84b51b0e1fb40208fdb212d004601f80111b923afc75e859701a6000421d80510fda00da01fcebf039600d475d80491bf6004c21b8eb7007600fc21e84311b0e3ae406580671fda0c2201fc03f01bd01062888ebf009202ec28c80b3008100fe04e80491bf610dc75b803b1d7e004c033873d08623ae411c8e2f1d66000415b82b91d6a41e4761403781363f22008c0491bf606ec0084035809237ec01a8e8b007e37240dd8011086200fc6e480351d1601246fd81bb002200dc75b803b0026031422d843d00fe361a01fc03f08e63af401a8e8b1d7e165c246804d1d72034c22d84b5086a016c6c3404d807e11cc75e80371d6e122c01a8e8b01a6116c0248dfb00263afc02681cb0b2e07bc25a81af0fda016c7368fdb1b0e02ec720403f806a3a2c01f8ebd01a601246fd80131d7e072c2cb9227009b00dc75b80130f023fb472d8d8701821dfc0388013006e3adc3c08fed1cb6361c7ed8ebf006a3a2c0248e41017602cc11c8041809a38ba01fc0351d1610c40624035809237ec01b8eb70076000401a8dc9007e127423985a70862135c75c843d1d82010405c85f71d8648046c380131d91010601f849d08623ae401b8eb7009237ec00980010a2a41a475f85031cda38bc28c80e90082488201fcebd04ea00d46e480371d6e000421a8eb91d820f34245803f014a10642f284a502823ad47598679056e0b641498fc2807f00d46e4803f00d501c628880371d6e1f443b18e411d72049c75f406b88b636b201ac0371d6e01246fd80350a2201ac0c480711d7210f475e80110192118c720848b036a3f6c73687ed22b20962038c43500d700d403e80371d6e004c6c380c300d63afc0938f5f0e864082035cd870a2200dc75b804900263ae419e80d70e7900d602480371bf600d473681b5002210f46c38eb70076004c03f884908b60a4c0424035806e3adc0248dfb002600d471780e71d7e01ac2188eb90a0601c2035c0351c5e3afc0ea80491bf6039c02a8075006e3adc01d801300023af40648081091a3ae42518e69086a0ac47cf806a8103122c038d2210a3201063b587db217d00de0248dfb0026045c6e48083085a3ae421b8ebd002203240dd81b51d1639b421d8d87067a1cf401b803581ee0b1a008c27508763af475b90b10e9a1d847ed801321aa361c0248dfb006a004427d807102260304858874d0f9a3f6c3a4846300ea016402083cd1c820f4c1fb87270d8e088c30882e512c901c60248dfb01ce03a47178e6d02fe479447a80711d710046858874d0ec2032401a808100220452020c48b08c60102093c0491bf6004c28885271f2a38ba08bc47500023f22041c5110026000403a842d087610dc75c8d8702763af476080cf2192122c39e87d1082e107400885e5022e12947178ebf01063a2c0939068810701246fd81bb0b2e020a093c1410562050c75a41178026410c075cf5f24423afa042c0491bf639b40da8d87005e014c07480770026000475b90d51d7a127421885a709ae3ae41e6884921923b0439e87d10ee61c9c4c28201010a3b0c0cb868106d209ec71a82911d61031606280df887a361a062c0df1d7201246fd8013000203ac39e87430fa21e0c06281bb1b9211e48308eb71d7e140c1e68239082e38bc28881df216e260c4b1828b265d03160098411018903ae0248fbf1bf5037e0248dfb002610f46c3802f0196421475c843d1b0e032c0248dfb005e39b40e281af0956110400981ef086e019c2898eb70e7a1df406bc7d10a0642fa062ceb301a207b205dc5110a3202cc47a8e2e8167146422c405f9cb640ec12e4049809214fc2a5805e8137116c23a80b30969020e061801321921d0c75f8783210d01fe86480c321a50126024807f1b0e01cc02f407f80c609d2035cd87002601aa02dc0d3002608a2028cd870026420a01bc0371c5d012627c80511d7a141c2868eb70a62026c22d805b1b0e10d42858ec11d72151c05283d30026151403f80610c7a3904344871701060122052cfdb0fda3acc06a8679109901860308e31142501fe3208217266d0186309807e80b7004c68b80cf0066396c39f87470f961fcc02d83f507f23ae41e583cf1d763b0447080610b9a3b0c75090ef0bfa367204dc09b0a1a3adc0288ebd0026151c29889d713e2118c2578dc913ee1d9489f409b80a23af400985470a8a026c4ef86bd0dd221543d580130a8a151c4ef850d1d6e040c760800f069e26c46e989c50366) (ReplayFast.packedGroup 6 0x17ea075c0eb172646e406f40eb81be47d406f80eb10de2e649b7858c81d703ac06f4105871603b6212842281bf17ec1a580df172103ae07591f501da2e4c2e085fb148e1e441c180d3033a11dc7fc40ed973217ec93a842504860e2c5c88f850e5903ae2fd80eb06962e42075cb5d104a03ac0768b39020a17c42a28012820b16bc34586910d2616c45c986cf0a7215142a68b79002602ec09c931d0f66200c1918fe50a3d03b61ab8545235a004c2ae8b9281d7172c338839b23722e4a074c3ff2369037e5cb80c524e1035e035923081a7003c9398b4c8193192430a9168818f0d3c01a80c7081a043403040c7869e30a205bc2050cba081438c856d018e03242b184550ada1c6410280c70192158c05b86990e1e44545f689170c4a4fdc06d907081931a8c27a822d0e1d031e38c856d11321a7405b40c38a8a030c007871b06c20c12061c54503d502ae5e38c4880df4df49b94039801e0edc05d400b8a8e002c29f9067140e003c05d837f018a2732005c5310a8a151c005806f20ce003c01c8855104202ec1bf899924ca03144e740398dd63ce401c406f843e492c2a3800f1332151c298800f012e0052005c00f0192002c2a380bb00de28541bf80c513a901be06480c3015617042a386630daa01bc303824b01761af437288530f623dcc1c5936304ca271a061c0ab0016151c1a7861720ce271c50a800f0cc61b5457c80bb04963ce442987b126c60e2c38940ab801614c42a389fb0daa02ac4eb80c30c2e419c4f940c3888e1baa055d2bd13e601be6ba80148017419c35c80df0dca214c79d889310ba206442a880b0dfe035c29f85310a8e002c061888b13ae221c00a88110c6e27f44f78f3d2556166c99486470c9a27d40698c5f21fa02ac220806f0f0615644e581931f4d030e0058671018e204400a86ff0185031e35c80df0dca214c79d93430c9a191c9ba8581001621544058547002a0c540638a010b821acc00a86dd0c0e1b747888605064e105435684d9100d002e35c80df0dca214c79d885510161bfc06b85310a8e27644f9934326ea191c507800b1022110496840df8dfe035c35c85310a8e185430b906713b2283c31b88110b8227fc37480ed09c627ca06bc6b90a7e14c42a384af20ce035c30b90db13e5035e25786b90dca4ca442a885b10ba27f42c087e50e6a2064710888b110e459c2208467037e3ed2064c4091045030e010853f0a8e032406185c4819300844e68383132d030e1a786eb10a63cec29f85310a8e030c4eb89e121be4dd432389db0dba1704132860681870d3c375885d103221543f2925b095e27f4710844108ce030c44b89d5070605d2061c34f0dd6217440c916724b6160444381bf02e9030650389f313b2284409e8a14813b027403340bb80ce03044dd809d819247d44e0406780ce270406480c11375019e2a28067138602744d880c1137603244e0854901bd027604e8f7d1376019c4e1854901d1027622d89c1019202ec4dd4067813a270c03380c301ae152407540c3866214e40754067813a270c4e080c913760cc403380ea813b15144e080c920ce26ea033c539138203244dd806720ce26ca033c539138203244dd8f8b066226e431d86b10b76374c033809d07fe26dc47f80c30ad503ae0758113137626fc082845b0175044e06480e9138104164d989b50dfe23e44dc89b104fa12bc40a844d0fee26f496f8f6b13760fac41140eb936626e439180eb02322702075c9b5019226ec31d93230fee3dac1f58dd281d3172c4d989b90dfe26fc29c89b511f21b0c26d91b921f226f41c989ad0b6219249ba8f9110d621b4425882b063204a206fc9bf137212bc2e586ff13660fbc12891b91379035e4dd80c90a722702064c0c50e39031e4c090150af6138c25684b3103e0d72062c0210029030e4e08015069626ea060d24b047616aa05dcf7d136102d67a28879078d02ce059849309363c82059cf1f092a3ca2052c32902a902769f385d881370e8c1e340958dfa1a7c1bb408584560abc458808d050e00a2041c2ef0e210206444937f245901fe5b98ace80b7003c4e1404380b615a40218071847648c2035c5bb033a08cc122901908ae00a202dc043249608ec577405185060e841bd4043973a01ac5bf804316e23ce442a87f700b62e544b88015062a217440c885310021af426d8915149a12fc08280511756160486f9109252e3ddc28e82c50932074c0f4406b80d614dc5ca406b80d62e740218b712786210c5b1801517464bcc42e881910aa202c3fb80711f1e2eaa038c0430b2a213c0fd406b80862dc45ce8015069e210c3758b6300862dc431b8d750b822eac033884f1715019e26e80ec80bf13cc89c40438086049410f805f173a02d47ff8ba307c23d6a02fc043024a08ec2b4405b973a0a3400a4051973a01367c780148093103c6e940438aee1acc2b48f5b0c8a39f41218095002a2e72020c045259500ee35d851b0be900d67d082f8802700ec8dc83670e3e00d45828391233a1bbc00986a11822306a01dcc210076010400a8c1a808300d41a58b04807700d45828eff17ba0dfc01d403f83ba2bf201dc00f16d5004e60e8c2312a2254c60f86490c2200d458280131842005427e929310ea45a417381d710b60ad41ea4035801e4e72009cc1d0e3e003c1b38b6b1102087c1bf923117b9)))) (q (q (q (ReplayFast.packedGroup 6 0x2f66ac8621017a3b1c19785ff033502f612588f51d064cf4051c1731e8a38548408e9880eb0284249848d013e149c21680751e0a3bd41ef88e1006650442f0800100d21cf47dd82bb0c4a3b4a03ac487091a124c03a86010a4e060433380a326fe018ca0340a38a4e06040528487091a124c03a90ed0d661abc37886f90a9e16b40fe90688143124c24b848d0936121c6b48f0f1e4a060403a852711ea02940508e870c060e3c0b98f451c32420474e40a18d461a9c9bf832f0c0d026604c86251c7102661498299052a36ec715807b808e03aa03cc2bb00ef189471d40758a4e060447084291ac200941f182c880df0cbc940402b8056059200bc00f002d01ae5b9834f081500fe035891100de1c7c1e18549007d01be38f83c9031201ae87c91ad0e3e36c44e8825b04e9012e15e8281207e0e62005c3eb06b5002603780090dd201bc35f86b90016012c0078f8f1239012e00788f2801701bc35d81230d721afc1bf800b12724dac490400b86fe01bc35d812307c201bc35c8f8f12910026004800b001e012c96a80c500dd012e4868387118d002e007800a80530cc42dd9067026e15e2005c02910aa01ac025834b0e46202c03a81111f8a496400540758b761ac431d87230dfa01dc03a8079028e01ec1f380990366157c6df409980f6189445f407b828e492c2dd863b12ce18a409186d103d245dc18b406b98ba012e48a8387119d00a61a58029001e077a014c00f11be0e1447b400b80ee01ec0054009801200a4025800f052e4b52025c06f002a012c463800f070e2432025c06f002a00a414992530ce2214c79d800f0096191c03588f3123a04ec47b8099048648c480c80e906bd01ae02585bb00de0054014829324a619c496b809925ae090c918819d00d63e4c8da40998516090c0a4404b805221543dc804b001e01dc03c88f3123a3e941b688f680970dfc1c38fa5115d00a60378015005223ac929924b0d622154405807700f6012c4738e4f11ca026447183390e361c94477855911d1026603d807710aa202c72788e50fca444c43b88e880971ac442a87e50096238c88983ab11d1012e2dd844f0ae20654165817d22e500a61c2800f23b1002e47e8e4f1209002603781c1037e00841a981c1038a002c037834f00ee002409e80290132012c05182a5017a028409240bd80ee01ec73990b71c85028e03b80791cde42dc71b40a1805211cc045808d0512189471e82850896052c104409980de01ec03c8e011c120a94312812508e602f2025c13302ba3a4c73c81d901b203f473081a903fe006407f8dad087208fc1a382cd068900a6037834f00ea376a004c1c1038a0c5404c80090142028c03a815b005242dc0258db9027e1da43d282d71ba1012e01482d300de0d3c03d8f09035201bc1a780791dae01bc152862520ba0492014c67100ee01ec03a80791ce639bc6e086251cf639c483e86770bc639d2005c855038201bc005804b008a049432282ae8017208401485cb0ce2002c08a835302360084078411b8256005e298801681e304c4312806f00ee01d408d80f11b820a94169812523220a14189411b8ce201dc03a8907025e150c08d8dc11cf6178c73886771ce9046e08d8ab8826301dc03a807912fe3734737813105a6010208ac07700ea01e401181ab025e0d542a1828912fe373473792750bc63984747400b805201bc03b807b00ea0d4c7398dd724f601040ad800a805301bc1a7807700f61ad42ee834d05da500432b8231043e25dc2e881230b5e1b743568029022a39ca014c6dd0d6a03cc1f28028838b172c037807700ea01e406288df06fe236c2ee834d2802195c1078dcd1cde3fdc09841c1828a003c486837f00422502075c47308c901be037854903b901be0e080eb03ba003c2a681c503a201bc2a2888480df074403d85450a72253c87c806f124907468a281d10176042c45241d180f601dc727880d0ff245149b49256838b24141c388bc81d707044bc896b001e03ac1bf80d326ba25ec87c800f125603ac0e2895f0a6614f4009888d021a45120e2c0770b1620142a6888c838307440ee81c1001e07142a6887a838b0e1c2a680ba8383003c87c81eb038a14e40e088d9114a22ec9af88a8838301dc03a81e7021607043bd87f912e20e1c48041c5838a03aa0f5c00f0e3e07ac92789a483d723f41c388b683d301ec03a8de71b95077e1bf838111b507460e881dd801e234c1c3891883a3003c36681d1114a0e0c88888f683a31b3488892d6838b0e1c46141c3801e031451241bf801e005414980211449060e66b8ccd0cee337208cc32d0c66056c0c181bf0e46025c8c29209023106fe1d38e4a8233046413c418387da1c8c926843d0cbd05be0c1816e8377003c1da41b5802a0ed20d9c62b185e18ba0d8c5bd248905060a08afa835b333c37e41a5977a211c62d41758a222a5c2c0817483374dfc05286ac832f0df442b837a8327003c5be417b926a0e147f34177801e2b6a0bac57b15590426030800f006a042452c416b80c2003c01a810914b2055e6fc8abc80c3018450b8a0f0c2e10320a9cae7002a2ba20a7c35505d505262dd8421215d050633488dc827b003c235413b871a4d92094c6bf26b5049e0af831c823307740a7400d81b60032052c0f90149045e0218ba8822b1a74422411381be03ae0758b950722) (ReplayFast.packedGroup 6 0x2f4489741238d661ad4095411186ca03f2037c43101fa1be437886f719623554019811505460444679818104d234e40668d5d0d621a6c34c86af0d661ad43058d21128a35b40378d2b2136046e18a840a80df1284357895500de012c68281630071045635986b5030a04aa088cd5d02be34e406691210e7a08e46b5410b8d361a649b841098d621acc1ec846d082503f607e84371a7903fe15a93b921fd03f607d8d2d1946351c6a291010e7a1f4490084311a7d03ee3788fd681f300cc0188d0c81ef1ac4357824881e7325c0b08cc481e31ac435786b30d6a33cc0358cc281d304ac15140dd82161002064c241249500460088fb8816f1a8435291170e12447a008cd8900220d9c025800f060a00441b3804b001e0a5c1f9401180964674206871b09523e3c31c83c3075a0ebc6d880dd02820bbc2e48267002223841ee404b81920d2c0078a25019202dc0258fb8819303240078f8f036902de7c78015016e06ec05b80c99f1e0054007829715b502de07480c9016d03a61a5865c81931c6c1d280c91f7102de92580e90d6202dc371871b0a9e3e3c9a784ed0b763d8437d86d70d62003c2eb86ad04223112074c3350a1a374a070c8f103420de206cc175152e06f455040c983ea1c42052c193070e2a6a03cc0d5091a01e201dc6490c2216c418a80bd00764a4c0648fff09fa216c178882d0e6a3fc490993450916035405240bd869e1baa004c00904ad02e60048198816b002481740b38012050a054c009049d029e0049030814b00248bd40a38012411a050c0090e55027e004875e8133002480d40838012206a03dc0091fbd01e6004875c80eb002416d40659ae2063c01c405b835e348a026cdf1081900a60148d98808f1bfc013805b00ca011c14b834b06fe01345f3406580b6009c02391f5052e2fa202dc00f0ff5012e6f283a50d621c6c83386350b761bf4826857903fa020a023d1f5001e2e34007862d001e3e3c1a58015170d009e004800f171e011c5e082e3004e31bc29c85490a9a15146208c65140a30648f586cb0272136c0868f7910e61ff42c1857f0eda1ecc401869702ce05a41918f7f0a3e032c16085ef0e5d011e0078047171d009e0138b1900960d2c634404b802a011e1bf802117d5009e0078b8e804b009424d848d1e490096791848f1e51007e00f829b053e349200fcd070532342200cc04b00b6019424984970526009c21886250032349c6988075052a01ec6874019892e121c24980270862011c03c8329065e06043128621004a00647fa93cd003e0b1c05c80af12620f1c340907680f3125c2438493004e10c402381810c4a188401280191fea4a040a881551fde148c03b80af01720dec1e38681028202b410c907680ef1bc41e340198526006407c80fb01d601d4356402583021a8c37683330a524a040aa8889004a01dc37a80b480ef10dc2b2850f03e6153a03accbd1a4e0a6469840478c4a3b841498ed11baa0a5403d8ea6804f009c2188efa804f06042188ee9004e006407c80fb01ee03bc7408e13008e0ccc2948f4521023a5a023cd5705261ab43118edb0532417c6f0402788623ba46ab81811fea3c540138075008e23d405282c702aa3a0474b8315065e0ccc762907b0f1a384c76d830b0c463ab4356829f09ee378423d8566808f10c47748d570526148c29480771db60a6414a8de11d5a011c0e640778a52148c0c08ff50862355c31182cb00de086c1ba92491d023a5c840812b1c2501d6218853103023fd478a8d5711ea029416381551d023a5c18a832f06663b1483d878d1c263b6c283934c804f06042188d57004e007403a88830a6202940aa83330d1d01d6218829300ea148c29480771db6188c21b924480ef00746ab829305320a546f08ead1ffa06c44134075803a009c0c08ff51e2a23d416381551d023a5c18a832f1d8a41ec3c68e131db604b49248d9280df076c496406580b6012c24b849b00de019424b849b08623bac3ce849b092e10c4781848700ea126c21884971e063a6c1a992811d0a0a4c8408e1712de378c14f90d11d5d01d62d380e1077e073c26b406f886202ca032c4311abd016e02584970936016c2188e5c80b7012c2498e550096125c02d80991c7d016e218804b8926125c246849b013e012c7228e5f1cca395c02d8def00ca0284019842d1ca501960c283df19de238429285210a621884079923f1b3a0c1c71693871b7a0a6c03b405b891a126c73284971cae124c72f8cef013e00bc02d80a111c2188491f405b805e040c246849b1cca125c72b84931cbe398c031809f014e02a403780751c4a05bc03c88e1085a14c429b85390a76019401c834f002a374c0848371140e2794837858500b501e62f086011c663efc7d7807880eb00bc03a80a18bc21804719904b00f101be70f86251c764204712806f00eb23840c58e63085a14e46e9816b077e4932037c5e10c0238cc10382bb0f163f8c140836b07723932025c497091a028403a8efd1e3a0604037804b10fa23d478b8e8301460c5419786251d8e1e3476e40a391ea028c741404b9e3a060424684971ab2029c29b80bd25023a0c31093cd01f205447fa80b91e2e053476386251dba0dec103836b01a6161402540bd9ab20ca431093cc80df060405e8d5900de188486e93cc80df148c0c0806f086603e410c8625032d)) (q (ReplayFast.packedGroup 6 0x34a201ac00d000e1ac4357801b1ace007c13486b30dee1ad404782ab1e660d6406380318256335a00fc00d1a82006e00d8007006201fc037801f00470d4c799401f8526007c04d802306ca1ac435786b30d6a01840b58cc71f3a01140968cfb01de05846704023805a1ad435886af006a1acc1128c870cf2008c1ac80c70129008e01686af0d621ad401a8225190e19e43398d3b059e099c01183650d621abc35986b502d64e1c666409b9a72344c14a8d2a80df01fc018800d00363dc400386f706a63ccc155808f1a72344c0378d2a812b1acc4a58ccc811f1ac4357802d1f8101fe018827680df426415987450f4a3d02018c01b000e003413480311a5a09a46a2802d04c208347b8867900de3e3c149869b0dee377c1528cbb1772250a037c6af0d62321c37c86b30dee1ad41a892631a7a12140d3403184d2083400386f113a1006e00d82691945006e0038cb1005a1abc3588ca1001a32b433c8c87130e1ad401a80d50dee09dc64e807f276a089415782ab1d1a3ccc65583d7065e12246528c99056e074c03a4007800e32c4006808f0036001c2f086f71ace00c46b686011aba10fc6a2826900dd023e00d8007001a023c04a86011ace35b4018c0311a2609a46a24031806219dc15c829d0da50256006808f04be006c00385e10d621ad46ae9317087e0d44689803121fe1cf43e889131aca1894085408f800e32c2037c2af1a263a3401890ff1aca418c7ea401b9a72001e00d800704d234b200dc01b000e32840068d350bc234249cd874504ca20cc04a401b800e32840068d35019e17843398d3b0c0234c421f848b003609a48818d09273600c439f91050e961e146998e8d1972189400f8226803734b4003c5e1001a01bc00386750cf235a43008d41001a356421f8f710d621bdc134807700624264882873f1ac21d2c1ec8e8d197e0abc90c845b23a2006a003c06f0bc20034132808f0572026c13480951ee2178441788350fa21d1c0349099000e01dc68a883d0c02343a04dc08f05721784037800d04ca350404d8d47105e20d430087d10e8e34fc9c080071079023e2f0806f001a0994047409b8bc20252047cf71011e025630d80150c31023e418903280ef34441348d4080df099435786b5001a32b433c811701aa178412586b100de012c5ea80150c322f2441886e90f46214c3d8885126c501be0068cad0cf21ac435786f70d6a186c643882f0fa2328c1348c9d00fe4ed421682af19523a344898caa805b1a6c37b804b069e101c7fd401b824a1ac434c86af0d661ad4832829f03f23f048f48cca801b029c016869b0d321a7c37886f70d3a10c421b806f01f2023c25082cf0036178400682af0556036c05f8d7b0c4a0ecc04a80ad098a169c2a583c70dee00b405382af01b641e403b407f993a173465340778d621abc35986b5024a1d6403580f301e1003621880f9011e006c2f082cf094200b421b806f014e1be4358869b0d321a7c35786b30dee1ad434e800d23d235ec1d9809501c6120c04d919b04ca03dc13b853b245601dc80e806b024a01fc6638ccd198a0a7c1ca409b81f200347a6808f059e1bc42d3809b09a5038e21880db017e02b42629060815b1abc34e80ad069e4f1c09040ad8de203dc91581e303b60f1a04accaf1ab634dc6da8d62801b03e4047801b059e1284323802d0dee02b48608095001a007a04ac0a70df21ac437886f701c60d3c0848f3f01d60e2c04a4109964e185c59740eb8d621abc79f801502a60e3457540e38d5e092c34f86b516622b841328ae905c6038c1c58377064902b6047843101f235ec00d401f803e32e465a8295196d006e16780a7005a1ac434d86990de21abc37b80ad04ee012c387832b1e66099c155862f00363f04075801f1972042465a408f805a029c21880f90d321a6c30286af0d621bc4385808f0d661bdc35a862b1e6644741eb80c702564a4207cc02d04e503ce0798038814f00b4218843700de35546588d391aba43fc39e87d1014e144409790be814f32c4016843700de34e487f873d0fa2029c2188d5d086e35541e686af0d6635ac24b8419082e146467981e301f20b44269854f0302351207cc1e30bc21a6434f86f102221c2c166833b046e3ccc91c40a79962029c2f080f9086210dc6ae8d551a720f3406690990e7a1f4420c812f892e35aa07cc02d1a25029e01680a71962344c0188d4f0b4e341421880f88217419469540a78de21a64387802d0216449c0568cb11a72344c6a78d6b1ada033401882b703ae126c053410b8d361bc434c870f09761bdc4cd85e308b600b46588d391a2633040db9218821332548328cb681f3072469c82b7019a357403480a70e8a126424887a51ada359483986251a5501be07c8ca7007a3272027c0cd014d00b634d86990de21abc37b80fd00de013c215810904d2182c085840d022212844cd870f01fa01bc13486990d36013c215860b02161abc20681110d6a1ac408486f7044218bc0978cb1054a33040168d211a720ad40668d5d1aca124462c8d6b1a0a072c053412f8d5e1ac435a8035070e055a088cd1b23f1042e07e806f04d21a6434d804f0856182c084804b0d361bdc264862880df044407e806f0862087c35886af0d661ad41a9810b04d205ac097840d025604c666a85e9199104be6ff86b50d621abc01a816b0096) (ReplayFast.packedGroup 6 0x4c1c387fb000e0d2c5c3400780260e1c0038b8d008e009c2a685450a9214e405d8b69022603745bb40078b96003400480068027004c555801986ce00fa009c013001a001c3fd801500e22a92009c00d0042001a006c37f2581002600480c5154900261c380c5170d001e5348387169500160078ba08003000437886f70d0a001c002800d04de0022006c001000a10d498b817f0df21ac437886af0d661bdc6a2816b02e206b2004c005086a10ec000800d001235b2006c001000a10d498b843b087a05fc35886af0d6605ac13681710222060c663875b19a500260028d5d1aaa344c136893d1a41001e002843d000e0004002843b086a35446ae8d311abe33b46ad8d59004a19d415c805503aa03540518463001232f2003c4152456001435786b3087600342a7818d000d0036002843b0de21be42d68007082a000498b922b0d321bc438580050d5e09b4088840d014a1334374885d0ede003467985191ad5001e0008d4719d2350c6a08d451a7a34b415c81d501aa02e2000c00500261abc000818d000e1acc35a8b72802700040098123000a000413680070df21a6c34c86f10d5e1bdc151843d086a10ec87181310819004e0c68004800f0004002800703ca061c00980190d66012c00280630d621ad41a782c3185628545d08bcb021a05b43b8885e803300040038d6b00320ee46a740138002001c323873b1e7e004c00cc1d7000a09bc1368d391a26348421d843d086a0adc02b82031aaa359c6ae803d01aa123403c83cd01323ea40508fd9242a0394679831520e9004e0008f8b10ba1dbc003800d800a10ec002818703ca018c358869b0d321bc435786f7087a10d434490e302d605b40304007800a10f40008115000e001437c86f10d5e1acc37b86b5086a06342a78689245604cc0068ccd198a336466b8cd50546165c2958679069e044c81c8bc4801b1ac435786b30d6a01ac93b8013251a044a003c0050df21bc421e85ac8003001435786b31a5a00046a2843d086a10ec6a08d3f1a7a035433c80730a9e144472087d91fb61e943f6884d08b6118c65d809305260b7a000cd451a5a03ec6a080d5000e165400286b10d5e19e421a843b1a7e34f4245852b097200043f6826b1fb6342c1e985cd0bc200b464340078dee4232002c01b001a014c00380050ce21bc435786b30dee135421884370d0a006469b8d531ab6033401983cd22021cf439f87451fda1d8c3d28655003e48ac6788ab3030a062c66c8d0301ce049c0e3926727f2028418a8d4d0d96145c10082e905a2099c8658d1f03c20ad41058cf7061220dc289401f9a6e41e44288d4c80331bdc3788685086e10c426884d50ce21abc359801f15661444915813320f200646978d3100660f3424b84170fb61d1c03480cb02f233fa00cc019092e008c6a490bf20c64402011c497019a075c15b80b4803303340298d511a9644040eb82b71fda37d400c807a803f1bdc3788685086e10c4338815b030206140c58023019a007c03687430e8a1e9432a802f19da335468092671a960b4486581e100b633d2017c06d0e8a1e947f6873d019a014c24b82630472338c66f81cb24ce3ef4675831119c9007e37c86f10dee35746aa8cf3003e0a8a011cd2f1a62339c666801f892e146401b401b81fa001a006ccaf001a32640ea8007000a1abc359801b1566056c21884371952329c28c8497217e1f5c7af93df23be325a00dc00d000e10c4915400d995e328400380050de21abc35986f7001a2acc28885271952016424b84d5086e1a1465390bf20f21f6c65282b703ae027c0688c9b03b617da006c1811945001e8008005800a0d940114005801a1acc35a80050062001c00680050d621abc0b58d66800f003400380051a3a007c00d85e10246335c35886af0d661ad4017811b01fd001600d80050cf2008c006801f1ee2001c37c86f10d661bdc35a8d21006a1cf4034802f01d100d615a80531ad612340598ff30106353c67c81d5246e33ca011c00704e90016011904900461abc35a8117001a007c7b8801b000e1ac437886b3006a0ad41a98365078e0b740b2838b0f460b8c7f68ff1213201a4002802f1d9a4b2436487a90f620c84814812b198900d67b88d1d19fa0d9401a80690e8e1fcc42c8d1e8047003400f8f710036001c35886af00460d4c1b283b902ca01bc14980751a320adc16e87a31fda01a401ac02f006901d635886b5056a0b743d18fed213201a40178123198e3344282831b1fde330a037cf7100a60b7c3d1879f1fda01a40178035056a048c66b8cd10166336201ac6b30d6a04ac6644023801a007c7b8801b000e000415a802302b642b2011c6af0d6a045c37c86f10dee048c0d6802f070a457a00fcca306ca008c35786b5003e045c00d8007193e0ad402b800d195a03543598035141a012c03b806f091a01fc79f81d7070a01d203fc035000e1ac434d86990d5e191c303807e80df1abc01a86b100de01fe0b58cb080ef28740868c3480df007c01a8a0d0096001c358869b0d32181c65886470e760b0c6444035806a062c6514035803e006c0038c9f056a015c0068cad193602a465740238246325a00fc01b001a32b433c8cb08037006c35986b5003e04aa00dc01b003f0d94696401b999a1ac435786b30d6a01ac69c4007800e003400d8d35003e01dc01a82950046))) (q (q (ReplayFast.packedGroup 6 0x21ac38187050afa0e2c3298112804b48c410f828b0c860004338804f023e03b2005c00b052e008a005c80b0fca007c003828b001600940898559032206e4895837b00a2443c35483a3008240d480880be804b202c00f8007259e14dc022401f842a48c4145801f005e4cb401286a900ae1a32012c01f0ce218e40178021265a139c2b780250516447c0ce903508ae249c83884cb12b2230405780b101b643d401a837d005600cc0d181591026014a00fc0b700b6067400f8457011100be02d86390ce20094145911f033a115c8f184cf20e2021c05880db21ea230401785fd087d016e14586a90b8e0df40d1822a805713b436d802a80b3191c272405783460df200bc387002d00c600780310516012a018c0310e4618fc84584ce80631c8c31f8df280030004018401b8002006a02ac00117c9014e0008064809f0004206404d80020fca025c001060901260009024808f00045b9404580022e02021c00117f101060008b64807f0004541403d80022ad201dc001158d00e60008a36806f00045aa402d80022d02014c00117b5008e0008bac802f0004539401580022b2a005c001149d00260008a9e800b000452f40039522000600480030002001499c8723002a18fc14592ee800b0054000805d0096002c00080170a6200a401192a9000900a62a3800080470004013800f00162efc374885d1032431c06080371531005e0108002802b002c0bb40038006002683380008007003c00583b48003000c1a5800b0012012c007867d0d7247240018001002a44bc7c283b4802b000400592e08013000c1a580150002012c0058387157e1ae4374885510a61eac3d8804b00020e1c001800b001e42d47778365076a2afc31c8039051648c452d821f00e6279c95692c90076040c003821509960f040c7853b071604cc00440158002002c1c38a8b0696000e001801500020e1c5144015870a0002001c0150d7e000437480032496087c897810322ae003c2d588550fee374c1f58f6b2452001c31a924b048208bc0078a2502f6040447d40158006051430e80008013000402581290059000e000800b14610006007800b00022b6c007800b00022924147803d0d72012c31c8003002a00e40044015801e008c85a80072532019a004c00b001e2cec02181130076001c7c5801510aa170408387e5076a06745af86e11ff1000e01e8f8b0016000400783ed0012215442e87f7103200a4995832d0bf21f1408990570256000a004c001001e002c4654001869600f400785db0c6a00040118dd307d6152c24f8f8a8003003c2ed803d02263e2c42d8735001e289400485690c6a16ec0648f7d1ba616fc00b83eb07fe4c1c2db800102f500262dd86350e4622fc32880091b360b5417e80e10bed00f6025800f083e012c005834b000900ee35c8f8b10a63cec449885d1032215440587f7001615f48c692a52452496c187403980420ed2001cb6d16be292405d91c922e214042318002806f002c2c0930f1ede29f42578aba805b002c2618bca803f0674145802e802f185432487010b9d005600586e3022e2e6c2f692bb020a2d3a005c00b024a087c00a834f017a21544108977001e00b42e58353018a005c175801f007900b600a8037005a0d3c00580c51086298c1c3800f168900de01680bd10aa20841a7800b006e19b410f8124806f003c005837f070628fa016c00f018a49ba014c35313cd007e4bb91188017070c005808d003e00dc02f401f802a00a4062801f004e02f442a87f7000e49b4181918c8053031400a80bd10aa0d3c00f865b06fe00b4014802700960c044f18b530076053c88c402d8386002c0458029002a1914263868305a617da005c029002a02f442a834f038600b437a8645055e0b4c156821f050a002c7b4402d8052152c00a83550096007c18080c5047a0bac20d853b099a0794016900924e900a6013801f060200e41bf80c5005100e600f8015017a21541a7865b043e0dfc0e18039070e48c45324039802a02f442a87f7231a001c27f84d9227100a6014813c806f0a24398401f802a1b8c00781c3017a007c02180390e4a037c1a9804b10ba20644298f3b018a047401d803707160f040f2803d04ca256c89c80070b3a15f44c486771dc500f65a88383149500de1a784fd253a191c01b4039801e00541a7804b0dc6400c1c5839f051a08f406f8007253a047200fc64506a6003c39193af02320ea41d3801f097a235c2fb8682806f41740034031801e00c2000c00107f500d6000909e80670004876402f800225ca015c0010d5900a65a38a65021a28f2013c545009200bc0148015001e009c1da4029801e0c14013c53f0c6e003c0008049004e00d42bb91370a8e0fc437e840300560eec019922d00523fe41f9403389d602141f9402b807200bc20185310102204409081a51dee391c07a802b015600cc21e8f0b1e2219e47714033800e04d46c791fb03ca0d8c019874f033e3b8c15c864b009d009e01a802f002a100c40885311ba62efc0038577043a009c42a880b001e431c7b784ab08fe11047978a98806b012c0614031880a2e7a017c00f0a62151c04b402d81b20e1c5c24029808a010445a40279f163cda012c21501ad008e00083aa803f003c04e401b8c8e1924026401380023d1a006c3ef0ba60bca003c00f000d00263918028800f) (ReplayFast.packedGroup 4 0x7c026800b06fe001c01480551081001e007804d003e0094002c017001e008c1c38014800700b401780030602012a001c03500420e1c0028011002a1b1401580030516006c01e8301004a41c427285c10cca01f4003819d071623c4220803320221f9c8878012803700441c38035005618e400a828b0036008400286c520e248c4003821f071646aa001c003006900a606984af005100ae007802b006300c4026402b801e007e08b83870075005e00b800f0091005e00b802c803b003c0254017801e0a5c00b8036800f0a2c1bb82fb05fa4ff42ef84a506f6007c003802b003a0234104401d8122007484a400785160ddc17e85df06f618e44978007099d007e145837705fa0dec2ef80af010e24bc00f88c0805f003c00540138086043c01f400d8a92003c02680038a921c940208003002600fa001c041001e1524005802f0e4a012c00183bd00720012001c7af0ffa1eb4412802f00ba48c40388003043e00340004041801e15241c3800a80734b247c2804a806b0e141c38038805f003c01785490a96011a019c01510e21c1402c804a805f01740078541009900b6007804c800f1144003402b8342001a00fc457000d002e025800b0062045a005c63905160a5c011801b004200b4362801f000e009427285c10cce19940ce84410016)) (q (ReplayFast.packedGroup 1 0x3c016800b000614c4002800109ca191c00f8387007a002400a803f095e0ff2000c00d0002001600780308003001400190670002009c027800f0a62) (ReplayFast.packedGroup 0 0x19002e003400e8003004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27397 : (runProg 6 (evenMask 217) (s27397,get4 s27397 0) p27397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h96 h100 h108 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s27397 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z4878,Z811,Z811⟩,⟨Z1743,Z5744,Z1743,Z1743⟩,⟨Z2658,(R Z7108 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z268,Z3994,Z268,Z268⟩,⟨(R Z1049 u53 53),(R Z5009 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1974,Z5854,Z1974,Z1974⟩,⟨Z2912,Z7377,Z2912,Z2912⟩⟩,⟨⟨Z436,Z4279,Z436,Z436⟩,⟨Z1288,Z5266,Z1288,Z1288⟩,⟨(R (R Z2160 u44 44) u58 58),Z6322,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3231,(R (R Z7752 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u108 Z582 108),Z4702,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5388,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2407,(R Z6783 u28 28),Z2407,Z2407⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,(R Z4921 u78 78),Z871,Z871⟩,⟨(R u100 Z1794 100),Z5772,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u117 Z2757 117),(R Z7185 u111 111),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4057 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u30 Z1090 30),(R Z5028 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2013 71),(R Z5986 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z7491 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z481,Z4315,Z481,Z481⟩,⟨(R Z1364 u28 28),Z5298,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2217 108),(R Z6442 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3304 126),Z7822,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z641,(R Z4750 u78 78),Z641,Z641⟩,⟨(R u96 Z1581 96),Z5407,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6889,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),(R Z4942 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,Z5795,Z1871,Z1871⟩,⟨(R u126 Z2815 126),(R Z7250 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,(R Z4094 u78 78),Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5048 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2062 100),(R Z6094 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z3029 57),(R (R Z7595 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z515,Z4399,Z515,Z515⟩,⟨Z1388,Z5325,Z1388,Z1388⟩,⟨(R u108 Z2280 108),(R Z6550 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3353⟩,⟨⟨(R Z674 u46 46),Z4797,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5487,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),(R Z4965 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,Z5820,Z1931,Z1931⟩,⟨Z2859,(R Z7280 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z369 71),Z4210,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z5206,Z1235,Z1235⟩,⟨(R u57 Z2093 57),Z6178,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3069,(R (R Z7690 u28 28) u88 88),Z3069,Z3069⟩⟩,⟨⟨Z551,Z4598,Z551,Z551⟩,⟨(R u84 Z1434 84),Z5368,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2339,Z6654,Z2339,Z2339⟩,Z3415⟩,⟨⟨(R u71 Z745 71),Z4858,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5549,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7016,Z2613,Z2613⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z4884,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1752 100),Z5753,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2662 u116 116),(R Z7131 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z286,Z4014,Z286,Z286⟩,⟨(R u117 Z1056 117),(R Z5014 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1981 7),Z5861,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2930 u88 88) u116 116),(R (R Z7395 u111 111) u116 116),(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩⟩,⟨⟨Z452,Z4287,Z452,Z452⟩,⟨Z1322,Z5274,Z1322,Z1322⟩,⟨(R u108 Z2173 108),(R Z6358 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3255,(R (R Z7757 u28 28) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u108 Z590 108),Z4730,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5392,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2412,Z6811,Z2412,Z2412⟩,Z3498⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z888 u20 20),(R Z4927 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1817,Z5777,Z1817,Z1817⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7200 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4063 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1121,(R Z5033 u78 78),Z1121,Z1121⟩,⟨(R Z2024 u111 111),Z6002,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2962 121),(R (R Z7528 u28 28) u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4338,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1370,Z5304,Z1370,Z1370⟩,⟨(R u108 Z2225 108),Z6474,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3318,(R Z7831 u111 111),Z3318,Z3318⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4781,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u96 Z1585 96),Z5415,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u108 Z2499 108),Z6893,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,(R Z4946 u78 78),Z915,Z915⟩,⟨Z1899,Z5800,Z1899,Z1899⟩,⟨Z2830,(R (R Z7255 u28 28) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z338 7),(R Z4102 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z5055 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2069 100),Z6118,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3033 57),(R Z7615 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z529,Z4419,Z529,Z529⟩,⟨Z1392,Z5331,Z1392,Z1392⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6570,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3372⟩,⟨⟨(R u7 Z713 7),Z4816,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),Z5496,(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6961 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3881,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z998 84),(R Z4971 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5827,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2865 117),(R Z7292 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4227,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),Z5220,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2117 121),(R Z6194 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7712 u88 88),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4614,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1447,Z5374,Z1447,Z1447⟩,⟨(R Z2346 u125 125),Z6686,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3428⟩,⟨⟨Z773,Z4865,Z773,Z773⟩,⟨Z1706,Z5564,Z1706,Z1706⟩,⟨Z2623,(R (R Z7034 u111 111) u116 116),Z2623,Z2623⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4891,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z5761,Z1757,Z1757⟩,⟨Z2667,(R Z7136 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4031,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R Z1070 u69 69),(R Z5019 u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),Z5868,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R (R Z7450 u28 28) u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,Z4295,Z460,Z460⟩,⟨(R Z1339 u94 94),Z5283,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2189,Z6382,Z2189,Z2189⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R (R Z7766 u28 28) u111 111) u116 116),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z599,(R Z4740 u78 78),Z599,Z599⟩,⟨Z1569,Z5397,Z1569,Z1569⟩,⟨Z2425,(R (R Z6846 u28 28) u116 116),Z2425,Z2425⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,(R Z4931 u78 78),Z895,Z895⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5782,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7220,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4078 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5037 u78 78),Z1129,Z1129⟩,⟨Z2045,(R Z6022 u116 116),Z2045,Z2045⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z492 u78 78),Z4358,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1376,Z5312,Z1376,Z1376⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6506 u88 88),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3326⟩,⟨⟨Z654,Z4788,Z654,Z654⟩,⟨Z1590,Z5466,Z1590,Z1590⟩,⟨(R u57 Z2509 57),(R Z6898 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R Z938 u20 20),(R Z4951 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1905 117),Z5808,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2850,(R Z7263 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z342 7),(R Z4114 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z5197,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2073 100),Z6134,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z3047 121),(R Z7645 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z540,Z4561,Z540,Z540⟩,⟨Z1424,Z5335,Z1424,Z1424⟩,⟨Z2295,Z6602,Z2295,Z2295⟩,Z3378⟩,⟨⟨(R u7 Z720 7),Z4823,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6982 u28 28) u88 88),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3642⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3885,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z4976 u78 78),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1953,Z5838,Z1953,Z1953⟩,⟨Z2878,(R (R Z7343 u28 28) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4254,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5233,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R Z6222 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3200 126),(R Z7736 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z574,Z4631,Z574,Z574⟩,⟨Z1485,Z5379,Z1485,Z1485⟩,⟨(R u126 Z2382 126),(R Z6738 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3439⟩,⟨⟨(R Z782 u32 32),Z4869,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1731,Z5574,Z1731,Z1731⟩,⟨Z2632,(R Z7050 u111 111),Z2632,Z2632⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4896,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u36 36),Z5767,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7166,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z302 7),Z4046,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,(R Z5023 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5962,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z7469,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z469,Z4307,Z469,Z469⟩,⟨Z1355,Z5291,Z1355,Z1355⟩,⟨Z2207,Z6414,Z2207,Z2207⟩,⟨(R u126 Z3293 126),(R Z7780 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z621,(R Z4745 u78 78),Z621,Z621⟩,⟨(R Z1577 u32 32),Z5402,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6885,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3822,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R Z4936 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1857 100),Z5790,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7231,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4086 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5042 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u36 36),(R Z6058 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3019 57),(R Z7590 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z503,Z4367,Z503,Z503⟩,⟨Z1381,Z5320,Z1381,Z1381⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6526 u88 88) u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3339⟩,⟨⟨(R u30 Z660 30),Z4792,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u96 Z1638 96),Z5472,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2535 121),(R Z6907 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z4959 u78 78),Z943,Z943⟩,⟨(R Z1919 u69 69),Z5815,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u117 Z2854 117),(R Z7275 u111 111),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4119 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),Z5201,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,(R Z6158 u111 111),Z2083,Z2083⟩,⟨(R u121 Z3057 121),(R Z7658 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z545,Z4582,Z545,Z545⟩,⟨(R u84 Z1428 84),Z5363,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6634,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3385⟩,⟨⟨(R u71 Z733 71),Z4853,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z5532,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),(R (R Z6998 u28 28) u111 111),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3974 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5003 u78 78),Z1023,Z1023⟩,⟨Z1963,Z5844,Z1963,Z1963⟩,⟨Z2897,(R (R Z7360 u28 28) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),Z4270,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5261,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R Z6286 u116 116),Z2136,Z2136⟩,⟨(R u126 Z3205 126),(R (R Z7746 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z578,Z4667,Z578,Z578⟩,⟨(R (R Z1496 u94 94) u125 125),Z5383,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2396 u78 78),(R Z6754 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3452⟩,⟨⟨(R u96 Z801 96),Z4874,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R Z1738 u36 36),Z5715,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2652,(R Z7079 u111 111),Z2652,Z2652⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4881,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),Z5745,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2659,(R (R Z7118 u28 28) u88 88),Z2659,Z2659⟩⟩,⟨⟨Z269,Z4010,Z269,Z269⟩,⟨Z1051,(R Z5010 u78 78),Z1051,Z1051⟩,⟨Z1975,Z5855,Z1975,Z1975⟩,⟨(R Z2925 u116 116),Z7378,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z440,Z4282,Z440,Z440⟩,⟨(R u30 Z1305 30),Z5267,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6338 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7753 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z585 108),Z4703,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5389,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2408,Z6788,Z2408,Z2408⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z4922 u78 78),Z873,Z873⟩,⟨(R u100 Z1797 100),Z5773,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2758 117),(R Z7192 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4058 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1099 u54 54),(R Z5029 u78 78),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2016 71),(R Z5990 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z7510 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z482,Z4330,Z482,Z482⟩,⟨(R Z1365 u28 28),Z5300,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2219 108),Z6446,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7824 u111 111),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z644,Z4768,Z644,Z644⟩,⟨(R u96 Z1582 96),Z5409,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u108 Z2493 108),(R Z6890 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,(R Z4943 u78 78),Z908,Z908⟩,⟨Z1893,Z5796,Z1893,Z1893⟩,⟨(R u126 Z2816 126),(R Z7251 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4095 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5049 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,Z6102,Z2064,Z2064⟩,⟨(R u57 Z3030 57),(R Z7596 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z519,Z4403,Z519,Z519⟩,⟨Z1389,Z5326,Z1389,Z1389⟩,⟨(R u108 Z2281 108),(R (R Z6558 u28 28) u111 111),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3355⟩,⟨⟨Z705,Z4798,Z705,Z705⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5488,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u121 Z2547 121),Z6926,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u84 Z950 84),(R Z4968 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,Z5821,Z1937,Z1937⟩,⟨(R u117 Z2862 117),(R Z7285 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z386 u88 88),Z4211,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u57 Z1239 57),Z5207,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6182,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R (R (R Z7694 u28 28) u88 88) u111 111),Z3071,Z3071⟩⟩,⟨⟨Z557,Z4602,Z557,Z557⟩,⟨(R u84 Z1435 84),Z5370,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z6662 u111 111),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3422⟩,⟨⟨(R u71 Z748 71),Z4860,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5550,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2617,Z7021,Z2617,Z2617⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),Z4887,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1753 100),Z5754,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2663 u116 116),(R Z7132 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z289,Z4015,Z289,Z289⟩,⟨(R u117 Z1058 117),(R Z5015 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1984 7),Z5862,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z7413 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z453,Z4290,Z453,Z453⟩,⟨Z1328,Z5275,Z1328,Z1328⟩,⟨(R u108 Z2175 108),(R Z6362 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7760 u28 28) u111 111),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4734 u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1553,Z5394,Z1553,Z1553⟩,⟨Z2413,(R Z6815 u111 111),Z2413,Z2413⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,⟨(R u84 Z891 84),(R Z4928 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1845 100),Z5778,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7208,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4065 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5034 u78 78),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z489 u78 78),Z4343,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1372,Z5305,Z1372,Z1372⟩,⟨Z2235,(R Z6486 u116 116),Z2235,Z2235⟩,⟨Z3319,(R Z7834 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4782,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u96 Z1586 96),Z5416,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2500,Z6894,Z2500,Z2500⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R Z4947 u78 78),Z917,Z917⟩,⟨(R u117 Z1900 117),Z5804,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2833,(R Z7256 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z339 7),(R Z4103 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5056 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z6122,Z2070,Z2070⟩,⟨(R u57 Z3034 57),(R (R Z7630 u111 111) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z531,Z4535,Z531,Z531⟩,⟨Z1393,Z5332,Z1393,Z1393⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6574,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3373⟩,⟨⟨(R u7 Z714 7),Z4817,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5498,Z1659,Z1659⟩,⟨Z2560,Z6965,Z2560,Z2560⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3882,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z999 84),(R Z4972 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5831,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u117 Z2866 117),(R Z7304 u111 111),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4231,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),Z5229,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2119 121),Z6198,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7717 u88 88),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4623,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1461,Z5375,Z1461,Z1461⟩,⟨(R (R Z2347 u111 111) u125 125),(R (R Z6702 u111 111) u116 116),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3430⟩,⟨⟨Z776,Z4866,Z776,Z776⟩,⟨Z1712,Z5565,Z1712,Z1712⟩,⟨Z2625,Z7038,Z2625,Z2625⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4892,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5763,Z1763,Z1763⟩,⟨Z2668,Z7152,Z2668,Z2668⟩⟩,⟨⟨(R Z296 u69 69),Z4038,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1076,(R Z5020 u78 78),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5872,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R (R Z7451 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z461,Z4302,Z461,Z461⟩,⟨(R Z1340 u94 94),Z5285,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2200,(R Z6394 u116 116),Z2200,Z2200⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7768 u28 28) u116 116),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z609,(R Z4741 u78 78),Z609,Z609⟩,⟨Z1571,Z5398,Z1571,Z1571⟩,⟨Z2427,(R Z6861 u116 116),Z2427,Z2427⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,(R Z4932 u78 78),Z897,Z897⟩,⟨(R u100 Z1851 100),Z5786,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7222,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4079 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5039 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2050,Z6030,Z2050,Z2050⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7578 u28 28) u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,Z4359,Z493,Z493⟩,⟨Z1377,Z5313,Z1377,Z1377⟩,⟨(R u108 Z2271 108),(R Z6510 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3328⟩,⟨⟨(R u30 Z655 30),Z4789,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1591,Z5468,Z1591,Z1591⟩,⟨(R u57 Z2515 57),(R Z6899 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R Z4952 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1909 117),Z5809,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2851 u53 53),Z7267,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4115 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1186,Z5198,Z1186,Z1186⟩,⟨(R u100 Z2074 100),Z6138,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z3048 121),(R Z7647 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z541,Z4563,Z541,Z541⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5337,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2310,(R Z6618 u111 111),Z2310,Z2310⟩,Z3380⟩,⟨⟨(R u7 Z722 7),Z4824,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),Z5506,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6990 u88 88) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3644⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z3899 u78 78),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z4977 u78 78),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1954,Z5840,Z1954,Z1954⟩,⟨Z2884,(R Z7356 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z421 65),Z4255,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5234,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z6226 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z575,Z4638,Z575,Z575⟩,⟨Z1487,Z5380,Z1487,Z1487⟩,⟨(R u126 Z2386 126),Z6743,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3441⟩,⟨⟨(R Z783 u32 32),Z4870,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1732,Z5575,Z1732,Z1732⟩,⟨Z2634,Z7069,Z2634,Z2634⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4901,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u36 36),Z5768,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7178 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4053 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5024 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5970,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z7473,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z470,Z4310,Z470,Z470⟩,⟨Z1358,Z5292,Z1358,Z1358⟩,⟨(R Z2210 u44 44),Z6422,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R u96 Z3294 96) 126),(R (R Z7794 u111 111) u116 116),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨Z623,(R Z4746 u78 78),Z623,Z623⟩,⟨(R Z1578 u32 32),Z5403,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6886,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),(R Z4937 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5791,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u126 Z2809 126),Z7233,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4087 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5044 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2057 100),(R Z6062 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3020 57),(R Z7591 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z509,Z4382,Z509,Z509⟩,⟨Z1384,Z5321,Z1384,Z1384⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6530 u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3341⟩,⟨⟨Z663,Z4793,Z663,Z663⟩,⟨(R u96 Z1639 96),Z5475,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6910,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z944 84),(R Z4960 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1924,Z5816,Z1924,Z1924⟩,⟨(R u117 Z2855 117),(R Z7276 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4191,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1206 u32 32),Z5202,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2086 57),(R Z6162 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),Z7667,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z546,Z4586,Z546,Z546⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5365,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6642 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3386⟩,⟨⟨(R u71 Z736 71),Z4854,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z5540,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),(R (R Z6999 u28 28) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3975 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,(R Z5005 u78 78),Z1028,Z1028⟩,⟨Z1965,Z5846,Z1965,Z1965⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7361 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4274,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5262,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,Z6294,Z2145,Z2145⟩,⟨(R u126 Z3207 126),(R Z7748 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4671,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5384,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2402,Z6757,Z2402,Z2402⟩,Z3454⟩,⟨⟨(R u96 Z803 96),Z4875,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1739 100),Z5738,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2655,(R Z7097 u28 28),Z2655,Z2655⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4882,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),Z5750,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2660 u116 116),(R (R Z7126 u88 88) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z270,Z4011,Z270,Z270⟩,⟨(R u117 Z1053 117),(R Z5011 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1976,Z5856,Z1976,Z1976⟩,⟨(R (R Z2926 u88 88) u116 116),Z7382,(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨Z447,Z4283,Z447,Z447⟩,⟨(R (R Z1312 u28 28) u58 58),Z5270,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6342 u116 116),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7754 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z4707,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5390,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2409,(R Z6790 u111 111),Z2409,Z2409⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z4923 u78 78),Z882,Z882⟩,⟨(R u100 Z1799 100),Z5774,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u117 Z2761 117),Z7197,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4059 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R Z5030 u78 78),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z5994,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R (R Z7520 u88 88) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z486,Z4331,Z486,Z486⟩,⟨(R Z1366 u28 28),Z5301,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2223 108),(R Z6450 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7826,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4773,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u96 Z1583 96),Z5410,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2495,(R Z6891 u28 28),Z2495,Z2495⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R Z4944 u78 78),Z909,Z909⟩,⟨(R Z1894 u53 53),Z5797,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 Z2818 126),(R Z7252 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4098 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5050 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2067 100),Z6110,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3031 57),Z7612,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z522,Z4414,Z522,Z522⟩,⟨Z1390,Z5329,Z1390,Z1390⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z6562 u28 28) u116 116),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3357⟩,⟨⟨(R u7 Z707 7),Z4802,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5491,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u121 Z2548 121),(R Z6936 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3875,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),(R Z4969 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5822,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u117 Z2863 117),Z7286,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z387,Z4215,Z387,Z387⟩,⟨(R u57 Z1244 57),Z5211,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2099 57),Z6186,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z7695 u28 28) u88 88) u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z568 u44 44),Z4603,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5371,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6666 u116 116),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3425⟩,⟨⟨Z758,Z4862,Z758,Z758⟩,⟨(R u65 Z1703 65),Z5557,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z7024 u111 111),Z2619,Z2619⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4888,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1754 100),Z5758,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2664 u116 116),(R (R Z7134 u28 28) u111 111),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z292,Z4023,Z292,Z292⟩,⟨(R u117 Z1064 117),(R Z5016 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1986 7),Z5866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z7416,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,Z4291,Z456,Z456⟩,⟨(R Z1336 u94 94),Z5277,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 Z2177 108),Z6370,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3259 u125 125),(R (R Z7761 u28 28) u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4735 u78 78),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1566,Z5395,Z1566,Z1566⟩,⟨Z2418,(R Z6841 u28 28),Z2418,Z2418⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),(R Z4929 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5780,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7210,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4066 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5035 u78 78),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2038,Z6010,Z2038,Z2038⟩,⟨(R (R u121 Z2964 121) u125 125),Z7546,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z490,Z4346,Z490,Z490⟩,⟨Z1373,Z5310,Z1373,Z1373⟩,⟨(R Z2241 u111 111),(R (R Z6494 u28 28) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3321,(R (R Z7852 u111 111) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z651 u69 69),Z4784,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1588 96),Z5417,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2504 u111 111),Z6895,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,(R Z4949 u78 78),Z932,Z932⟩,⟨Z1902,Z5805,Z1902,Z1902⟩,⟨Z2834,Z7260,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z340 7),(R Z4110 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5193,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,(R Z6126 u88 88),Z2071,Z2071⟩,⟨(R u121 Z3045 121),(R Z7631 u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z535,Z4554,Z535,Z535⟩,⟨(R u96 Z1421 96),Z5333,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6590 u111 111),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3375⟩,⟨⟨(R u7 Z716 7),Z4819,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5500,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6972 u28 28),Z2576,Z2576⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3883,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1004 84),(R Z4973 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1951,Z5836,Z1951,Z1951⟩,⟨Z2868,(R Z7322 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z402 1),Z4235,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1265 121),Z5230,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z6206,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u108 Z3107 108),(R (R (R Z7730 u88 88) u111 111) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4626,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1473 u61 61),Z5376,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2377 126),(R Z6710 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3433⟩,⟨⟨(R Z779 u32 32),Z4867,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1720,Z5570,Z1720,Z1720⟩,⟨Z2626,(R Z7043 u28 28),Z2626,Z2626⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4893,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5765,Z1765,Z1765⟩,⟨Z2671,Z7153,Z2671,Z2671⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4042,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1077,(R Z5021 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5954,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z7466 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,Z4303,Z462,Z462⟩,⟨Z1341,Z5289,Z1341,Z1341⟩,⟨Z2202,Z6398,Z2202,Z2202⟩,⟨(R u126 Z3291 126),Z7776,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z615,(R Z4743 u78 78),Z615,Z615⟩,⟨Z1572,Z5400,Z1572,Z1572⟩,⟨Z2454,(R (R Z6881 u111 111) u116 116),Z2454,Z2454⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z899,(R Z4934 u78 78),Z899,Z899⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5787,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7224 u111 111),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4082 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5040 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u36 36),Z6046,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7588 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z496,Z4362,Z496,Z496⟩,⟨Z1378,Z5316,Z1378,Z1378⟩,⟨(R u108 Z2272 108),(R Z6514 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3335⟩,⟨⟨Z657,Z4790,Z657,Z657⟩,⟨Z1592,Z5470,Z1592,Z1592⟩,⟨(R u57 Z2516 57),Z6900,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),(R Z4955 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1911 117),Z5810,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2852 117),Z7272,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4117 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1198,Z5199,Z1198,Z1198⟩,⟨(R u100 Z2075 100),Z6142,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z3055 121),(R (R Z7649 u28 28) u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z543,Z4570,Z543,Z543⟩,⟨(R u96 Z1426 96),Z5338,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6622 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3382⟩,⟨⟨(R u7 Z723 7),Z4825,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z5507,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6994 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3911,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z4978 u78 78),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1957,Z5841,Z1957,Z1957⟩,⟨Z2885,(R Z7357 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),Z4258,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z5258,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z6266,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),(R Z7743 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4642,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1490,Z5381,Z1490,Z1490⟩,⟨(R u126 Z2388 126),(R Z6745 u111 111),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3443⟩,⟨⟨(R u96 Z790 96),Z4871,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1734 u36 36),Z5576,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2635,(R Z7072 u28 28),Z2635,Z2635⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4902,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u36 36),Z5769,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u117 Z2749 117),Z7179,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4054 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 Z1087 30),(R Z5026 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2007 71),Z5974,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),Z7482,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z476,Z4311,Z476,Z476⟩,⟨(R Z1362 u28 28),Z5295,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2212 u44 44),Z6430,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3301 126),Z7818,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z625,(R Z4748 u78 78),Z625,Z625⟩,⟨Z1579,Z5405,Z1579,Z1579⟩,⟨(R (R Z2478 u46 46) u64 64),Z6887,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),(R Z4938 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5793,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u126 Z2812 126),(R (R Z7238 u28 28) u88 88),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4091 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5045 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,Z6074,Z2059,Z2059⟩,⟨(R u57 Z3021 57),(R Z7592 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z512,Z4386,Z512,Z512⟩,⟨Z1385,Z5322,Z1385,Z1385⟩,⟨(R u108 Z2278 108),(R Z6538 u28 28),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3351⟩,⟨⟨(R u30 Z664 30),Z4794,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u96 Z1642 96),Z5479,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u121 Z2541 121),Z6912,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R Z4961 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,Z5817,Z1925,Z1925⟩,⟨Z2856,Z7277,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z365 71),Z4194,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5203,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u57 Z2089 57),Z6166,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z7668,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,Z4587,Z547,Z547⟩,⟨(R u96 Z1432 96),Z5366,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2321 u61 61),(R Z6646 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3388⟩,⟨⟨(R u71 Z739 71),Z4856,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z5544,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,(R Z7007 u116 116),Z2611,Z2611⟩,Z3661⟩⟩,⟨⟨⟨Z247,Z3986,Z247,Z247⟩,⟨Z1044,(R Z5006 u78 78),Z1044,Z1044⟩,⟨Z1968,Z5851,Z1968,Z1968⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7367 u111 111),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4275,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5263,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6298,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7749 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z580,Z4675,Z580,Z580⟩,⟨(R (R Z1498 u94 94) u125 125),Z5385,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2404,Z6759,Z2404,Z2404⟩,Z3458⟩,⟨⟨(R u96 Z804 96),Z4876,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1740 100),Z5740,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2656,Z7100,Z2656,Z2656⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4883,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),Z5752,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2661 u116 116),(R Z7128 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z285,Z4013,Z285,Z285⟩,⟨Z1054,(R Z5013 u78 78),Z1054,Z1054⟩,⟨Z1977,Z5860,Z1977,Z1977⟩,⟨(R Z2928 u88 88),Z7391,(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨Z450,Z4286,Z450,Z450⟩,⟨Z1317,Z5272,Z1317,Z1317⟩,⟨(R u108 Z2166 108),Z6354,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7756 u28 28) u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z589,Z4721,Z589,Z589⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5391,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2411,(R Z6808 u28 28),Z2411,Z2411⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R Z4926 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1808,Z5776,Z1808,Z1808⟩,⟨(R u117 Z2764 117),(R Z7199 u111 111),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4062 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,(R Z5031 u78 78),Z1112,Z1112⟩,⟨(R u71 Z2022 71),Z5998,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7524 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4334,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1369,Z5302,Z1369,Z1369⟩,⟨(R u108 Z2224 108),Z6466,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3317,(R (R Z7830 u111 111) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4774,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u96 Z1584 96),Z5411,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u108 Z2498 108),Z6892,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,(R Z4945 u78 78),Z910,Z910⟩,⟨(R Z1897 u53 53),Z5799,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2825,(R (R Z7254 u28 28) u111 111),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R Z4099 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5054 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2068 100),Z6114,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z3032 57),Z7613,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z523,Z4418,Z523,Z523⟩,⟨Z1391,Z5330,Z1391,Z1391⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6566 u28 28),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3359⟩,⟨⟨(R u7 Z710 7),Z4807,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5492,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6957 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3880,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z969,(R Z4970 u78 78),Z969,Z969⟩,⟨(R (R Z1948 u46 46) u54 54),Z5823,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2864 117),(R (R Z7290 u111 111) u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4223,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5216,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),(R Z6190 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7703 u88 88) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4610,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5372,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6682 u116 116),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3427⟩,⟨⟨Z771,Z4863,Z771,Z771⟩,⟨(R u65 Z1704 65),Z5560,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z7025 u116 116),Z2620,Z2620⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4889,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,⟨Z2665,(R (R Z7135 u28 28) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4030,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u117 Z1067 117),(R Z5018 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1987 7),Z5867,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z7424 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,Z4294,Z459,Z459⟩,⟨(R Z1337 u94 94),Z5278,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2187,Z6374,Z2187,Z2187⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7762 u28 28),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z593,(R Z4737 u78 78),Z593,Z593⟩,⟨Z1568,Z5396,Z1568,Z1568⟩,⟨Z2423,(R (R Z6845 u28 28) u111 111),Z2423,Z2423⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),(R Z4930 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1848 100),Z5781,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7217 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4067 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5036 u78 78),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2044,(R Z6018 u111 111),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7551,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z491 u78 78),Z4350,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1375,Z5311,Z1375,Z1375⟩,⟨(R u108 Z2269 108),(R Z6502 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3322⟩,⟨⟨Z653,Z4785,Z653,Z653⟩,⟨(R u96 Z1589 96),Z5465,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2507,Z6896,Z2507,Z2507⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,(R Z4950 u78 78),Z935,Z935⟩,⟨(R u117 Z1903 117),Z5806,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2848 u53 53),(R Z7262 u111 111),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4111 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5194,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,(R Z6130 u28 28),Z2072,Z2072⟩,⟨(R u121 Z3046 121),(R (R Z7641 u88 88) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z538,Z4555,Z538,Z538⟩,⟨(R u84 Z1422 84),Z5334,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2291 108),(R Z6594 u116 116),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3376⟩,⟨⟨(R u7 Z719 7),Z4821,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5501,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6980 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3641⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3884,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1010 84),(R Z4974 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1952,Z5837,Z1952,Z1952⟩,⟨Z2876,(R Z7333 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z415 65),Z4251,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5232,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6214,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3119 u116 116),(R Z7734 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z573,Z4630,Z573,Z573⟩,⟨Z1484,Z5377,Z1484,Z1484⟩,⟨(R u126 Z2380 126),Z6713,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3437⟩,⟨⟨Z780,Z4868,Z780,Z780⟩,⟨Z1729,Z5572,Z1729,Z1729⟩,⟨Z2629,Z7048,Z2629,Z2629⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4895,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u36 36),Z5766,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2677,Z7157,Z2677,Z2677⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4045,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u30 Z1078 30),(R Z5022 u78 78),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1995 7),Z5958,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7468,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z465,Z4306,Z465,Z465⟩,⟨Z1352,Z5290,Z1352,Z1352⟩,⟨Z2204,(R Z6410 u28 28),Z2204,Z2204⟩,⟨(R u126 Z3292 126),Z7777,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z620,(R Z4744 u78 78),Z620,Z620⟩,⟨(R Z1574 u32 32),Z5401,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R Z4935 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5788,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7228 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4083 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5041 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u36 36),Z6054,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3018,(R Z7589 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z499,Z4366,Z499,Z499⟩,⟨Z1379,Z5318,Z1379,Z1379⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z6522 u88 88) u111 111),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3337⟩,⟨⟨(R u30 Z658 30),Z4791,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1605,Z5471,Z1605,Z1605⟩,⟨(R u57 Z2521 57),Z6901,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),(R Z4956 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1914 117),Z5814,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2853 117),Z7273,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4118 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5200,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2080,Z6150,Z2080,Z2080⟩,⟨(R u121 Z3056 121),(R (R Z7650 u28 28) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z544,Z4571,Z544,Z544⟩,⟨(R u96 Z1427 96),Z5339,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6630,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3384⟩,⟨⟨(R u7 Z725 7),Z4850,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5508,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),(R Z6995 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3955,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z5002 u78 78),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z1959,Z5842,Z1959,Z1959⟩,⟨Z2888,(R (R Z7359 u28 28) u111 111),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),Z4259,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5259,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,(R Z6282 u111 111),Z2131,Z2131⟩,⟨(R u126 Z3204 126),(R (R Z7745 u28 28) u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z577,Z4655,Z577,Z577⟩,⟨(R (R Z1495 u94 94) u125 125),Z5382,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),(R Z6746 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3446⟩,⟨⟨(R u96 Z794 96),Z4873,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1735 u36 36),Z5584,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2651,Z7077,Z2651,Z2651⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z4903,Z864,Z864⟩,⟨Z1791,Z5771,Z1791,Z1791⟩,⟨(R u117 Z2755 117),Z7183,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4055 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5027 u78 78),Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z5978,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),(R (R Z7486 u111 111) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z480,Z4314,Z480,Z480⟩,⟨(R Z1363 u28 28),Z5296,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2213 u44 44),(R Z6438 u111 111),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7820 u111 111),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z638,(R Z4749 u78 78),Z638,Z638⟩,⟨(R u96 Z1580 96),Z5406,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6888,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),(R Z4941 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5794,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u126 Z2813 126),(R Z7241 u88 88),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4093 u78 78),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1145 7),(R Z5046 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2061 100),Z6082,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3022 57),(R (R Z7594 u28 28) u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,Z4390,Z514,Z514⟩,⟨Z1386,Z5324,Z1386,Z1386⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6542 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3352⟩,⟨⟨(R u30 Z666 30),Z4796,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u96 Z1651 96),Z5480,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u121 Z2542 121),Z6920,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),(R Z4964 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,Z5818,Z1928,Z1928⟩,⟨Z2858,Z7278,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z367 71),Z4199,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5205,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u57 Z2091 57),Z6174,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3060 121),(R (R Z7685 u111 111) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z548,Z4595,Z548,Z548⟩,⟨(R u96 Z1433 96),Z5367,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2330,Z6650,Z2330,Z2330⟩,Z3390⟩,⟨⟨(R u71 Z742 71),Z4857,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5548,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u116 116),(R Z7014 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3663⟩⟩,⟨⟨⟨Z267,Z3990,Z267,Z267⟩,⟨(R Z1046 u53 53),(R Z5007 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1971,Z5852,Z1971,Z1971⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7375 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4278,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z5265,Z1282,Z1282⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6306 u88 88),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3211,(R (R Z7751 u28 28) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u108 Z581 108),Z4699,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5387,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2406,(R Z6761 u111 111),Z2406,Z2406⟩,Z3469⟩,⟨⟨(R Z806 u78 78),Z4877,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1741 100),Z5741,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2657,(R Z7104 u111 111),Z2657,Z2657⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27397 ok27397)
