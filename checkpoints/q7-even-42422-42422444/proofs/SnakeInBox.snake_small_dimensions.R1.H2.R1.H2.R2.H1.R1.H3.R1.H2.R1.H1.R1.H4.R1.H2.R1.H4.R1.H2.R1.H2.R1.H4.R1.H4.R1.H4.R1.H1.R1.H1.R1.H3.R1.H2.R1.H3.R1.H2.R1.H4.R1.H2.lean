import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s24907 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362826848) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 954862082686779444) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 1103469878763061256) (lf 129207314768067) (lf 129207314768067)) (lf 3244303)) (node (node (lf 106507) (lf 1008889885857742872) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 8633995060882726027318) (lf 3288719403) (lf 3288719403)) (node (lf 6376054855) (lf 16443179118) (lf 6376054855) (lf 6376054855)) (lf 3211591)) (node (node (lf 14161240211) (lf 112155286896668) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1008918473160097864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 7305577262904345001996) (lf 53332690034775) (lf 53332690034775)) (lf 963853892201398296)) (node (node (lf 828750302635278472) (lf 8633941012189639344172) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115557171361) (lf 981901273710936148) (lf 106115557171361) (lf 106115557171361)) (node (lf 110621361574202983892762670) (lf 765696602269892634) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 100064618807350))) (node (node (node (lf 1597573) (lf 128649974824971) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 7896161325630509187124) (lf 11611185285) (lf 11611185285)) (node (lf 14832738445) (lf 134702523580428) (lf 14832738445) (lf 14832738445)) (lf 3375389)) (node (node (lf 774698310208405636) (lf 954846691940007960) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369129474381430800) (lf 8634085132875273601078) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5839167561) (lf 7305541231908302716936) (lf 5839167561) (lf 5839167561)) (lf 3440987)) (node (node (lf 117110136283269) (lf 1008922871206674460) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819341483) (lf 1144031961552699464) (lf 12819341483) (lf 12819341483)) (node (lf 140202699612375) (lf 828753600296828940) (lf 140202699612375) (lf 140202699612375)) (lf 116557561364508)) (node (node (lf 1279038238836817932) (lf 918828888695078956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 1144030862041350228) (lf 15235342531) (lf 15235342531)) (node (lf 2007253) (lf 101165808074784) (lf 2007253) (lf 2007253)) (lf 116557292929096))) (node (node (node (lf 1409392645) (lf 6641602569237720039448) (lf 1409392645) (lf 1409392645)) (node (lf 1515685) (lf 981883682867068980) (lf 1515685) (lf 1515685)) (node (lf 1843407) (lf 1103469879971020826) (lf 1843407) (lf 1843407)) (lf 3162411)) (node (node (lf 1433735) (lf 864785690750451740) (lf 1433735) (lf 1433735)) (node (lf 29140480991253) (lf 1053947873035092032) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510157849) (lf 5903651732698609958920) (lf 6510157849) (lf 6510157849)) (lf 3285391)) (node (node (lf 100615985504407) (lf 123153356161052) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559213) (lf 1144042956669141064) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095008) (lf 7305604288900155785236) (lf 123709958095008) (lf 123709958095008)) (lf 94564711235595)) (node (node (lf 14966595743) (lf 8265123224305089069100) (lf 14966595743) (lf 14966595743)) (node (lf 116561924366530) (lf 1008926170010091610) (lf 116561924366530) (lf 116561924366530)) (node (lf 2007261) (lf 909828290939273254) (lf 2007261) (lf 2007261)) (lf 112157031759883))) (node (node (node (lf 188423) (lf 8264952076524132401176) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 7527136373262611120182) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 134701314867238) (lf 14698569923) (lf 14698569923)) (lf 3473719)) (node (node (lf 10805715081) (lf 98964099989532) (lf 10805715081) (lf 10805715081)) (node (lf 11437260579116744491030) (lf 8265105220901695832128) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245066907) (lf 7305766411889671651336) (lf 122610245066907) (lf 122610245066907)) (lf 3219847)) (node (node (lf 18143619751945) (lf 810742498980167724) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292335) (lf 8634085144969901506636) (lf 12819292335) (lf 12819292335)) (node (lf 13355938164155175485482) (lf 828753600967917590) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1008905281637974068)) (node (node (lf 87046201075363972919787536) (lf 1144008871808794668) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 963883583311200390) (lf 123153356210272) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 3293443) (lf 7305793463174249873470) (lf 3293443) (lf 3293443)) (lf 981902375571374166)))) (node (node (node (node (lf 155655) (lf 1053965467167572064) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 1053941275965325364) (lf 12013887651) (lf 12013887651)) (node (lf 8634058123378647646346) (lf 134702523547656) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3178773)) (node (node (lf 1155211) (lf 1143997876692123672) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 954863183272247350) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631495) (lf 1103492972534120516) (lf 122609976631495) (lf 122609976631495)) (lf 3342663)) (node (node (lf 29139004497941) (lf 6711476252) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719541) (lf 1144026463994478664) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364451359) (lf 7305586270103599759372) (lf 69825364451359) (lf 69825364451359)) (lf 83571944390680)) (node (node (lf 85232590831888008332066826) (lf 963864884029227052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624272032) (lf 1008922871475208276) (lf 106115624272032) (lf 106115624272032)) (node (lf 1666396739890462770) (lf 7305793443383040573466) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 918839882200645643))) (node (node (node (lf 1204363) (lf 128650914381835) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 8634031088580233429044) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989323) (lf 134699570544652) (lf 6375989323) (lf 6375989323)) (lf 3522845)) (node (node (lf 918828891447050372) (lf 8634040080386325397528) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3557187619) (lf 100063612010550) (lf 3557187619) (lf 3557187619)) (node (lf 8120967255) (lf 828743704423596040) (lf 8120967255) (lf 8120967255)) (lf 3277151)) (node (node (lf 7822230218758660702340) (lf 1144030862041055260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12684976283) (lf 119854821228616) (lf 12684976283) (lf 12684976283)) (node (lf 8265145767599913156766) (lf 7305676342096147333132) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9328951324)) (node (node (lf 2214846487) (lf 9371864818334892130348) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1008923970986836054) (lf 1613893) (lf 1613893)) (node (lf 8121147479) (lf 828753601907441700) (lf 8121147479) (lf 8121147479)) (lf 6711476231))) (node (node (node (lf 4630683653) (lf 7822194189957278826520) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 8634085131775761973300) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123159128408208) (lf 1103486373048336416) (lf 123159128408208) (lf 123159128408208)) (lf 3326251)) (node (node (lf 1695919) (lf 981879282806915100) (lf 1695919) (lf 1695919)) (node (lf 103916265447573) (lf 8265060184905422045248) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900401952093700120) (lf 7231844327605877866504) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3359091)) (node (node (lf 118209782210711) (lf 8053899292) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956079) (lf 954875277900152908) (lf 69823350956079) (lf 69823350956079)) (node (lf 15772442819) (lf 828753600833699860) (lf 15772442819) (lf 15772442819)) (lf 94567060668460)) (node (node (lf 12819095703) (lf 1008900881242652716) (lf 12819095703) (lf 12819095703)) (node (lf 116561924366468) (lf 9371954915616207143002) (lf 116561924366468) (lf 116561924366468)) (node (lf 2089087) (lf 7453376409769309945894) (lf 2089087) (lf 2089087)) (lf 981901273039798283))) (node (node (node (lf 1237127) (lf 7896026202248525037592) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 9371810780636921724982) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704818709) (lf 1103490771497566246) (lf 5704818709) (lf 5704818709)) (lf 3350935)) (node (node (lf 1543675923) (lf 981884780365135900) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 8265123235300205346880) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867162) (lf 8191246156226359771144) (lf 999920078253867162) (lf 999920078253867162)) (lf 3408255)) (node (node (lf 88520954929301) (lf 7822239236948668891180) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325151) (lf 112158239916108) (lf 17114325151) (lf 17114325151)) (node (lf 15772237994) (lf 891813891356016662) (lf 15772237994) (lf 15772237994)) (lf 98965107015732)) (node (node (lf 106113677861009) (lf 8633895980591412068404) (lf 106113677861009) (lf 106113677861009)) (node (lf 4899512329) (lf 8053899364) (lf 4899512329) (lf 4899512329)) (lf 3178761) (lf 117654589980683)))) (node (node (node (node (lf 286739) (lf 123154631426144) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 7896125296833490157620) (lf 55528894275619) (lf 55528894275619)) (node (lf 5167996941) (lf 1103492968507588616) (lf 5167996941) (lf 5167996941)) (lf 3162391)) (node (node (lf 1155085) (lf 8633995044390051610648) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 8265105215404137693238) (lf 7449600047) (lf 7449600047)) (node (lf 135804653068439) (lf 134703462858822) (lf 135804653068439) (lf 135804653068439)) (lf 3293515)) (node (node (lf 83418980732527781374738436) (lf 954875276826345500) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288719513) (lf 1053958868151468104) (lf 106115288719513) (lf 106115288719513)) (node (lf 140202833862875) (lf 7305604284502109274124) (lf 140202833862875) (lf 140202833862875)) (lf 98965106622492)) (node (node (lf 981871590588432522) (lf 94564845682732) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 9371954912317672259668) (lf 5033730115) (lf 5033730115)) (node (lf 2007219) (lf 7305658338692754096160) (lf 2007219) (lf 2007219)) (lf 105559827677195))) (node (node (node (lf 1597587) (lf 774702701744455704) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 8265105214304626065460) (lf 12282290339) (lf 12282290339)) (node (lf 7449862223) (lf 1103486372243030036) (lf 7449862223) (lf 7449862223)) (lf 3277089)) (node (node (lf 1187979) (lf 9371927857734559154200) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 1144014369366786102) (lf 12148170915) (lf 12148170915)) (node (lf 8120885273) (lf 666607519023661064) (lf 8120885273) (lf 8120885273)) (lf 3490145)) (node (node (lf 30238650343447) (lf 1053959967663112220) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466222563482) (lf 1053965465221333064) (lf 104466222563482) (lf 104466222563482)) (node (lf 9371950412022486253726) (lf 7305766414088694906892) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9329115164)) (node (node (lf 4228112411) (lf 8634031084182186917932) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 9371954913417183887446) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523800631) (lf 891802890870849572) (lf 8523800631) (lf 8523800631)) (lf 6845693963))) (node (node (node (lf 10000375941) (lf 774702706844860440) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 1053941275965554740) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839151171) (lf 134700912721952) (lf 5839151171) (lf 5839151171)) (lf 3309873)) (node (node (lf 2214731789) (lf 819754091852234780) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 8043735284817523802176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154224275530) (lf 7231871349203642138632) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375481)) (node (node (lf 7896026205551422750854) (lf 810742495758942252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 963882477154910284) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 891813891221798932) (lf 6778560549) (lf 6778560549)) (lf 98965106786356)) (node (node (lf 35736342749213) (lf 9371954890327439704108) (lf 35736342749213) (lf 35736342749213)) (node (lf 98530627489893313900199942) (lf 1144034160576086106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1720444884563509310) (lf 891817184522125360) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 116554944118791))) (node (node (node (lf 79791760533807327459983364) (lf 8043645190834743672856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 100062269603894) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330671253) (lf 134703328297008) (lf 121510330671253) (lf 121510330671253)) (lf 3506497)) (node (node (lf 10134659219) (lf 1144014369366392860) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 8634085138372831739968) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 5903624713299868942348) (lf 15101305051) (lf 15101305051)) (lf 112159246352395)) (node (node (lf 101715631349911) (lf 819749698234925100) (lf 101715631349911) (lf 101715631349911)) (node (lf 1581121) (lf 9371999943915899535436) (lf 1581121) (lf 1581121)) (node (lf 876589) (lf 8191246163922941165590) (lf 876589) (lf 876589)) (lf 98965107179572)) (node (node (lf 1008911880453079192) (lf 7822284277342989189172) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99740291179273090748661770) (lf 139646433427556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3293449) (lf 1144031962157006934)))) (node (node (node (node (lf 1106053) (lf 9060679780) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 918833286875807796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980237) (lf 1103464381473275916) (lf 13758980237) (lf 13758980237)) (lf 3293463)) (node (node (lf 81000834017446539126980612) (lf 8043735262827291246616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104465350082726) (lf 981884781036519478) (lf 104465350082726) (lf 104465350082726)) (node (lf 1108003719927611542) (lf 5682227753418909384712) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178841)) (node (node (lf 117110136283283) (lf 112158239719452) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622745) (lf 117654455763016) (lf 12416622745) (lf 12416622745)) (node (lf 123710025162911) (lf 7305631306099873546252) (lf 123710025162911) (lf 123710025162911)) (lf 105557411463179)) (node (node (lf 18143888187405) (lf 7822338316140471222316) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 116556286443604) (lf 14161584323) (lf 14161584323)) (node (lf 1859795) (lf 855785095008075808) (lf 1859795) (lf 1859795)) (lf 105561169854475))) (node (node (node (lf 872488965) (lf 981868287690506264) (lf 872488965) (lf 872488965)) (node (lf 1368229) (lf 9371909858729212428340) (lf 1368229) (lf 1368229)) (node (lf 13893198023) (lf 134700107415572) (lf 13893198023) (lf 13893198023)) (lf 3227943)) (node (node (lf 1695889) (lf 1053925882802765848) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 954868679756546112) (lf 12282388627) (lf 12282388627)) (node (lf 8120868937) (lf 7231799291609604079624) (lf 8120868937) (lf 8120868937)) (lf 3506533)) (node (node (lf 84023517546408279848181766) (lf 119854821228572) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1581245) (lf 8053882952) (lf 1581245) (lf 1581245)) (node (lf 15101321437) (lf 5903633724897170210836) (lf 15101321437) (lf 15101321437)) (lf 918828887084204039)) (node (node (lf 6375858207) (lf 963864884968865836) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 1144031961552814166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114783927) (lf 891803990382477350) (lf 17114783927) (lf 17114783927)) (lf 954875276826345483))) (node (node (node (lf 13221666949) (lf 7527082313574408159256) (lf 13221666949) (lf 13221666949)) (node (lf 11745452195) (lf 1144013269855158324) (lf 11745452195) (lf 11745452195)) (node (lf 14295916691) (lf 1103489671851704356) (lf 14295916691) (lf 14295916691)) (lf 3473717)) (node (node (lf 3288604689) (lf 981883680853491740) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680295) (lf 8634031095177303195712) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765570287405265141786) (lf 891787497708060680) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3473785)) (node (node (lf 1677910037) (lf 8043591158634331406380) (lf 1677910037) (lf 1677910037)) (node (lf 106115691372719) (lf 9371909871923351961676) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400238163494748198) (lf 7305604289999667413014) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 954862086377865268)) (node (node (lf 53330676293661) (lf 94566053888044) (lf 53330676293661) (lf 53330676293661)) (node (lf 963883583311200390) (lf 1053965465221365856) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17114579134) (lf 891817192172601406) (lf 17114579134) (lf 17114579134)) (lf 1053958870097805396))) (node (node (node (lf 10268778629) (lf 864774699392434200) (lf 10268778629) (lf 10268778629)) (node (lf 103365704237196) (lf 8043699250522946633782) (lf 103365704237196) (lf 103365704237196)) (node (lf 9003002017000365523092) (lf 134702926594110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195205)) (node (node (lf 10403111059) (lf 1008911876090232860) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 105561170165824) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 666609713886167052) (lf 15101305037) (lf 15101305037)) (lf 810731505138958360)) (node (node (lf 6789122479188201341064) (lf 7822284272944942678060) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 175926222913568) (lf 963886875335639124) (lf 175926222913568) (lf 175926222913568)) (node (lf 69826438324327) (lf 8191075029336124031002) (lf 69826438324327) (lf 69826438324327)) (lf 963870384875814966)) (node (node (lf 2617548835) (lf 8633941016587685855284) (lf 2617548835) (lf 2617548835)) (node (lf 120410282221763) (lf 1103458883646619656) (lf 120410282221763) (lf 120410282221763)) (lf 3244301) (lf 119854821228555))))) (node (node (node (node (node (lf 155653) (lf 123154631262304) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 963869282075738164) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 1103472077786349576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3260687)) (node (node (lf 221195) (lf 83569595187224) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 9371864823832450269238) (lf 3288719399) (lf 3288719399)) (node (lf 6376054807) (lf 1103489673596534846) (lf 6376054807) (lf 6376054807)) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 116553870278684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 112156897542216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 7453151215494289850380) (lf 69825498701915) (lf 69825498701915)) (lf 1008889888475185176)) (node (node (lf 828750302635262088) (lf 864785694508711980) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115624304824) (lf 8634058127770183745620) (lf 106115624304824) (lf 106115624304824)) (node (lf 974899) (lf 828755800259641370) (lf 974899) (lf 974899)) (lf 100063611633675))) (node (node (node (lf 1204359) (lf 8053899275) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 8043735278220454035508) (lf 12148056197) (lf 12148056197)) (node (lf 990904631520952460) (lf 1103486371706159116) (lf 990904631520952460) (lf 990904631520952460)) (lf 3391773)) (node (node (lf 918813498284261508) (lf 8043744270026546003992) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369129474381414416) (lf 1008906380142968886) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8120885333) (lf 5534689829625983565832) (lf 8120885333) (lf 8120885333)) (lf 3490139)) (node (node (lf 810731505810817156) (lf 116554944118812) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819341467) (lf 1008926169741606984) (lf 12819341467) (lf 12819341467)) (node (lf 140202699579599) (lf 7305658327697637818380) (lf 140202699579599) (lf 140202699579599)) (lf 119852807454731)) (node (node (lf 1279039888305586188) (lf 918828888829296684) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161633475) (lf 981902373356781654) (lf 14161633475) (lf 14161633475)) (node (lf 2007221) (lf 7305766425083811184672) (lf 2007221) (lf 2007221)) (lf 117656804573256))) (node (node (node (lf 2483134469) (lf 7084324427007554584600) (lf 2483134469) (lf 2483134469)) (node (lf 1351817) (lf 9371927873127721943092) (lf 1351817) (lf 1351817)) (node (lf 1843405) (lf 1103472079396962336) (lf 1843405) (lf 1843405)) (lf 3195179)) (node (node (lf 1695879) (lf 94562832187420) (lf 1695879) (lf 1695879)) (node (lf 169328347856932) (lf 105561169920064) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120967193) (lf 6272586614173472079880) (lf 8120967193) (lf 8120967193)) (lf 3309935)) (node (node (lf 118208171548823) (lf 128649974808604) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 139646433427528) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 828750302298767380) (lf 1859683) (lf 1859683)) (lf 94567328940076)) (node (node (lf 10671579287) (lf 981879283478380588) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 1008926170144309338) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007229) (lf 999900283486847014) (lf 2007229) (lf 2007229)) (lf 1053954470104891403))) (node (node (node (lf 319495) (lf 810731502521712664) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 8043645207327418089526) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 134702523793446) (lf 14698569875) (lf 14698569875)) (lf 3522871)) (node (node (lf 1187977) (lf 1144013269854748700) (lf 1187977) (lf 1187977)) (node (lf 11437512784544503578662) (lf 963875880085143616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 7305793433487435923464) (lf 122610245001371) (lf 122610245001371)) (lf 3416479)) (node (node (lf 2214797333) (lf 9371756731943835041836) (lf 2214797333) (lf 2214797333)) (node (lf 12819292319) (lf 1008918474770874444) (lf 12819292319) (lf 12819292319)) (node (lf 129207851638955) (lf 891795194289455126) (lf 129207851638955) (lf 129207851638955)) (lf 1008905279020367883)) (node (node (lf 106113677910169) (lf 7084369478396991160372) (lf 106113677910169) (lf 106113677910169)) (node (lf 4899528773) (lf 1053965466160939104) (lf 4899528773) (lf 4899528773)) (node (lf 3318163) (lf 7453376426261984362564) (lf 3318163) (lf 3318163)) (lf 1008923973335646294)))) (node (node (node (node (lf 155659) (lf 1053965465221333003) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 98964100153396) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 1103486371437723656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3195157)) (node (node (lf 1269899) (lf 7822338305145354944536) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 8634031089679745056822) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631447) (lf 134703328641092) (lf 122609976631447) (lf 122609976631447)) (lf 3162443)) (node (node (lf 46731190542357) (lf 128649974579228) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 963886874261880904) (lf 12416639157) (lf 12416639157)) (node (lf 105784551419033653416149022) (lf 6125012663782550487052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 83570936971275)) (node (node (lf 10404368998033136959498) (lf 981879282807144492) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115490054304) (lf 1008922871609426004) (lf 106115490054304) (lf 106115490054304)) (node (lf 2023669) (lf 828752502127362080) (lf 2023669) (lf 2023669)) (lf 954868679756480523))) (node (node (node (lf 1335435) (lf 1144042957273284714) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 954862085102796852) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 1103472078591655956) (lf 7449731147) (lf 7449731147)) (lf 3178785)) (node (node (lf 253969) (lf 963853891194765336) (lf 253969) (lf 253969)) (node (lf 3557187603) (lf 1144014369366769718) (lf 3557187603) (lf 3557187603)) (node (lf 6510272537) (lf 7231790284410349322248) (lf 6510272537) (lf 6510272537)) (lf 3318163)) (node (node (lf 954862087049461892) (lf 1008923970718318620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819194011) (lf 1144034160575987784) (lf 12819194011) (lf 12819194011)) (node (lf 9371954918371161194654) (lf 891789696731316236) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 6845333515)) (node (node (lf 4228128799) (lf 7896161321232462676012) (lf 4228128799) (lf 4228128799)) (node (lf 46734143692867) (lf 1008923971121053782) (lf 46734143692867) (lf 46734143692867)) (node (lf 8121147447) (lf 7305658340891777351716) (lf 8121147447) (lf 8121147447)) (lf 9060515912))) (node (node (node (lf 9463472261) (lf 7895981166252251250712) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1008905280631341108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1103489671583268896) (lf 1728595) (lf 1728595)) (lf 3178801)) (node (node (lf 7600842271574581133446) (lf 1008900880973791260) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915996881045) (lf 918839883811356736) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900407449786056728) (lf 7305631303900850290696) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3391859)) (node (node (lf 6715326495144419672198) (lf 128650914381852) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11732417495893667069982) (lf 8634031101774372962380) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772442787) (lf 7305658332095684329492) (lf 15772442787) (lf 15772442787)) (lf 94566053412875)) (node (node (lf 14966579351) (lf 1008900881376870444) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 119854821310554) (lf 1630279) (lf 1630279)) (node (lf 69826438225983) (lf 891803993067012134) (lf 69826438225983) (lf 69826438225983)) (lf 1008922873824018516))) (node (node (node (lf 1368199) (lf 819738701776470040) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 954863182198407222) (lf 3288703013) (lf 3288703013)) (node (lf 1531270608053633044) (lf 1103492970520854566) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3375425)) (node (node (lf 1812111379) (lf 1008906378532012060) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 981890278594658368) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253801626) (lf 891787500392595464) (lf 999920078253801626) (lf 999920078253801626)) (lf 3441023)) (node (node (lf 84122774184073) (lf 8264961094718503436332) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200551833775) (lf 1144026463994675276) (lf 140200551833775) (lf 140200551833775)) (node (lf 129207784521898) (lf 999900282413105174) (lf 129207784521898) (lf 129207784521898)) (lf 98962757812235)) (node (node (lf 123708011454617) (lf 819754096281436212) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663051) (lf 139646433280100) (lf 1663051) (lf 1663051)) (lf 3211529) (lf 1053959969609433174)))) (node (node (node (node (lf 548883) (lf 1144037459715145824) (lf 548883) (lf 548883)) (node (lf 29140078338053) (lf 8043699249423435006004) (lf 29140078338053) (lf 29140078338053)) (node (lf 5167947789) (lf 1103503963624030216) (lf 5167947789) (lf 5167947789)) (lf 3211543)) (node (node (lf 42334217805837) (lf 918817894920978456) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 963870382527004726) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951430) (lf 134703731294282) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3342667)) (node (node (lf 83418980840614172431630340) (lf 981896874993221660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416639129) (lf 116556286296136) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195679) (lf 7453178237092054122508) (lf 123710025195679) (lf 123710025195679)) (lf 98959536390155)) (node (node (lf 18143888236565) (lf 1053936877918814252) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1053958868151599188) (lf 5033746499) (lf 5033746499)) (node (lf 2023651) (lf 7305676353091263610912) (lf 2023651) (lf 2023651)) (lf 105562445217856))) (node (node (node (lf 1597603) (lf 810731499300290584) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 963869283015376948) (lf 12282355879) (lf 12282355879)) (node (lf 1695947) (lf 1103489670777962516) (lf 1695947) (lf 1695947)) (lf 3227941)) (node (node (lf 1187975) (lf 1008889886126374936) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 1053942376416755766) (lf 12148170899) (lf 12148170899)) (node (lf 6510256201) (lf 5682272789415183171592) (lf 6510256201) (lf 6510256201)) (lf 3514795)) (node (node (lf 47832447000599) (lf 117655797940252) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222497946) (lf 123153356161096) (lf 104466222497946) (lf 104466222497946)) (node (lf 1843297) (lf 7305793435686459179020) (lf 1843297) (lf 1843297)) (lf 810742494416699403)) (node (node (lf 6375596059) (lf 954857687056285740) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 117654590095446) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798679) (lf 7305766427282834440228) (lf 7986798679) (lf 7986798679)) (lf 128651921014856))) (node (node (node (lf 11074117765) (lf 6715425574329711493144) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 98964100382772) (lf 11611234467) (lf 11611234467)) (node (lf 14430150867) (lf 1103473179177041956) (lf 14430150867) (lf 14430150867)) (lf 3375413)) (node (node (lf 3288473613) (lf 98960878764060) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 8265096213702441074752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275482) (lf 7305658325498614562824) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408249)) (node (node (lf 1253401) (lf 7527082324569524437036) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 963882477289128012) (lf 12953575599) (lf 12953575599)) (node (lf 1603336999258325028) (lf 7305793440084505690132) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 918833285130780683)) (node (node (lf 35736342732825) (lf 1053936877919043628) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217785703672605851654) (lf 1053962167626055770) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114775774) (lf 891820483057057840) (lf 17114775774) (lf 17114775774)) (lf 116557293060180))) (node (node (node (lf 9740205138888510980100) (lf 8265006119719660945432) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1053942375476953142) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364932) (lf 134703462531120) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3522881)) (node (node (lf 10403094675) (lf 918839882200645660) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1008911877701107776) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 6051198665889813790732) (lf 14832853205) (lf 14832853205)) (lf 83571943637016)) (node (node (lf 101715094462601) (lf 9371765739143089799212) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356162593) (lf 1144026463994839116) (lf 35738356162593) (lf 35738356162593)) (node (lf 827469) (lf 6272613645666841002010) (lf 827469) (lf 827469)) (lf 98964099989515)) (node (node (lf 1008911880453079184) (lf 8043645206227906461748) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99740291233317385788735498) (lf 128650914381926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3326217) (lf 119853479051275)))) (node (node (node (node (lf 1138821) (lf 8053882891) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 8633995059783214399540) (lf 11611185315) (lf 11611185315)) (node (lf 112713566560397) (lf 1103466580496564236) (lf 112713566560397) (lf 112713566560397)) (lf 3162395)) (node (node (lf 95117487743109) (lf 8265096191712208519192) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132681342992) (lf 981884781170737206) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568553853078) (lf 5903588682303826657288) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3277145)) (node (node (lf 99516071190661) (lf 1144026463994478620) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526425) (lf 117654589980744) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862863) (lf 8191075021639542636556) (lf 140202833862863) (lf 140202833862863)) (lf 9060286492)) (node (node (lf 10477894764999764770828) (lf 7896125292435443646508) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235326147) (lf 1144030862041202772) (lf 15235326147) (lf 15235326147)) (node (lf 1859763) (lf 882806692772347936) (lf 1859763) (lf 1859763)) (lf 105562445381696))) (node (node (node (lf 1409359877) (lf 83569594826776) (lf 1409359877) (lf 1409359877)) (node (lf 1515687) (lf 8265123228703135580212) (lf 1515687) (lf 1515687)) (node (lf 14966972619) (lf 134702523662358) (lf 14966972619) (lf 14966972619)) (lf 3260711)) (node (node (lf 1302667) (lf 83570937593880) (lf 1302667) (lf 1302667)) (node (lf 1466531) (lf 963875879145504832) (lf 1466531) (lf 1466531)) (node (lf 5704851481) (lf 7305586267904576503816) (lf 5704851481) (lf 5704851481)) (lf 3359079)) (node (node (lf 84023517546408279781031942) (lf 123152013983772) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548469) (lf 139646433263688) (lf 1548469) (lf 1548469)) (node (lf 123710025212065) (lf 828744804740546580) (lf 123710025212065) (lf 123710025212065)) (lf 918828887084204043)) (node (node (lf 10805829787) (lf 8634040091381441675308) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115943859833552900) (lf 117655798071382) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577650871) (lf 855785095410728998) (lf 16577650871) (lf 16577650871)) (lf 963882476215304203))) (node (node (node (lf 13221798021) (lf 7822230218754297856024) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 1053941276905127988) (lf 15772016811) (lf 15772016811)) (node (lf 14698602707) (lf 1103490771363348516) (lf 14698602707) (lf 14698602707)) (lf 3506485)) (node (node (lf 9731940489) (lf 1008905279020367900) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 954868682172563520) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350171) (lf 882806691161735176) (lf 122610379350171) (lf 122610379350171)) (lf 3506553)) (node (node (lf 18143619768329) (lf 8264952087519248678956) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200686117047) (lf 981896875664425036) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925227) (lf 828750302432985110) (lf 1925227) (lf 1925227)) (lf 963869285364187188)) (node (node (lf 53330676293657) (lf 1144008871808647212) (lf 53330676293657) (lf 53330676293657)) (node (lf 113263053914246) (lf 123153356193888) (lf 113263053914246) (lf 113263053914246)) (node (lf 3162371) (lf 891820490707484740) (lf 3162371) (lf 3162371)) (lf 1053958868151468043))) (node (node (node (lf 10268844169) (lf 918817891968155672) (lf 10268844169) (lf 10268844169)) (node (lf 846771849111306380) (lf 8265060179407863906358) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653250196) (lf 134703329247300) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3227973)) (node (node (lf 12013723795) (lf 105559827677212) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 1053947873974894656) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804045) (lf 828743704692031500) (lf 14832804045) (lf 14832804045)) (lf 83571943997464)) (node (node (lf 720660063086346376) (lf 8043645201829859950636) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691421881) (lf 8634040113371674230868) (lf 106115691421881) (lf 106115691421881)) (node (lf 69826438291535) (lf 7305649328194964455450) (lf 69826438291535) (lf 69826438291535)) (lf 1008906381149601846)) (node (node (lf 2885984291) (lf 864790092555223092) (lf 2885984291) (lf 2885984291)) (node (lf 129206375243971) (lf 1103463281693196296) (lf 129206375243971) (lf 129206375243971)) (lf 3293453) (lf 119856096542810))))) (node (node (node (node (node (lf 286725) (lf 123154362843232) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 1008905279020531764) (lf 15235063971) (lf 15235063971)) (node (lf 8634004080183119200394) (lf 1103473177297993736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3293455)) (node (node (lf 352267) (lf 1053925882802536472) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 8043735279319965663286) (lf 4228259887) (lf 4228259887)) (node (lf 5839052823) (lf 1103490773108179006) (lf 5839052823) (lf 5839052823)) (lf 3260743)) (node (node (lf 1220629) (lf 119852807815196) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1053954470104891464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 8191020978444014092300) (lf 69825498701911) (lf 69825498701911)) (lf 83571944226840)) (node (node (lf 1269787) (lf 918828887084433452) (lf 1269787) (lf 1269787)) (node (lf 869299194305118368) (lf 981901275053113428) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 811059) (lf 7453250302382673575962) (lf 811059) (lf 811059)) (lf 100064887242806))) (node (node (node (lf 1335431) (lf 9329115238) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 8265096207105371308084) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1695823) (lf 1103490769752735756) (lf 1695823) (lf 1695823)) (lf 3440925)) (node (node (lf 7527046280383705464964) (lf 8265105198911463276568) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 9371954895824997842998) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 5903624711100845686792) (lf 5839167513) (lf 5839167513)) (lf 3539291)) (node (node (lf 954846693886673028) (lf 1053958868151468060) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685041835) (lf 119853479051336) (lf 12685041835) (lf 12685041835)) (node (lf 140202699579551) (lf 7453232280287582666764) (lf 140202699579551) (lf 140202699579551)) (lf 9060515868)) (node (node (lf 1302559) (lf 8633995055385167888428) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 981902374564741206) (lf 15235375299) (lf 15235375299)) (node (lf 8523817079) (lf 7305793446681575456800) (lf 8523817079) (lf 8523817079)) (lf 117657073008712))) (node (node (node (lf 4630618117) (lf 774702703623634968) (lf 4630618117) (lf 4630618117)) (node (lf 1515657) (lf 1008905279289163828) (lf 1515657) (lf 1515657)) (node (lf 1679505) (lf 1103473178908606496) (lf 1679505) (lf 1679505)) (lf 3244331)) (node (node (lf 1433759) (lf 918828887084204060) (lf 1433759) (lf 1433759)) (node (lf 169328347856916) (lf 7822338327135587500096) (lf 169328347856916) (lf 169328347856916)) (node (lf 8120770585) (lf 7305604282303086018568) (lf 8120770585) (lf 8120770585)) (lf 3342703)) (node (node (lf 118209782161559) (lf 8053882908) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 8043735291414593568844) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 7305631310497920057364) (lf 6913040483) (lf 6913040483)) (lf 94564845453323)) (node (node (lf 12819095707) (lf 981879284820557868) (lf 12819095707) (lf 12819095707)) (node (lf 112163408068740) (lf 8634085152666482901082) (lf 112163408068740) (lf 112163408068740)) (node (lf 1810621) (lf 101166210727974) (lf 1810621) (lf 1810621)) (lf 112158239719435))) (node (node (node (lf 581639) (lf 810731503863889944) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 8265006136212335362102) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043744303020015894674) (lf 1103486373450989606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162431)) (node (node (lf 1319057) (lf 918834384642424860) (lf 1319057) (lf 1319057)) (node (lf 11437512784544503578646) (lf 8634040102376557953088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 8191237149027105013768) (lf 120410684874907) (lf 120410684874907)) (lf 3359103)) (node (node (lf 1677893641) (lf 819749695013699628) (lf 1677893641) (lf 1677893641)) (node (lf 17114325175) (lf 9371954907919625748556) (lf 17114325175) (lf 17114325175)) (node (lf 15772434634) (lf 855785094336987158) (lf 15772434634) (lf 15772434634)) (lf 1008905281906409524)) (node (node (lf 123705863954585) (lf 7527091336166825705524) (lf 123705863954585) (lf 123705863954585)) (node (lf 40136939708425) (lf 9371999954911015813216) (lf 40136939708425) (lf 40136939708425)) (node (lf 3449251) (lf 8191246189211708604484) (lf 3449251) (lf 3449251)) (lf 117657073123414)))) (node (node (node (node (lf 286731) (lf 123154362990688) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1144013269854912564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1103489669972656136) (lf 1679437) (lf 1679437)) (lf 3227925)) (node (node (lf 1400971) (lf 7896125281440327368728) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 954863184614424630) (lf 4228243495) (lf 4228243495)) (node (lf 135804653068487) (lf 1103492972668338246) (lf 135804653068487) (lf 135804653068487)) (lf 3195211)) (node (node (lf 46732801155093) (lf 8053653532) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107974297) (lf 1008922871206674504) (lf 101717107974297) (lf 101717107974297)) (node (lf 105785658223678075989245982) (lf 6272586616372495335436) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 1143997877296545816)) (node (node (lf 14698143899) (lf 1008900880974020652) (lf 14698143899) (lf 14698143899)) (node (lf 1597507) (lf 8634085149367948017748) (lf 1597507) (lf 1597507)) (node (lf 2007267) (lf 7305649331493499338784) (lf 2007267) (lf 2007267)) (lf 963875882433953856))) (node (node (node (lf 1597579) (lf 139647037456504) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 9371900851529957670964) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989319) (lf 1103473178103300116) (lf 6375989319) (lf 6375989319)) (lf 3211553)) (node (node (lf 647185) (lf 8265123213309972791320) (lf 647185) (lf 647185)) (node (lf 12282405043) (lf 1053942375477198902) (lf 12282405043) (lf 12282405043)) (node (lf 8120885321) (lf 7305577260705321746440) (lf 8120885321) (lf 8120885321)) (lf 3375457)) (node (node (lf 954862087250813060) (lf 117654455762972) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12013887643) (lf 123152013983816) (lf 12013887643) (lf 12013887643)) (node (lf 9371954918371161129118) (lf 882806691430170636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 128651921014812)) (node (node (lf 6375612447) (lf 8265096202707324796972) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 8634085150467459645526) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523800679) (lf 7305676355290286866468) (lf 8523800679) (lf 8523800679)) (lf 6711476235))) (node (node (node (lf 10000343173) (lf 8264916047727113371672) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 9371954894725486215220) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107603027) (lf 1103490771094913056) (lf 6107603027) (lf 6107603027)) (lf 3211569)) (node (node (lf 1187857) (lf 94564711235612) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 8633995066380284166208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 7305649318299359805448) (lf 1794139) (lf 1794139)) (lf 3424627)) (node (node (lf 7895918115861830975622) (lf 6715425585324827770924) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11732696719620923834398) (lf 954875279242330188) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 128658095751330) (lf 7453250299084138692628) (lf 128658095751330) (lf 128658095751330)) (lf 94567329103916)) (node (node (lf 14966841503) (lf 8634085127377715462188) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 1144034160576069722) (lf 56630151028807) (lf 56630151028807)) (node (lf 1720444884563640414) (lf 891806189405732906) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1008922871206674443))) (node (node (node (lf 1630343) (lf 8633895965198249279512) (lf 1630343) (lf 1630343)) (node (lf 3288702989) (lf 963870381587365942) (lf 3288702989) (lf 3288702989)) (node (lf 121510330785941) (lf 134702523826218) (lf 121510330785941) (lf 121510330785941)) (lf 3408193)) (node (node (lf 1812127763) (lf 100062269456412) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 981890279936835648) (lf 105015777091751) (lf 105015777091751)) (node (lf 990912328639266970) (lf 5534689831825006821388) (lf 990912328639266970) (lf 990912328639266970)) (lf 3506559)) (node (node (lf 101715094462613) (lf 819749696892747820) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200551833759) (lf 112158239932492) (lf 140200551833759) (lf 140200551833759)) (node (lf 876645) (lf 7305766419586253045782) (lf 876645) (lf 876645)) (lf 98962892029963)) (node (node (lf 864779649745617040) (lf 9371765743541136310324) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 58829979623499) (lf 128650914381924) (lf 58829979623499) (lf 58829979623499)) (lf 3227913) (lf 117656804851798)))) (node (node (node (node (lf 548899) (lf 6845923339) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 8265060178308352278580) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980293) (lf 134699302109192) (lf 13758980293) (lf 13758980293)) (lf 3227927)) (node (node (lf 80999653353768227677749252) (lf 9371864807339775852568) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 8634040096878999814198) (lf 12819226795) (lf 12819226795)) (node (lf 999917328870719638) (lf 5460866824533992112136) (lf 999917328870719638) (lf 999917328870719638)) (lf 3391829)) (node (node (lf 99516071190675) (lf 112156897542172) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 1144030862041055304) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162959) (lf 693631315811188748) (lf 123710025162959) (lf 123710025162959)) (lf 98965375057948)) (node (node (lf 18143888236557) (lf 94566053642284) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 116556286427220) (lf 13356277955) (lf 13356277955)) (node (lf 2023635) (lf 101165807566880) (lf 2023635) (lf 2023635)) (lf 105559961894923))) (node (node (node (lf 7158066364012550996100) (lf 83567715778584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 963869283149594676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695943) (lf 1103490770289606676) (lf 1695943) (lf 1695943)) (lf 3162407)) (node (node (lf 1302673) (lf 8634085116382599184408) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 9371999931821271629878) (lf 1499315) (lf 1499315)) (node (lf 8120967253) (lf 5903633718300100444168) (lf 8120967253) (lf 8120967253)) (lf 3391845)) (node (node (lf 84022336846697872777953286) (lf 1008926169741606940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366039781530) (lf 1144037459110920264) (lf 103366039781530) (lf 103366039781530)) (node (lf 6510338081) (lf 7453376395475658784780) (lf 6510338081) (lf 6510338081)) (lf 864785690750451723)) (node (node (lf 4228112407) (lf 9371900847131911159852) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 1053959967663226966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798647) (lf 828755801064947750) (lf 7986798647) (lf 7986798647)) (lf 9060679752))) (node (node (node (lf 13221601413) (lf 7084360455804573614104) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 1144013269855141940) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698586323) (lf 134701180649508) (lf 14698586323) (lf 14698586323)) (lf 3391797)) (node (node (lf 2214731785) (lf 918833285130780700) (lf 2214731785) (lf 2214731785)) (node (lf 9002857885867424645268) (lf 954868680830386240) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224209946) (lf 7305676339897124077576) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424633)) (node (node (lf 18143619768341) (lf 7822230229749414133804) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575583) (lf 8634040108973627719756) (lf 12953575583) (lf 12953575583)) (node (lf 61029808136231) (lf 8191246162823429537812) (lf 61029808136231) (lf 61029808136231)) (lf 954862086109429812)) (node (node (lf 53328528777241) (lf 94566053871660) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821732469624815622) (lf 1144034160576233562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114775742) (lf 909835981346619440) (lf 17114775742) (lf 17114775742)) (lf 116554944118795))) (node (node (node (lf 9740205143286557491204) (lf 864774698050256920) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 100063611781174) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364884) (lf 134703730999344) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3547567)) (node (node (lf 12013707411) (lf 954868679756480540) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1053947873035321408) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853197) (lf 6124985642184786214924) (lf 14832853197) (lf 14832853197)) (lf 83572212072472)) (node (node (lf 88520954912905) (lf 864785691287486508) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028272) (lf 8265105231896812109908) (lf 175926223028272) (lf 175926223028272)) (node (lf 827437) (lf 828750302701420570) (lf 827437) (lf 827437)) (lf 98965375615028)) (node (node (lf 1008911880453030032) (lf 8265006135112823734324) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 120410416455883) (lf 139646433427558) (lf 120410416455883) (lf 120410416455883)) (lf 3178765) (lf 119853613269003)))) (node (node (node (node (lf 1204357) (lf 9329115236) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 918833288083767348) (lf 12148056227) (lf 12148056227)) (node (lf 14832738501) (lf 1103469879031496716) (lf 14832738501) (lf 14832738501)) (lf 3195163)) (node (node (lf 112711552868493) (lf 954846690597830680) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369121227842879504) (lf 981884782378696758) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9076798001593970114710) (lf 828739306377019400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359067)) (node (node (lf 117108257235077) (lf 963886874261880860) (lf 117108257235077) (lf 117108257235077)) (node (lf 864792845495992472) (lf 1053959967663112264) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140202833862815) (lf 6272631652368769122316) (lf 140202833862815) (lf 140202833862815)) (lf 112155286536203)) (node (node (lf 1279039888305635348) (lf 8043699245025388494892) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 1053958869091172436) (lf 13624729795) (lf 13624729795)) (node (lf 1728691) (lf 891813892027105312) (lf 1728691) (lf 1728691)) (lf 1144019867797536832))) (node (node (node (lf 2483101701) (lf 1053925882802176024) (lf 2483101701) (lf 2483101701)) (node (lf 1368201) (lf 981883681524891700) (lf 1368201) (lf 1368201)) (node (lf 14966972615) (lf 1103489670912180246) (lf 14966972615) (lf 14966972615)) (lf 3309863)) (node (node (lf 1695883) (lf 1053925883742339096) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 1008911876090298432) (lf 1466515) (lf 1466515)) (node (lf 8120868889) (lf 7453160220494521352200) (lf 8120868889) (lf 8120868889)) (lf 3457383)) (node (node (lf 100615582834835) (lf 123152148201500) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548461) (lf 139646433280072) (lf 1548461) (lf 1548461)) (node (lf 15101321377) (lf 7305586274501646270484) (lf 15101321377) (lf 15101321377)) (lf 954857684640038923)) (node (node (lf 10805829783) (lf 963864886311043116) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 1144031961552830550) (lf 117111747289283) (lf 117111747289283)) (node (lf 139654554370230) (lf 882806693175001126) (lf 139654554370230) (lf 139654554370230)) (lf 1008918473160097803))) (node (node (node (lf 1105927) (lf 7896017195049270280216) (lf 1105927) (lf 1105927)) (node (lf 15771984035) (lf 9371999930721760002100) (lf 15771984035) (lf 15771984035)) (node (lf 14430134467) (lf 1103492970386636836) (lf 14430134467) (lf 14430134467)) (lf 3359031)) (node (node (lf 10805715085) (lf 98962757812252) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 9371900858127027437632) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 891813890416492552) (lf 121510733373595) (lf 121510733373595)) (lf 3539321)) (node (node (lf 2214797335) (lf 810742497637990444) (lf 2214797335) (lf 2214797335)) (node (lf 140200686117039) (lf 981896877006602316) (lf 140200686117039) (lf 140200686117039)) (node (lf 7449960523) (lf 7305631311597431685142) (lf 7449960523) (lf 7449960523)) (lf 981883680853491723)) (node (node (lf 87045020344130017658339344) (lf 1053936878858616876) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117661100425350) (lf 1144037459110953056) (lf 117661100425350) (lf 117661100425350)) (node (lf 3187075) (lf 999906881764573252) (lf 3187075) (lf 3187075)) (lf 116557293224020))) (node (node (node (lf 684626317392527492) (lf 954846689523990552) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103365704188044) (lf 918834386253217846) (lf 103365704188044) (lf 103365704188044)) (node (lf 1761367) (lf 134703463465030) (lf 1761367) (lf 1761367)) (lf 3293509)) (node (node (lf 14161207443) (lf 1053947873035026460) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 954875276826345544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197329612) (lf 7010429357724455305228) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 954846692946640920)) (node (node (lf 828750302635278484) (lf 8265006130714777223212) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115691421857) (lf 963886876543598676) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826438291503) (lf 6272640667264605274138) (lf 69826438291503) (lf 69826438291503)) (lf 100062269456395)) (node (node (lf 2886000675) (lf 9371810779537410097204) (lf 2886000675) (lf 2886000675)) (node (lf 129207314784459) (lf 1103464381204840456) (lf 129207314784459) (lf 129207314784459)) (lf 3162383) (lf 1144034161448697946))))) (node (node (node (node (node (lf 548869) (lf 123152148201483) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 98962757976116) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 134699301601288) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3326223)) (node (node (lf 614411) (lf 83570937364504) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8265096208204882935862) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 1103490773510832196) (lf 52232641372183) (lf 52232641372183)) (lf 3293511)) (node (node (lf 29139004465171) (lf 123151745351708) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 112158239719496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 666609718046916620) (lf 69825364451415) (lf 69825364451415)) (lf 83571944243224)) (node (node (lf 10404098780955983101962) (lf 954857684640268332) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115624304800) (lf 9371927890719907987540) (lf 106115624304800) (lf 106115624304800)) (node (lf 679987) (lf 891797393312710682) (lf 679987) (lf 679987)) (lf 105562176553024))) (node (node (node (lf 1597575) (lf 139646433280011) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 954862083760619572) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1103492968776024076) (lf 5302214727) (lf 5302214727)) (lf 3490077)) (node (node (lf 918828891648401546) (lf 963853889852588056) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3691421747) (lf 1053942375477182518) (lf 3691421747) (lf 3691421747)) (node (lf 6510272585) (lf 6124985639985762959368) (lf 6510272585) (lf 6510272585)) (lf 3211615)) (node (node (lf 954862087250813074) (lf 116556286296092) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685041819) (lf 119853613269064) (lf 12685041819) (lf 12685041819)) (node (lf 9371954918371161194702) (lf 828755799320117260) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 6711115787)) (node (node (lf 2214846491) (lf 918828890037256236) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 9371927891819419615318) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121147495) (lf 7453376406470775062560) (lf 8121147495) (lf 8121147495)) (lf 123154362794056))) (node (node (node (lf 2483200005) (lf 7527046284777389129752) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 1008905279423381556) (lf 101166211170440) (lf 101166211170440)) (node (lf 1843345) (lf 1103475377931894816) (lf 1843345) (lf 1843345)) (lf 3309867)) (node (node (lf 1695903) (lf 954857684640038940) (lf 1695903) (lf 1695903)) (node (lf 169328347742228) (lf 7896125303430559924288) (lf 169328347742228) (lf 169328347742228)) (node (lf 12691792315561036808216) (lf 828750301493461000) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3482023)) (node (node (lf 118209782145171) (lf 139646433263644) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956087) (lf 8265096220299510841420) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 8191075026037589147668) (lf 7181492323) (lf 7181492323)) (lf 1053936877918584843)) (node (node (lf 14966579355) (lf 9371927868729675431980) (lf 14966579355) (lf 14966579355)) (node (lf 116561454579844) (lf 1008926171352268890) (lf 116561454579844) (lf 116561454579844)) (node (lf 16376365244) (lf 7305793449980110340134) (lf 16376365244) (lf 16376365244)) (lf 963886877550231636))) (node (node (node (lf 1122439) (lf 9371756720948718764056) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 864791190724673590) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1103489671985922086) (lf 1744981) (lf 1744981)) (lf 3309887)) (node (node (lf 1204243) (lf 954863182198259740) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503480342) (lf 963875881427320896) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999920078253867210) (lf 882780301137838088) (lf 999920078253867210) (lf 999920078253867210)) (lf 3383707)) (node (node (lf 2214797321) (lf 7527091331768779194412) (lf 2214797321) (lf 2214797321)) (node (lf 17114325167) (lf 1053954470105088076) (lf 17114325167) (lf 17114325167)) (node (lf 15772434602) (lf 882806692101259286) (lf 15772434602) (lf 15772434602)) (lf 98962757812231)) (node (node (lf 123708011454623) (lf 8264961099116549947444) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899528713) (lf 1144037459111116896) (lf 4899528713) (lf 4899528713)) (node (lf 3547567) (lf 891820485741428804) (lf 3547567) (lf 3547567)) (lf 117656804704342)))) (node (node (node (node (lf 548875) (lf 123153356161035) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 7822338320538517733428) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1103490769484300296) (lf 42336231399437) (lf 42336231399437)) (lf 3293461)) (node (node (lf 1663115) (lf 918817893578801176) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 9371900852629469298742) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 1103503967784779846) (lf 122609976533143) (lf 122609976533143)) (lf 3244363)) (node (node (lf 46732801187861) (lf 139646433034268) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 116554944118856) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195735) (lf 828747003226963980) (lf 123710025195735) (lf 123710025195735)) (lf 94560953008139)) (node (node (lf 14698111123) (lf 94564711465004) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 1008922872817385556) (lf 4765294659) (lf 4765294659)) (node (lf 2007251) (lf 828753601639006240) (lf 2007251) (lf 2007251)) (lf 981890277923356683))) (node (node (node (lf 1335443) (lf 139646433427467) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8043744285419708792884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 134702523645972) (lf 7449731143) (lf 7449731143)) (lf 3244321)) (node (node (lf 81605370723245044590002182) (lf 981868289704280088) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482931) (lf 100063612026934) (lf 1482931) (lf 1482931)) (node (lf 5839069209) (lf 8191020976244990836744) (lf 5839069209) (lf 5839069209)) (lf 3408225)) (node (node (lf 1237015) (lf 117654589980700) (lf 1237015) (lf 1237015)) (node (lf 104466222563498) (lf 123152148201544) (lf 104466222563498) (lf 104466222563498)) (node (lf 9371954918370892693662) (lf 891813890684928012) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8053293067)) (node (node (lf 2080595991) (lf 954857685714108460) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1008923972329013334) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523800663) (lf 7453250307880231714852) (lf 8523800663) (lf 8523800663)) (lf 9060532296))) (node (node (node (lf 13221568645) (lf 774702705502683160) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 98962892423220) (lf 11745468587) (lf 11745468587)) (node (lf 6107619411) (lf 1103492970118201376) (lf 6107619411) (lf 6107619411)) (lf 3260721)) (node (node (lf 1140957193) (lf 94566053412892) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 918839885153534016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 828753600028393480) (lf 52232909840411) (lf 52232909840411)) (lf 3252619)) (node (node (lf 7896026205551489900678) (lf 7084360466799689891884) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11732696719070564040734) (lf 8265105227498765598796) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6778806309) (lf 891794094777827348) (lf 6778806309) (lf 6778806309)) (lf 864790088797028363)) (node (node (lf 1318945) (lf 1008900882584829996) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 119854821326938) (lf 56630687899719) (lf 56630687899719)) (node (lf 1720444884563640382) (lf 7305793452179133595690) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1008922874092453972))) (node (node (node (lf 9739988966106397196292) (lf 819738703118647320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020201997) (lf 1008906378532159542) (lf 3020201997) (lf 3020201997)) (node (lf 117112149942421) (lf 16443179056) (lf 117112149942421) (lf 117112149942421)) (lf 3440961)) (node (node (lf 5570224147) (lf 100062403674140) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 1008911876358930496) (lf 105015777091735) (lf 105015777091735)) (node (lf 999919527894007962) (lf 5682263784414951669772) (lf 999919527894007962) (lf 999919527894007962)) (lf 3539327)) (node (node (lf 88520954929289) (lf 8633895976193365557292) (lf 88520954929289) (lf 88520954929289)) (node (lf 9371810785588483047582) (lf 1053954471044661324) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876621) (lf 7305793441184017317910) (lf 876621) (lf 876621)) (lf 1053941277911760948)) (node (node (lf 1008894837821472912) (lf 7527136372163099492404) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99739700883462732043010058) (lf 1144042956669141092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3260681) (lf 117655797940235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974808587) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 918833286741590068) (lf 55528894275589) (lf 55528894275589)) (node (lf 14832738507) (lf 1103463281961631756) (lf 14832738507) (lf 14832738507)) (lf 3277079)) (node (node (lf 81000833945388945089052676) (lf 7896161310237346398232) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 8265123229802647207990) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568553951382) (lf 5534653800828964536328) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3490133)) (node (node (lf 117108257235091) (lf 1053954470104891420) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703129) (lf 1008923970718318664) (lf 106115288703129) (lf 106115288703129)) (node (lf 140202833862871) (lf 828750301761896460) (lf 140202833862871) (lf 140202833862871)) (lf 100064618266652)) (node (node (lf 15944730714125) (lf 1144008871808401452) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1144030862041186388) (lf 13624713411) (lf 13624713411)) (node (lf 2023603) (lf 891800691847594016) (lf 2023603) (lf 2023603)) (lf 105562176946240))) (node (node (node (lf 1089541) (lf 954846689523630104) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 963869284357554228) (lf 12416508069) (lf 12416508069)) (node (lf 1827023) (lf 1103503964429336596) (lf 1827023) (lf 1827023)) (lf 3211559)) (node (node (lf 1433745) (lf 1008889887468552216) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 918839882200711232) (lf 12282388643) (lf 12282388643)) (node (lf 6510256153) (lf 828744803935240200) (lf 6510256153) (lf 6510256153)) (lf 3457381)) (node (node (lf 84023517438318590189256710) (lf 119853479051292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104465551409306) (lf 128649974808648) (lf 104465551409306) (lf 104465551409306)) (node (lf 193520556818464) (lf 8191246158425383026700) (lf 193520556818464) (lf 193520556818464)) (lf 94567060275244)) (node (node (lf 6375596055) (lf 8265105209906579554348) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 117655798054998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114783959) (lf 101166210220070) (lf 17114783959) (lf 17114783959)) (lf 139647037456456))) (node (node (node (lf 11074183301) (lf 810731500642664472) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 98964100399156) (lf 15772000427) (lf 15772000427)) (node (lf 14295916739) (lf 134702523777060) (lf 14295916739) (lf 14295916739)) (lf 3424565)) (node (node (lf 3288473609) (lf 954862082686615580) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 954868680964603968) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 882780298319101960) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3449251)) (node (node (lf 13745439023113) (lf 7896017206044386557996) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114341567) (lf 963882478497087564) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219110) (lf 6272586621870053474326) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 954862082686615563)) (node (node (lf 35736342732817) (lf 1144008871808630828) (lf 35736342732817) (lf 35736342732817)) (node (lf 98531217821735768159698950) (lf 123152148234336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140204243140798) (lf 882809992917844030) (lf 140204243140798) (lf 140204243140798)) (lf 116555078336523))) (node (node (node (lf 9740205143287027277830) (lf 8633941001194523066392) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103365704237220) (lf 7822338321638029361206) (lf 103365704237220) (lf 103365704237220)) (node (lf 1098995421161226388) (lf 16442572848) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178821)) (node (node (lf 14161191059) (lf 981890277923356700) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 105561170149440) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305045) (lf 6272559594774731063308) (lf 15101305045) (lf 15101305045)) (lf 810731504870522904)) (node (node (lf 101715631349909) (lf 7527136367765052981292) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028256) (lf 963886875201421396) (lf 175926223028256) (lf 175926223028256)) (node (lf 630829) (lf 7305631313796454940698) (lf 630829) (lf 630829)) (lf 100064618414134)) (node (node (lf 1335331) (lf 864790091213045812) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 1144042956669255786) (lf 129206509478091) (lf 129206509478091)) (lf 3195149) (lf 1053962166686400523)))) (node (node (node (node (lf 1335429) (lf 139646433263627) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 9371864822732938641460) (lf 12148121765) (lf 12148121765)) (node (lf 13758931085) (lf 1103473177566429196) (lf 13758931085) (lf 13758931085)) (lf 3244315)) (node (node (lf 112711552835717) (lf 8634031073187070640152) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 1008906378800791606) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510272597) (lf 7231754255613330292744) (lf 6510272597) (lf 6510272597)) (lf 3391835)) (node (node (lf 117110136316053) (lf 981901273039798300) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819341491) (lf 117655797940296) (lf 12819341491) (lf 12819341491)) (node (lf 122610245099727) (lf 828752500785184780) (lf 122610245099727) (lf 122610245099727)) (lf 116557292929052)) (node (node (lf 1279039888305635340) (lf 8265060173910305767468) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 9371999948313946046548) (lf 14161600707) (lf 14161600707)) (node (lf 1108019663920054450) (lf 909828290536620064) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 112159246352456))) (node (node (node (lf 4630585349) (lf 83570937004056) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 8634058110177997701172) (lf 12416491657) (lf 12416491657)) (node (lf 1695949) (lf 1103490770423824406) (lf 1695949) (lf 1695949)) (lf 3326247)) (node (node (lf 1302663) (lf 810742494416699420) (lf 1302663) (lf 1302663)) (node (lf 1482805) (lf 105559827742784) (lf 1482805) (lf 1482805)) (node (lf 8120967241) (lf 8191029983444245594120) (lf 8120967241) (lf 8120967241)) (lf 3441003)) (node (node (lf 118207768879251) (lf 1053965465221333020) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559221) (lf 128650914381896) (lf 12953559221) (lf 12953559221)) (node (lf 15101304993) (lf 828747003763834900) (lf 15101304993) (lf 15101304993)) (lf 981879282806915083)) (node (node (lf 12819112095) (lf 9371909854331165917228) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 1053959968602800214) (lf 117111747289221) (lf 117111747289221)) (node (lf 25233924214) (lf 891813892429758502) (lf 25233924214) (lf 25233924214)) (lf 112156897542155))) (node (node (node (lf 73735) (lf 8043591147639215128600) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 1144013269855305780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 134701181157412) (lf 14430134419) (lf 14430134419)) (lf 3424567)) (node (node (lf 1187981) (lf 1053941275965161500) (lf 1187981) (lf 1187981)) (node (lf 65424633159703) (lf 8043744292016778559552) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066955) (lf 999900281473581064) (lf 122610245066955) (lf 122610245066955)) (lf 3187075)) (node (node (lf 1677910025) (lf 8633886968994110799916) (lf 1677910025) (lf 1677910025)) (node (lf 140200686117023) (lf 1008918473428697164) (lf 140200686117023) (lf 140200686117023)) (node (lf 61030076604459) (lf 7305649325995941199894) (lf 61030076604459) (lf 61030076604459)) (lf 1008905279020367879)) (node (node (lf 87046200935750735069642768) (lf 9371999926323713490988) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117661570228358) (lf 1053965465221382240) (lf 117661570228358) (lf 117661570228358)) (node (lf 3227907) (lf 999907981276201030) (lf 3227907) (lf 3227907)) (lf 116556286296075))) (node (node (node (lf 1138699) (lf 963853888912949272) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 918834386387435574) (lf 1433647) (lf 1433647)) (node (lf 5839151175) (lf 134705074077790) (lf 5839151175) (lf 5839151175)) (lf 3162439)) (node (node (lf 12013756563) (lf 105561169854492) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 963882476215304264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (lf 954846693215076376)) (node (node (lf 828746454143238280) (lf 864785693166534700) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691389089) (lf 8265123246295321624660) (lf 106115691389089) (lf 106115691389089)) (node (lf 13503516619794991923246) (lf 828753601236353050) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100064887078966)) (node (node (lf 11208532131) (lf 918833285130944564) (lf 11208532131) (lf 11208532131)) (node (lf 129206509461699) (lf 1103466580228128776) (lf 129206509461699) (lf 129206509461699)) (lf 3211535) (lf 123152013983751))))))
set_option maxRecDepth 524288 in
private def p24907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8be031822e8277018409d413780c204da09cc061027104d6030813487df021c1f740978102025a126c08504990fce04383f28d671b5c366465f8dae197a311c6e30c45177e36785de8c671b3c319460d8d9e1832345c6df1d65176e36f85da8ceb1b7c34546738cea19ca314c6750c511ac635986b08d471acc35146978d661a5a313c6b30c4d1aee36386bc8d6f1b1c35b45898dce1622355c6e70d7519a633486c48d531aac361469b8d821aa233cc6c10d3518c636086308bc31b8433c45898d92162200bc5e1002d177e2ef80168bb7176c00b4e5d80c63972767c1a71d9d38e619d8e389c5b02347164403811e100a054c0890151029604480a485a3168c16842d38b460b4a202c08f080910260478408846b01ac11a425f811a097a23ac5a108e9052e034814a829f01a40a7415180d20542051c0890145028604480a0814f0224053414d80d2053223dc5a108f511de2d0847688e7168423944798b4211e2167c5a3059d0b562d182d4859b168c1664101811604020c8c08b03210f7603683dc87bf01b41ef4e118b4638421ecc39d07b12b860358ae09da7059c0ef4ed180d206f40b8814a8c7706f403481690c753b3e04180eb0326061a766c54900693a6606b8e989d970d0c13b429f850a036414f4e058a7a381214fc373053d3b26019822487b7008c01883da87c301b41f04ec78a5a14bc22d84ec8ccf1aac33346938cd21a4a30dc6df0c3504f604080d304d2010c04a4103827a040a301c04f1be501f6033807c8457018c11540af8c0602ba762c437019539ce739809883bb0dcc0ee4ec38cfe17a2760c61d0d0139e60b881ec845b08b40574e5d85123972346c6810d071b843464407811e101a286c5cb0a1918060578e79026d17f605785fd0c021b7c36785e90d0601c400383d08817023c2054ebf85ba18f275ec03901313aee22280ca8c0f181c0574eb9815e17f436f85e900e53ade02f815b026d3ad62af83f29d6717f40574e5f9cbe08aa365c6e30d961622758c05f1d6101de02f80769d6300f40374e8182b60354141863c9cef017c7374e6986e60a8231ec05f1cee1aac31e8229002200147344e7780be17c430c8e80845b39dc1164eaf8c2a187a33dc6cf0cf51a2633486889ce739cc05745ff8bfe02ba756c05f019e02540388eab8bda17e2323c44f0a02134a124c085049117ee32386ab0bf53aa636a866e9d4f3a9c084810d12493a9e44f810f10793a96374869f8dc61a7a36ac6d70da9181630280ae8d2b1b8c34a4ea3861e0e0a750c5af0a0a174274fc4c514e51b9637386e51ca9182e30586e10bd5178e06d85e29cb302d405d8e588c831b7c32046398d9e18e22f6c6cf0bd93a660318e989d3b01840578e7902753a6e1618e7d9ca216fa2fbce7d0bed190e3218e7d9cfa0a72070c04d01c13a6601d806e9ca7394c2df4e9781b23a0a74ac6e10bed3a4e37086429cef39dc31c4e8780c63a1a748c08901be0282739c5fd0dbe17d231ac0d304d20a722f1c089009602822eec6350c7a17742f185e90d0e39ca747c601015d39ce73980729d1b1b3c3414e8b8c7a1aac3434e898ca20a72743c1fd04553a161c9848707ad3a0e05785fd0bba192c14e4e8180de000c09a4e7f8bee39f6370864c9cf7023c21980ca9ceb39d405746158d9e185273cc6151cef1b3c3004e758c06384c09a46518bc61942739c00707a539c60448e588c231b7c3084e6f80de396e0578e5b0bd1399e73386349cdb1b7c31a461d8dc2187233fc6df0cfd39ae31581de8c7703c40a546178c2e1b0431d4e69826a01bc3088e678dbe17a2732c62d1cc71b843054e09811e3822730c5e30c79397e31e80af0bc6181272ec1fd0451396e36f85fc9cb301440504ded8b4a37b2331c5a50b7d179e2f386629caf05141814e558b4a1742729c2c51ca31b4c32ac6e30ca939362d18e4c8bcb1b542f2866f06e9393e07281f29c9b0ab41674e4b820a0b12724c5870589391e70680349c8b16c42e84e4383b60dda32ec6e70cb939060ec83769c7f16ac2df46578cae0ddc2f2866e9c7b1b9437386529c770a9c1624e398b420abc08f82ce8d9b1b342c4469d8d3a1b9c3104e378dce1a7271ac5e50cbe0b92719c6251c631b5c32b4e2f805e00c42a64e2d8526097a715c5b1068e0b8a101c20304020cd2714c331066a0234100829504bd389e1ab83309c4b123c244810289370e7424d4e23811e10e41ce840a9c43168c18a833f0599387e14e86350dbe192a70ec33d0669199636f86649c370d042e34e198172031c0f74e1780da0f6a070c06701c205d403e4e158d0a384e36086169c230cec15782cc9c1f02f406180349c1b080c102859e9c1701b421c83da87b301b421c83d89c1310ec2054e078b26166424b4e05886e07042944e038a0614da700c0e1037a05bc0f741f5816602fc0f941f183ea02d40f84dff867a260a24dc08f0872100a24ac49b0b2a12526fec53f0b8d37ee29c85c68a7707040f7853b0b8d37e66fb84949be3023c1cb8df09bef10d4295c06d072a0f6a293c52b018e149a6fac1c10a7a10dc2964df380ce038c03e4df1882a10cc20146b58dc61ad26f7c4f90b8d37b62df85cf0da237ae37386e4820304040c84de988ae116401a4ae1840e0a4c11a4abb957612a42568abc95772aec25f8ae095cf2b9c57984a71585) (q (ReplayFast.packedGroup 6 0x1c5437c810f0dfd1c5608581090eb11bd637a8715021a1c827dbc45509d93ed6044808d04f53ece1a08fb09f5b0b947d685be9f63022404682789f5f023c04685689c6b38d43754fad8bce1b727d5c5170a813ea628184d29f4f0d041c540a580aa02927d2c14508a611cc24b849904df10f4295420b8caa09bc16342098412082c2cf43f3884e0e4c1eb868d07e53e8e03181f90bb53e8621583930aaa0f5a7cfc0ed0c013e7604384290d153e6e06980d919353e6608d82d49f2f070406549d997d215d44ec46e58dca1b42173c06905cd3e567c580cb01160cd2797cf2f07a13a960af8cec8b073a9426942e780da1252170c2e10b060b9a321c55f0c853e4e26783ee9f23015c0944f8f8abe0fc27c6ce8b0bf13b760248edc9f17023414a80ca9f13035c0374f8788d2131a305c3e908d2182c0384f8581d203b4677460b8c160442757c66d06ed18060308600830f03a40cb81af030e3abc09b4f8384ca07f41244f8180b600d27bfc341013a09e27bec391071e37527bdc28103f6098c1254f79838603e40a84f6f887a0f7a411ce310cdd20561a882b5065d1fa610f82cc8faf047c18b82ce8f8313dc2e347b189ee11ca096c45b09d1049e096801d024d136614a836e8793136441143c1878200841e444d989b23dbc3eb87c108ea114c3d884ad0fd11f067b787d7102a13ec2b987c09eef13cc22a84749edf12e43d84f6d855e0cd27b4c45508f13d9618b82d49e9b16ec180482788a611da410c2a7068e0b923fac4f70edb114c23a4745867e0b3a26cc105010602047b484d90fea041404180870c4a18847188e3709ae161c3a2876c900f16ec0a283008e8b188404184d90fea021c71b8f450fae16847b788071e9a1cae19d85c68dd3095c70e44d989b2115422d87d709461fa226ccf6f100e13c408284d909ce20542b685731ef1136626c882709fe16947b686e90ba20d14278808301021cac0d086251c623ddc7bd84e31efa0cbc7bf874504ae20842b78f649eff15d440a4f7d867a0ca43a285690ae220827bdc4ed06620cf43a285770ae23de63e083fd10413dde15282af0ed93dd61a283309edb188c7b64f7389ea0ff42734f718b76051424b4f6f897e1ec27b6c08301023da27b5c50309a93da60d0872a8edb0b143b6479588aa139a26cc795100e3da428b87e909b21a8436a88230b5216fa7b4c795100e3dac27b8f690fad3dae26c86a50c521e54403808301021cac0cf81cf0a813d8e19e85c689b33d8c3eb8795100e13647b4c7b109423ad43f44f679d520dda7b1c795100e3d342d085c71ec63d9622187c09ec715dc19e874489b3020c04384ff0a22145c3fa87e9089e13627b0c10f03413d7e19185c69ebb124c6fb84729e9b020c04384f109ee3d323cac79510293d363fa8f450fad1e567ae8f4d0106021c2b987c109ea13ec3fa872b0fae17547a286a50c523d3c1ab87949ebb20542b6857510421d147adc33d1eb3095c2e38f578b1a159a7aac2570acd3d4e12b832e9ea3080412f4f4f810602047a54f4d8b6e1fa425488229e9707640cf4f49886e3d1e22380ca9e8b113426b4f4380c61a1c7468e611d1e00341154f41810e10ac3454f3f811203740654f3d89ea13b279dc05501453ade0728eb69e730f4c79bcec300e53cd60e080e51d893cce0cc809486970a141b9834a9e630a141b986050cce0d2a797cec300e13cb61f383e91ba53cae02580a29e53008c0c8451f8a3e3c9e22d84e69e4b13840804ef1812a3bc40ef4f23836a0b7409a4f2188b613c428784e69e3f060c0a54eef872a3bba766c54b1d993c762a6859e9e370e841cf859e9e33013403e4f1785ba03a472e861702693c5621a8e169e27120c09b46b38d661a84268451b8a36174a788c44d09a1399e0fc8eb11cce08a2787c2ad05993c3603481c901953c2e2db85170bad3c260388f079d56025a782c1cb02953c0e067803900dd3c061458e8e9dff03242244efd89f6171a77dc36f056a0cd277cc35501953bde1c783d09deb03c40a84ef3829a00c41f04ef19d2a18b2777c43d1dad3bb621e848f07bd3bae30685f89dd310f41f04e5f8bda183430a8e5f00e117ee06c8199008217ea773c4fb08e917ee13285fa9dcb10d42244ee38842028a770c03307893b7e09b86110c1139ae3458e6a9dbb11a40884edb8ad6152c1124ed983fa19041264ed7891e0f8276ace0d04493b262c486529d7b09840504eb78a7a07ca75ac5b70ba53ace0e480f1029509d613a80a09d5b03b40d385f50c36061a745c5ed00dd3a261ca83c49d0b037c20f80a49d030e541e34e73824600bc1124e699d1217c22fdc0950bf6092a72fc111094204da1cdc0e503dd0e661cd83990b3d382e2db85170ba52b9e32e86528c870a0413181fb0c86092a182c0e508910bf617e859706092aee74583d28dcf012c06d807c8dc7008476446e1810239ca36fc0631cbd08b6031822c8bbb01942ee46d7873a382a367c2851cd11b360438eb48a1b10c428646c988523a12363c0811d591b1655d8ae68d8706a475b46c183523a0235ec0811d7901ce02f807280df017c037407580be01d2038c05f00e1061e04181868453018c114409981020262125c0850495062604181888317020c0c543d580ca0f521e9c06507a50256040809487e3021c1f843d180ca0f421ebc06507ad) (ReplayFast.packedGroup 6 0xb9c31e82df05b6120c38083190fda394c3ad4cd789fe0b9c6554cad81ae0a0c34586010bd2000c0374cab8fc6202625384ad101920163bd837b09fe0b9c0368069100a0f9c6b484830fc520163bd806d06f613fc173806b00d2019c1f38d511ad231f40af84830e02091c0c08dfd067a20123bdc37b09fe0b9c03680670ef6337424083e319ce336a3bdccab06f613fc173877b200e05dc40484810fc52026036806900ce335a3bdc37b195613fc404854102ee1dec2e3480990121502655c37b09fe0b9c036806900ce32b4651848707c632ac673cfd30fc71f8c25f87ec99af32ec66584830a6a1f8a3b8c3e9190d0dee3b883e706f5204e0fe86de900b006401282cb04491d861448e8686f71d843b8806d07d20dec7e98dda86f71dc41f48761100a204c66b8fd306f533662dd8fa486f7035c221853d0a72030c036806b00d2009c6d28d6f1b8e321c6f3815b0d820b741418d530b8e0b5c6f08d3306f600e4288832100de100c6e785e91bc6157c76c4cd780da3f4c7964cd1895a12843ee4c8f81ae01b40358dab1a4600f41348f8d0d79204e0368ddf191e0fa46f28813193f327c2a04cc9836a3afa372c6e50cc5327e2e3880982ee008c00c82c902451dc64028761101201b4035806900ce14f43b88cdd199e32dc66381811ffe409428b870d0e121c1e2d286630da237ac2e685550e0d1dc63b0880510121dc46a0806d00ce332480c8d5319420f8c64f4cc980da01ac03380270032332466983e3078a3342664c02700320f146644ccd84d23a0a664c53d0a7201b40338d450b8e33241648ccd19c615546734ccd80da019c1f18ccd19b133266a2853d0a7201b403385c70592332466b83e319b13326048808100da01a4033805d05063e6c6668ce319723324673848502ba06a421786012042004c1eb4ccd80ce02447cd806d00d20f8c0228cbb199605740d48d551de209a41208ccc9aab02fc0368067004600640ca812b198a3c943d84d53816600640514d4580da019c60783e318193506221876099cb16ac657ce7d1c75329e01380190b420f1a404c06d00ce337c67483e319ca2024409c0270032107423883c29013400c173854102ee1c0426287ec8ef7008c00c85a30b4204a23b0c771101a1d8425c87ca8ec31dc44068805098a12b438187e3023e33048028761102616ec331877b0da6195471d480580ce01b44028cad1aaa01a469e80b30032329c29e817b02be0fa46a98caf0e02128437e8f771e522024658c41f014520260368d4110123512657c06700da32b40348d3d02be14f40bd8d45004e00643fa850f07863ca420f8d41101320246804ca78ee22014033806d195a030c059880d08920fa425c84ad1aa61f2c3f1841d0ed920161f388049013065437948058ee2019c65788092016201403480670a7a05ea402c06700d6329c65885551009402e03383e31956402c38184c51019402e3fa900a9013019c6578809200e019c0348ca30a7a409465250278b121b42812c15d090a1c02404c067195e01a4651877110123294242853d0fc520260338069039e05ea400c8010ada2022810c6851d1a384c747800b026d1dc62998770905b16642c984988f2f1a0c31b4781851a3afa3b8d021018602fc0368069097e12cc26084a70fba1c243f685a1023e125466090050ee214b441685bb09e61e0471d86531bd639141a38fcd0f2d408e32a82c6a043030c0598449097e12cc25387dd0fda407e27d876ca03b33c40d48ceca03712fc3844eeb83323baa6bbd01b1aee065c68c501b8332064c6885019804e00641e2501780da01a46ae81571a89405627a8f28a02716942e6501187fa15927f7c1f91fdd403e1c98fa10d1a0fba806c39307dd3e7e0d78f9e9e5302fc794500b804e00641e3437b818202fc1bd4cc18b6e40121bdc37b06dd326e32a82c29933326464d8197198132660cc819319313bae04b8eeb02213ce600a80051e714026804849f09661e8a804c7a709421f8a803d00720121f8c26087a2a01312ac25787a6a00f1c0c37d84a70e014016036806908a61262801c06d00d2019c65f848519d13ffe7ff806900ce40060ae8cb69fff019c6634ffd9ffa056c0b08d3a9ffb350c0ab8d5a827708bc30b813a9ff702fc05981ee9ff30d1c72283751fef19cc3774ff586ae3fce19c83868eab1c443aa434b83560d2a7f8c5bb1e353fbe14186de8bbb1774115420d8b3216741064fed84be3fae15a8fe9867a0cc27f3c38f07c60f427f2c1f9051f0a3c1154fe38042009c01680331bd211da7f0c67b0d1d3f7e2dc85d49fbb0a1c0698e8e8d230fc42bf86a90d21062e267818a9fb701840db86049fb30e942cf4fd782d2053228fc4f507ea147a7aec51708a63d7240ac33910293f567ea8fd7107604344914fd78212043c44e4fd590c623740858a269fa7009c00c844307893f46034806703d605ea3aac6f30dfa043c37b47118eaa1c44086871e8eab042c08487549f9f1a740cf4fcd8672171a7e5c4531f9316ec2cf4fc78b76125a7e2c1bf1f153f0e2dd84929f830acc08c82d29f7f140c2684fbd868e0dda7ddcdb51b82157c6e24fb989fe14da7dbc33f05991d660478089005a006c3ac4d3f9a8634fc0ca8cfa8eb30f1c21147438ae61d0a390c2a702120b1238ac31b062a048a37fc08f011613cc7db46f58dea))) (q (q (ReplayFast.packedGroup 6 0x1f8622a84e88fbb0e541ee47cb840e38b23c6c43b09c614b2392c54907f6159238fc03b1f110eae0e4836e85b7095c13b428f809e01f213ac545204e16fa133c555051d025e16d809704ea0f9c0348067020a0f8c65c88050e4a32f464b83ab04ce0b9c65f84810fda01a403380bf004612e43ee87e1099e0644659426780d2019c082853d02f632d40b1826687570eac655463383321c7a10cc5f90c6608623bcc4fb08f11c261a386e48e07138c0c846f38352036430046f18102021c6924275812e0f9c13a428980d201b424a80c3017e0a221d5c0c3017e01b40348027003212541d583c305133ddc660852c84eb0b6c0ac8097090a0414035806904ea073c14486f10a7e14f47e882e70f1a1fb425c87c708ea16542ce86f306ee0d1418385d70ef20d1c3f846f38cde1b542df85a70fcd1bc606180b308921f8c1d5d01f0f9612cc25c880c851301b40348701092a14f41d5427582b21214082806d00d2019c0bd8701092a0eac28782750e4a3ca414443aba0361c0a144c06719321bca13ac701020a209c37e84b90e11099e0cc86f2830f02fc05981ec82af06dc2438136812f061c16d806900da025c6b4815704ea019c082817f1ff614f41738c9f1bbd025e0c382db004e00641d586f102ca0f1403687251a56033c01d840d012e17ac0374097819e01b40348d6300d636e401d8e95012e026412081971b62361c13382891b9a399c19582dd1ba11bc61d5827505b6061c39286f0900b009c00c8771882a37c47bb83c28de31dc40138019078a105420680e902ae035c01d806d017e01bc2f485eb0c223a541208c8f05063c8c3788d31100a0dfc75b46f180da025c04c81970c7a09943788d7b065636b2402c06d00ba34dc69a81b71f391dc606b803b00da01a40b2806f0bd63a543928d092032103404c82690482357a392c0b3003232c238fc26901291bc603680691abe36cc0748f22875709d40c382db00da1dc41d5837f070201b405f80b300d601a46fe81ef02a63cb406b83e91ade371c6f0828319910eae0368f2d0ee201b4035806902ca0fa46b78dc701d23a642f4861103ea01b40348d6f00d6371c7918de11bfa14f41918de51b1206cc789427580da09d46cb82db00da01a413a8d5d01d201ac6c88d9d020a061c80b8e99050617a432086111e46368c1d586f11a3235dc1958f831b251bc616d818704ea01b4082901700d6364474c85f10ca20a0c06b80b3003220121d5c06d00d235740748105202e01ac6c88e990bd217ac7318e9501ae00ec08884670e3e36941d683ab012e34641208d8d1f46021c37884191b4d1c7e036802700320f0c206841f012e3462382c1d105350a260368283051a0a246e8832b1b9909d6036806904ea06a40d381ab1ab235b41918275035201a403681ad1ae2069c6ac8c3f1bf601a40368c3f018602cc22490150b8d09d60c382db02c2035401d80c3017e02cc03680230e0a112420682751942329c2e384fb09ea10740c88d770e3e1c9403680691a6635bc6c48ead069d329e0368069194e30fc6438c2501d20664775872587621c92650c0c301661124036841f08421dc42e3475b8842171a13ac0c301661c14224840d030e0b6c13a816101aa00ec036806f0bd217ac2f8861b1d2a19441a78d2b0d9e34c41918ecf1a2109d606180b30e0a11240c382db02c2035401d8019083e106403785e90be2194413a80d5007601b4035805d0eb632846e48dcb050e3d02650c0d50166006414188059d7a0a723adc06d1baa021c036806b00d236e46b18dd31b6203a47be8fa28e0b061c16d816101aa00ec3828e8b0c5d1c16299818705b6058406a806d00d601a40ef81990e0a348c6bb8d090eb60c8c1948d311e2e34a23adc2db030e1c140cc8161020a01a40368d09184a019c6fd8d3702f60b9c64f4705832605840368067020a02fc059806900460064051841f08321d6c40281911e421c146438d6f1bf637940bd8c9f89061c02382c0b30032028c20f84f9020a01a4033817b08f61bf41d88704900b01b41f48d888eb702cc00c833d0141061e16d875b030d0d3e0cc80d1012d09362dd8306830f019c03680691976009c00c8159193e119c25984690972338c1e1818709f220320c3c06700da303c2e3806700da01a465d80e900d6334c40281370c26186474986671cc2061c66283230652338466a828d05ba0d3c0fe824d045e15e4675418780ce01b40348cbb004e00641e18187083e328264fc06700da01a465d8159020a1f7464f8ca1181e02cc00c80a3014210847b14c9f80ce01b40348cbb01d23ca466281af1dbe327a3eec06d00d23ddc3e384950a1e1f2e3e584bf0fb9327e020819702212026306861e900b019c0368069197606d40d78ce1064633123bdc04101a23baa3adc2db00ce01b40348cbb10121d6c6658155020a1d6c033806902f612b4384475b80ce01b40348cbb0a7a120c674463d84d202621bdc2d704590b7e16f8cdd07d2376a16fc3e707c6336a16dc2db06f613fc17382df09ee33443e384b90fd90b7e16d80c30166112427d837b09fe0b9c8048cd10f8d0b6e3bd83e706f6201466b84ff00da01ac16d8d4b18d2327a16dc37b100a335c27f806d00d20b6c61f8c9f1a790b6e1bd880519ae13fc03682db1a9e31cc64f42db8ef6057c141877b01ae0dec0db880509fe) (ReplayFast.packedGroup 6 0xc4425e888e99930d5c6ac85d709ba0eae2cb8cc8873b01741ce83ab1ac615b4745856d0ae62dbc64c8d3c9ac73ab45c98bed1d0e116c2db8d629d5b3ab475bc56f16913ab62b78b69094632645a84e9986ca16e42eb4d199c9211aa1d5cd1908b6093c02e839d092612547e185970b160eac7f484dd1ec5346602e8d191cce3a4e2b68e8b8ae62d2a733cb490ade2e4a68cc05d1a3215b469a8d3d894612e458e4d358ae62dba692c573122d34660478d3509e234f42a080e5086634646924d359cce34d2743cbed09462ed269ecd3d1d0d38b602e8e2d143729442b98a1a873b0e7421c84049d0f13a42ce8fe89a7b0cac69e4e67896a128c5d68e638ada2ea269acd3517b539462b6856f122938b62b7856d142d389e0c88efa997332e42eb4de7950a0d1c5c3492b894624aa6f2c2b506c60cba6f1c5a50b5a2fa26f0c4a916ed09ce19781c50321017602e82728fd702447a5469d813e09e2139c33d083209e20bcc69d1e89017602e81790866106420b833d04fa1fac139417980ba10cc20580310322106406381789bb713ec20a843308e6115c22a840a8bfb17f424a4dd58b6e167a6e9c1d903a622ca6e8c34104f9373e27d8dcd8b423d8a081c117020521d643a88fa9b97372459684c51165372625f84c31105371e21f840a9b73031c1b7483d83b220f26d9c08f08e60e5c01a80f308e936c625f84ad175936b604b87b48f0f025c3c34dab812e1eca6d3c105105536960c78253067a115427d8d25006a02741df8d4108f1368e063814a9b2f00c401081289b270d141714d918b0e135a6c6c45d006936262b68b948b9f16c41a385ce9b0f39443314c37986e1baa691c4b51a4535ee1538ec91c7535e62cc8593092535de0e18d7181f206426b7c6571c75358e25184931769357636985be9a9f07640d1472d896e1cb26a3c4a9097e2c2a68dc035057a308e22f859e970715e46f64a5d868a1b9251fc05b078d237e6ae8be28fd7102c013833d088a3f1452e427384e6110c205833d004e353c127808f088a032c20b8a3f17061fac2b68c2311be2e22611c56d081600c4010812b1846248c5c08b9703b2140c68d8d79032e351a3f5c6a118461faa5c1cb83171a2f8c691c4b916612e0e19e8a3f1a460d1460c8b9f173a2e0c6afc5030dc935762818bd29a470cf452ecfe90b22171a51fc3691ab128a61bc8ea90b7d05e60bc84430ada27e64fc8b89172a12fc58749f99a56237e5ed84b916591abe2b68ad48d4315b4577417982f20cf413e81850886083c1f586a1171a2e7425f8b108d43306449f8bc5021e3d141638e310d4105e6221840b065606146a7833d0d5e0cf413e8031032206ec0e180210256090c1208d230ada05e452284b710c51abe22183eb145228fc46f89f914923d1434f86af03b2105c6ac8e0314b91a7634e8f609ab3175c2c585c69aa715b45224d4f867a093c047843f0816009c0188d4f082e354a6aac33d04820e0a6a9ce1b0b22111477c8fe89a9f0cac0c881bb070d352e65081809a83015c13e405d80ba35022b0c5470af215826a2c4b51751350627a8d3d89d2163c7b14d379a6e2ddc5ca84a9171134de69b8ba909462f6a69bc4b51a6b127c5db405d8886017261bc6d50cc530c661b8c310b9630e2699c1bb0195200602d827c8e23083c163405d84a6063c19e805d08320fe404788010e2134c625984b5121934ae25984b51671308e25984b50ada2ce260cc4b3096a2cfa43ac1d510e9302e45d856d11791c6e04b871a980b025c3d0482b83b206723f5cad50fb315b456c47d38ada2c723b4c4b3096a127c58f472d8966127c43f47178ada3f52272c1bb03e5017620c84e509ea0fe40478261067a063c196832b04a6171c2c585d700ba1c4601a86c7844209f202ec58b081a0064034806b00da04ac183849d082a1da439687d300da01ac033805d0e2e1f64388810f012e1b1a3eccc37186230cc6168c3517f606e4022828d085a033c370471780d601a46118c171832307c08782dd0e2d1b1e035806900ce1b1c38b8c0b180a0b745fe472d8fb21cb441587eb021e141461b4d29971215b45c64d25849e06340654d23944e15b451447d38ada1f4a68cc0970f6615b43d549ed8b4a16ac4f64751812e1d423b7c4b3096a282a3b4c7690ada1dba348c42b0d2134260688ef099d7072c78f463381b218ca674c0811fb9339e06a8ed28bf70a042fd463d808618f20c5c1b30315338e2d08fca99c3010479946cf81b21b3a366c42b0d9914360dc850c8d93019436446c780721b1a3c6c1c70f1933760e3870285131fd4144434f80820d3a66dc1bd1fad335e2db8f5c8faf0cfc3eb4cd5868e3912669c0df014533460e08eb69997037477146bd819e1af2664c3391c4d1d0e2bb8742998b071c7924cbb8146015465d4cbf878a11ca65ec5550bb932ee01080511ed2102265cc597065d32ce15a82fe8bfb3f0c31d435b86b63f7a000c5fd0002003c7974cb18b3a0c0a655c2af06760cc2653c38f07a932860a78ef50305327e06f80a6853f098c14f45dd9e72177264cc5b708b614842494c978a4204b2647c057025530fe087885709722192406c837106a12e441f480589ee11d22d9c5b30b5216bc5fa47f19ffa32dc7fe815d198d1fb65038b0f021e242230bc61702711f9e06d8f2a8fc70134078816b0249)) (q (ReplayFast.packedGroup 6 0xebc50047498aea1d22828c5751389413e1b385d4a05f15cc4ce449da05e12724d4c5731351413628389b6873b141c1ce504b877a11e2269c44d073b1b4c368869f1bd60e742695049843a088c01a504786360e2a822c57115e9410e4ea857117d9410633a85f493bb15d42b689dca07f148c2e950178ada2f8a799c5751e6514a621b85289c870ad480b8cb28b0716bc22785070b0617425a7c507169d38f666a8e3d1df5228e281850511452f962818be49047390c41182c4a07b10ec29444658066119281dc65d05c940e678d83e0a06f125c24c843d0a5940a60288128a04f409c58584ab10f92c5e8148b17094a220281ac4c1162540ce0638448a06311746ea502f8876101a816c45d0b3d40ae0c28fa8a053128425d88a4a04f129c260889689b30cd426c8330a04b16b458d4fdd887610127e8c6d90d76155a2edc5db0cee0eda6d2c5b71b4909360a2824c9f5311347d44f2f9e5e351a7bec4b5097212f44404f2f896e12ec5994b91972212fc58a4f25954612cc53a4ed38c7637e255ccab915a528162d38a588edf1dbc5058a4b096628aa3b7ca050ede12fc5004a05940a12e45124ab9897e2ae2732ca87097229ba6a3c8b7110e12cc4504ab1812e1bea3b4ce650ed2351c5584e939b460cba732ced31d263992769cb75171e12b45864e93894612e458b4e65966612845d74ab196fa129c5894a398b4a16ac2d38ab0945f28bc5218501147128be2828503145d392e1988333011a368a724c08b011a0cca711c4c3095212fc43f4e0f9c1e12c42628b169c1f220425688a49b470aec15e8034893b388c2038da309390eae1d58da4870b0d5c1c24dc79b8e108a088c1111cca077a6d2c3570bad32ee72484d2963b112c2c38b1c97cb141456f4bdf854a0b0a58ece4b08f129461078e9a93bf0ad41b2833092bf19b41bc427b84d63bea02ec27b1e4a017413d8f7c80bb3b6402e89df14a215d46e7895e93bf3b6402e84fb0b42277c7b18eb517bd277e02e8dcf1db201744ef8f2f201613ec5f28ed30952130c25f8475110a242c58e810515823dc40ec8e9314e52f962298ed309522ed42ba89ba84f70174279827b08aa13a42218fdc934b07540ce427b80ba09ec4d2833d09e6115426e8f7708e601641cb84050172383c65d825304f1269676c89a504f70174279845509d23b642d0827b1fa23d8c2db8bdf9da64084797427b9db2017422a84f309d236ac1fa83f9011e09ec5ef841b17ca3692810c4a9097e2c726d2cf2f097e2cdc2ba899297cb0cf46d2827897bf3fec02e427b88aa13cc6d58be517c62f6423985a50b7e1b4c35a83f507f2023c1d4841b17be15142a98575041e09ec4e649818aea260213dc33d1b4a09ea80dc3471d413cae08481d31d253b667958ed91ac540662818cd49e5715b402e8dcf1db23caa80bc7cb065d3e3615a8f8d01e60cd280ac33506620a5412f500b8b4213ec7e65007856a338a76cc56d1db2401c7be4a2983b228a2803c05d0b4213ec7b19006a013166c19750079e4a15c44e484bf131d40162568ba8a00713cc22a84731eee3ffe1cb8ffd80b20f127fdc45509e611ca7e8cf5f0bad3b662b68fd11e563f4476c856d0ae2263c25f844313913fb625689b89db33f4476c4fdd886610140198027004236ca7ecc2b506c20cba7ebc1051eed3f4e2b78a7c9fa301742798dcc9f9712a45a84fa583b23ef27d1c4f308aa3dd602d8ec980ae11e21cece55030a3dd202ecec900ba2e4c1ce8575136117962f285be80bb15b402e4f9b856a0cda02ecec91d5a15c402e89ae92df08544b74f2588663c922e6c5790b5a1732792c443080d3b26792839d1d913e0e0ec8e929d933cbc76489a49e5b12d44e649df97de15d44ef439d873a01747be4f259e4a3e0c02e8f2c9e4b3e0c02e8f249f1b0ad419a8de503213e2625a89c89f07358c2b7856d09722c0a7bec433080d389e0c88e2706651aae35586d09ebb16d46bd4f4b854e16d42c44eeb95aa15d44bc439d873a3bac79ccf391e9615d45c94f4b8ae23ce64d78f338ada26c241ac10d10693ca62b6857111993bae775839d1e523b24797cbed0aea2772764cf2f088612d47644f2f89722cda794c39d1e523cb62b68f2b8ae22752794c39d1dd63c962b68443096a15c44e44f239e3e257c2ba8a509e3f15b42b8895c9e273c4c4d94f178b4e16fa054c05301513c4e10a8efb854e0b0a775c39d1dd6269277ac3a31fb13bc625a89d09dd70e7476c4d4589463512771c56d12453b7e76c89a496cf0ce415a8351066126965b385750ae626925b3c9d30aee2d9a76cc56f0ada15c44d04ed397b23b262ba89cc9d7b014c0514cc9854e332275bcb4b0ae62e4a756c56f0ada2d221cec33d00ba0e7413b82791d47014c6694e93868e35ba745c629067a38740c28f4b012209e2743c56f0ada2d7a716cd3517d9349669289429ac715bc2b68b68874b0e942a64cc9841e0b0a26ec463031e13a21cec05d073a3a4c26e439d89ba0cf402e839d199238b42b6857316e2245c5b7810f0b4a35646578a809ab30d4475144dd867a0e746648e2d1ab22e4c5f7894309ba2a9c2d88bed021e32ba6acc05d1d6e0cf41ce8cc91c5a01742b78d5889bb094c127833d06a23fb41c184dd06223d8c0938fd5186135665b4891516d616940878d59195e29f26acc3510706) (ReplayFast.packedGroup 6 0x440e2c885c3210144062c5858f00d201b424c4b7996fa043c4994a35897a229a497c5a10b4624bc51a810f16f142b602490ac875707040dd83aaa1ff03cc66e43a38746137c20550fd86ae0e0a87dc2531c393b8600f8ee0a1f3035c7584c23984600d287bc5b70a4a175a83fc1c720fd43d622d8e64a1e70aa4162410388aa0ad40c78102a10f114c843509b8b42426a088c0e9035204427f0c39107e23f841db509588a63dc26bac7f509ee32f602c847281ff095c199832f0b3603fc66e856a880f32f46ba84069c3f09a40698e1e9e1f0c2c7874cbd8332101a620c42f1979198624290948bcf10d41ef45b589f611ea1e6c65f0cde179c37786610d7616d42a283470b9e33541bb83750af215ec2be81ad01b20a743258c411d060f34031855898831d2c16d8828983b3fdc7de4c1b81ca150255dcabb1882066460d4abb832e064c60e44079a2e064c68744058396101c202850f006205420fec3e3071e07f42178aba9aeb065c6ba4219808609a410c863c8c9f18c4327500182ce40021e6c065079a1a2a878c02d078943be01c809481db03b409b50eda026048a875c4f70a8143a62668190a1cf121426350e5807201c2871c7f509ee060c2a0817b08ea0c440e590e181fa054286ec01d21b9437e0e5814e9a1b02140418d0ca1bb00c41e24dd99b7e0b746ec4905921e241c2818904a0ef03e483b50db9e860f4c007c00f0dbf005436f45818862160286cc34104ed435e373824688a318542ef845120bd43561a090d386360e0a868c3fd1e79433e278851109d1325e2798c969cd3035c7348072a19b016c11250cb9e5e00d408a82cea1930cec16950c78876100a862c59d0b2e125a861c4330ac942fe2e28474a17b0cfc85e48db927623e44a085a50aea232c1a090c311b642fc10782411d360e0c153835111d542fe2ba88cb05b642fa861c315043e3842860c45f093142fe2b6893e86130c2472650bd86123c3a85dc341070d29be53588a515721dbc2d88a6e9c6b16c471a8e449c5b358c2b28e2ca17310d42494eb980be3ae2844c03b01d6064c06a8189211201c285bc42d1fcd42d60468293019542ce213839307a142c607581a703113c261f4840f1e11339e29a81ad19cd42be07c8cdc8c1700ec305437d86fa171a856c38f07c611a41da50ab81be10cc20c80a30042100a3f0c4f30fc142a62d08fcca14f0fac2b250a5821e38ea851d0a3012e1e8a851c7a7095236b2850c4fb08e5427e03580690b36164c181509d820a394a3d3c0970f4d426e27985c69ea70cf47a950999eaa095c8044633808218ca84ac1552129416619f905885b70cf416d463d81a618f2670c0d119c104b6278812ca0eb0cec83a4cdb81e2336a66bc4f719ad397e0ac8e5e9ceb018473a4f3183563cc261fc10b187d2aee2aa8abb04cd42560d4905e9f3f020c7cf495f84da082c4af4fab8dce1fc254ac21f04f91fa61a187e892df2acc539896f095a12e454a8a8b09ee3eaa556c3430b8d0f0e02c83c293d3054415982ce92df25bc29e85d292df2acc2db909512de27a42ca8ab30b6e2a54402811f096221b24b7cab30a7e16542c58aad1ec63c5c369865512de0414402496f92de2a9a7b3cf670b7d425e120827c86bf0d7c1ae80ca870b0ce41c250959516128c54a5093828a05fa848cd23162212fc5c6508f8a063912846c089011e108a845c147093241bc24b4c238572308a844c61d0bd516ce2d285b288d7113423550878b76051424c4be788661122535ca6b17cd030e05980c30891421615a8e56a05b16ec8165083980a025c25a87a6825b143c09650818116023419a5071811e41c283fc1cd066141f621b852ea0f713fc09646918726157c2aa86909f93116c7e450799d8e13aa819c0b5206541de0e1814ca0eb0abc1675073838603e40a55071872e00d282fc0e9026d40ee4528a390cc629ac36882a7207539961d1840294d7399425f8a6a8caf195c16145b38b66417a837c43d1c2d41962d88820a0c712543b45035855a3f22573ca630a062992537cefb15ce2082535ca6b14de12d453a502781d206a43004e23872a3cba707ce231c1d308e2dd8c229f87263425a89869e5f0ac4159803485730adc15c4e8580aa3a12792c995139e12cc4d949c783960602063c0c71c2d26fe4e889c70a0226fa15cc2b90069351e21b84489103220443e84c31619220625e84b5110132b60318cac97233cbc6a39035171d22b62dd845f0572167a452c8ad114a2e4272bc5bb1cad0bfe7e185bb0b3a0bfa5f3cf2515192ae655c8ac315b612cc5794ab9957212e425a8abc915b2d0c5d084b317cd229625c84b51669228e45188ad0a0e2292396c72d204d000603280008dd7197c375501381ea03dc2cf4a058b7e198c5024c37986e404a77cc3531df1129683290630976129458f506d90b613145004845a0da12e425e8844a0db261c2628848913f227c25c84bd1109227e58884c5113d225e25c84c5112d41ae8358989098a212a835c4ad09622112834d069094612f44255069935612c44244d3d9a7a2c442568b7aa0cf0b04235506596fa22842578b12a0c7221c25088aaa0c31264782849292df0b1416382a712dd417e2d68bbaa0bb02dc05a836ea0b708c41814f958882111c7ca5059862a0e2a166d0490599415e1a38374a0ab0d5c7855053941e)))) (q (q (ReplayFast.packedGroup 6 0x10bc683512799f60bc467a4f8187323e027f2c1cb02991a1e88085550d0e39847f2512585e233ea891d0391a010e8e21d83a2a2430bb467d4813810a204a88fccf7065633ba88ec555085e3a3431c83d3002a099a11fc23f19f53afe6768ea51d7d446e67a823b847633ea6f9c1c92232052c00e83e71be6325288cccfb221f05cc884c3e7192909261318248a20b091467d510382e633ea880c555071e10bc1eb50b9819610dc2e94f7d8b720d942ea4b91972222064408f7d098a12fc44d5093a126213c2bb888e935315d44d450938aea15cc4234d3f9a7e41b2355c4bd09862e222accf170d56156269fc5751fa9101e2038d3e9ab7331c0af8d5a8ab315142ac4d3982be05940b38d389f5b0cf47d649a78ae6269a83cc14302fd41b68369079118e043445f50798212042c4aa506d909220c40878840829305247e3505388621a2a81dc0510255409600983d09f5b38740e2832e83cb07942a04f6d81be10846a34f57841e0b6a78cc52d017a032a76cc0e31e313b0e23483e310f93b062d790249d5715d42b989849c6b0dfc6234c1d983a335205ec0bd0176023c04590789c5b0ad48404d89811a022c698c2b51c39326e046808b06ca3e6a643c08f011a15aa63fc19503bd31261a08382988f0234045833906651b26046808b06763db20c5c6c91d82062a61fc45b09dd0aae2908eb4820f0aac08382c4970716846388e8118e51af675586bc96f31ad464d85850aa52bf62d58e7d1df5240e33f869891173b0c85948338ae6224a406c57315f907f60fe85a11116240c419810f101920ce48185a3187e20ca481c5a3097a043408588e0911707f42d085a32212240c445906c920744242d08837098a240a445c1fd221216842d18fd50212168443e84bf11361684221857311152aee373827c925f15cc50a434f9d2a0d3a46dc09d04f9208676180748e3f107c79d42e5836a417a0fec5c303fa0b94348c1eb208d102e28c8540880b110c76f435d80ba139a172c35d03fa17042c885c306620b940f281c70a810b960fe85910b861014197908105ca110c22080cb04b6093c76f435d86ba10140fe840b0b22170c1b08f9486bb07f4205840506b9102e2e081e5039a1502202c09722021e8a1aec1fd020a10141ae853d02f50d76202835d068a07f4172858d0b1616842d1858f092e11047c585671a7a179c4978ed917061a42202c35d03fa17042c585910b8610142a0840b0ba63de426c4405868a07f417284ff0dca10147768690880b163421d8f8b0ace110c202469183fa054c2d088210cde1a442348c89190e31ec85982450d12303463885f30e3d20862d08443078119be3378c8718f60f9c1228c0c8d232c2c7058b148cdf0f8c1f48c7d048a303a32fc5a10b46414c513435d83fa0b9408285c10b1a36b41ae8541039a11042218f8b02f6159c2028e2c86bb168c0f2840b06ba28da205c58d0b1616442e185a30b1e382c26c832b0ace14f424b805d1e4235da1aec5a116f107f617281050b1616842c787692202440c0fe8497093210f40bd910b06ba032a1d3c5ab1ecd0d762e18f570b421da488581f282f705ec122817c83fb16843b4858b0b1e07f421b90b883fb07f477685a10ed20514535812f0b461dbc2c585d3114a16c41ae8ab9068e208481d865f0cde31241bb435d8b8207f436b85a10ed2162c77685d3114a16342b2858f09ce051409785a30ede170c1b8831b07060d1463f83a720760d7446f43a78b4616843b7810f1a62236a1aec5a11b1107f617285a10ed2440c0a19101028a04bc2c585c30b1e124c27f8e35081611240fe8f8b0baa434c2d08abb14d507f6019858f0b421da42c5849309fe440c0a1910101960514535812f0b1a170c0fe83a706ba0a5c11d85d507062aea1aec40d04fe170c2d18691083e05c40b78279219a091a0fec0cb0b160e5c1fc852d0baa0a5c1ae8cd1189a31446238c4503fa312a205c5a10ed2050c88080cb0b86102c55c8f5786360d4c1c1440b8b1e16843b4858b092613fc0a19101019609fc0a28a6b025e0dc455d85210baa112414a8297081a3d5c205869102e205bc63e8c0918de320463180d7189f0f9c6204691989a31446238c450d22313a71ac4ff0b4616843b78769028a29ac153812f0b16170c0e7904715722aec2ea8345189216ac7d64c498b4616843b78d710b42076469889269577168455c85a30ede0a9c88288a485cb111c07282e494df168c2d0876f1e4a08541e6cb951a562f6a172c5a30b421dbc082807b0ed2424c53582a70b86445c55c817b025e443c17288a520ba29bc2d88347041e20846248e350a6a40ec5f08bdb0aea0f32172c5a1020a01ec3b4909314d60b942d185a10ede2aec6b8cb8f021e250255dd10f00f604140bd85a10ed212cc05a858b0b42174c06f85211ae22aec49351158ada2e72887c07b020a05ec09785a10ed2424c53585c3222e446488a910ea233168c2d0876f14d60a9c55c88a520ba0d1c6248e350a6a40ec599511783d2411a849c3132125445603d810501ca0b962d585a30b421dbc153858b02f604bc2df86d10cba0b941a285d4940321f450081091205444e0278e80a2231684740510f8b42168c5898a0b021e2432886c573160d442e2c5858f038206f424b51098b42168c51588a10212249a883c927021a2382882c3471c69) (q (ReplayFast.packedGroup 6 0x6946808001015e05440a691030262033488c85dc834b00040578151029a04c405c9105182e03940c182f505d640e2098c2491a0210d40369105192a33e411d8cf5226a02bc0d282a11f1633dc6fb8cff007e0a5c34785ed0c7201bc0988e5c852f092468084351c2e0e342f382971a06341c057806d034a0a847c58cf70abe0a4c00086cd07e213342068ee505d234140d9819119dd0ba6247853d2039069667c823b19ea0a0c89a82971a06021c8828c95052609246808435001e0692150ccfd036a06e46768eed1a090a7e00080af02a6052c1758cfa852f092436b8d00852709246808d07085605ca098c2d7000202bc0a98131225d09268828c9507ce33e411d8cf50506441464a91351882341a116c4db032107de1438e8e827308dc67985f10ca217a432081f719fa04e467682f1045904e62f4864103ee33f411b8cf30be2194430880b9182e06d411682d705e60ba409c847d090a448a116cae119ee039414f8cf083ef02dc11b8cf305da08d457081f7049233da0c5c03d019a01ca0b9c6d71a0503f667681b51d7d003e1f383e91a0237dc67f400d835a3e72000c1731a0244a468381731a02000467a85550542341400683d707b603f467686c3004600a400781a91e6a33c2006c3db000233d40b98d0101fa33b4361818b045a341c2aa800d19fa0a5467b87610c7e1a247d091011a0637c467f418b9a0e08b40c58cef054234142718d03099a0f6c0008cf502e6340407e8ced0d86155400683f319fa157c14a8cf6845b44d467c400181fa33b40b98d01090a441464a800119f244d407e8ced052e33f40da829319ee0214361822c87b705cc68080fd090a33b2000c2a11a0a0f5c0b98d0101fa33b40118029015e3cd421b8cf1019606a40718c9502b612141508d05031633bc0b98d0101fa33b436180e70c02000404383e51a0633fc2718df087af008c01480af019a3b121bdc29704690a8688d8cf9226a03f467681b702e6340424386c3047f003c117c5551a0d08b60738ea50c01003e7a1800f07ad062e683823b19ea03f467681af02e634043618555085e062c67c9135045a0b741178cfc831705cc680823b19ea155407e8ced01ce008c01480af047e03340658437086634140c58d02847f05cc680842f047633d42aa80fd19da06bc04180610d8618143038e610d1208b467c823f04ce325400a800507ae04cc737422d82e6340421780fd19da06bc3618083047633d42aa822c845f0a5467c8cf7226a204a114d105226d04ee16e822881fb341c67c80fd06f6340207ec22f19ea441464a805f01f233bc07e829719fa44d409d80b701061b0c057842f0c0a1944150837106e633c473c8cfa854344d4150422fa26a04ec07e80c901f233bc0418031045e341421883db192a08fc70b8d00847f44d42aa8fef047d0f6e09d806301f233bc04186c31d1e3a343028e61015e0dec680855504ce08b400a800505ae0f5c737847d02a6053a1bdc0fd01920f6a0d2ceb9007e0692117ce25226a1a6c09d806301f233bc04186c31d1e03f406480311dae34041f3911c827703f406480f919de1b0c01880ab036606c46828cfd220a0a5c6838c9519ea3b5c6278d0081fb03f409d83db1a0104ee6838029004602bc07e80cb019a04ec67e8e9d19ea03e467786c30aaa10bc0728cf1034e020c11690db05ae37ca07ece9d19ea03e467780fd1a0e10d421b84331a0234142778d030aaa133c8828c9507ce2c9a09dc0f919de3a7467a8023005202bc683813b019a032c21a8437086634046828d03099e12047d0822f0a1904ee68380f919de06c474e8cf500c6020c3618e251d1e3a3409d847d02e634042aa86df07ad05ce0188f14827703e467780830d8606c474e8cf500c6389430286a9006204ec68281730aaa0f7468041738b961b0c2c0855b20a504ee71280311dd2340467d8e9d19ea155403180f919de020c36181b11d1e17b4746837b21be054c0b9910f027632521bdce9d19ea155407c8cef01061b0c0d8837aa0a703e467781b1068a3a7467a80fb0d8600bc7c28cf71026389607d80f9006210c42178d051a0238941ee4f859fd2097a74ed125005e08d2361c27f005e414c11a905319f20a1474e41c381aa059c03840078c7e39b434485e907a6001c03a41a58a5633fa09dc071000e0f4a057c69b047633d403181a5027633f40df81c9038a073489c8cf119da33bc7c28d0501aa020c0e18d01227a02bc70986c308fa1f7467c8cff050600fc73740af827633f40e68d05038a06fc67880d5227a33bc041823b19ea018c0d2913b015d44f62188d06a27708ec829ccf50f030a0c67c41c3827633f40e28cef0106073468281c919da44e411d8cf5034a10b42438cad19f104ee67c813b19da06f467880d5038633bc04181cb1a0a08ec67a828d00c606943678d0720a6192a09dc13b047633d40d2878101ae33e289cc1bf039233c40ad8ceca26f3a9464a513581ae1a6a890cae119ed0a8614382a09d3b448467e469ba20a3252117c69b0d0904ee7528167037a33c2008c1c902a100360da806105ba00347478e9d0c720044117400d8016003409d5133967e2f8c2598b9ca263054c0ad912f829633b2124c281049108fe11f8cf2a25b06ac142868aa207440c0b88cfaa2573c6c1ee5103828a109460b910303060bd417591232253) (ReplayFast.packedGroup 6 0xe2a712c37b1e49388e5e5850317b5344e04080871a25137e26f843b1cc9385619e832e9c1313dc23d44799bd211e2611d02d18450c3608e847686030ab41868300877311a402483b888c7118c23080348c2f02740da42558a9609542b341b5867a095c13c413b836a0b7430b813a946329342838a309c0f15242a5811c9be7168477e4d8d86720cba6c0c05d0f2920b64168e0686f712e425a898c85f30be41bd4d7d9b4613626bace1501d912ae23e8e0f166612ac443468d982e1a348594d739c1e22ac58f84c1175d269e4d38b691ab715dc4ea49a78aea269a4eec9dd2085355e2d685030ba134ee2b98b5c84df421c13790949a1b05141898f4c9a0f068c1428d058c7a39fc31a4d0388a61db4843811d072a11ca680c2b9006a152c6714cff803643c267ec4ff0dc933ee04b8777183a1eda0a4c5190291328e0ae8ca299f30ddc67bcea90cc533d6014812299e7049c556812299e3074c69c8ca499df00c4010812a996f00640118067196d33b61158e52905b41bc41645158a2a14aa666c56d1025226644c862e9987126c73284989977016c7404cb7825605fa327c21b044200d20f0c0d90536193c0f048998c2a03b2086c10d1132043c42f4cb188a61ec20cec19d0c4a18847188e37197532a66549107021604245154ca9914220fc08788648ab3169c2ac46c19b0235cc6be8d570d82330a1e6c3cd0ada44ca64ac8b30ada22d263fc56d16e12bc652288dd03b227da350c6a115e120f641e8af1127e074c45a4c4f8826068a5e2c0fb0021047608b811d006918165e0856d178906be0d381ae8a8f16b42a3428d834e181209dc28d027503fe19e80fe988307ac8714c17884e403229cc5391ed92fbe27d904a97a308148664ba3819e43925bac481216d2c9e0c990b0962f01ac85a45b38b9216ca3cac4f30f292c362db903e961702046864aad88a635d254dc0df0e3d296e0748e5e84eb169c13a47818b4640d2252c7810949292606e8f3a83ef138c0fb4a2380ae391a0d7c0d118fd03b60d780ec943709948774a0980aa0e5c20d83c493a3034c666422d838e03cc11649c389c6382243bc595196120f641e81d503b623f241ec83d10ed260608f876c8d3b1414481438586360e12196c32d0d3a368a481c1d91839204e52d8a09102612fc524489b854a1b2a44bc4f91ec51d863b087b090ff16843e048138886286a2abc56d1301151e2a385790aad1e063c084ad112d1e063c084b1097a2c2a3c0c87d094621fa396c72d162e2c3444d84af16e91d8676985408dbf0dec12346cd838a0dba361c56d13251a6e19c90fc88b7116c7b946678d2a419c36546418a86159a31fc6ef0ba118e6766856a8c3306a40ef460b82c63b72302c16121111776114854d1c5e007c09145818b4e3a6a286c06d1c45002e215800a8a17007c017812489b7037405343f3885a14d424083d11206131a056c6810bd60f44056807087bf10a429a850a87b703ac30543d587ca0f521ebc4291f250f5679b90b2879f017c1418e6e873b02c405d81f2869708c472b430981ee363217ac5730ade2fba178c34121350bae0288cd285d303cc168c1bb03210a8606e829f80a2028a14bc5b70ba90a4e2bb8573138509261fe8568847f0efc3bc423b867e3d9211bc2ad061a046c1684235855a0c3472b422b8b4e16941158bd0845f0d0c10f8f0e8457169c5e185a70b562a6c2d48ba30a2e3a62114c0310042048a086c10d123e0424511410d8216043446c41ff811e10ec7cb41f7838e40f20d2c1a51a76059465b41a582be0564654418b8a363d1a0b9d0011ab5056e2d18aac8273113c1ce413588021592098c57513a103f612b856a815f0ff42b54077837641d4039c0f30321003e06c81f6801b0cfc184400b87223e3a000d11b0f020a4c0004003855e4322000c00f01fa00040398cf5001600346768131019a441464a805f1cde000c01e8e7519e60b5c0574073801a441464a8ea5000200346768131001601dc03940fd826200346768077835208ea039ccf9001a33b409880cd0172441464a805f0d163a3c7378cad0bd218e4002847d00ee08ac1e783df1a01002e0428083223d00060068ced19fa03f40008cf505ba01ca000c00b220a3254000803d19e602be0ff8131016e08d2000c00b001a33b467e81b5220a325402f8131019a03f400080af1cde44c409a8cf081fb003467e8131019a441464a813901fa33d209cc00b010a4482005c00b19f904d60728130801733e409c800b05ae003467681b50262441464a80e519e2056c09a86190cce0d2a09cc2d700e704c40669105192a017c0728cf11e6233e2007c229001b00342f48131019a441464a80e519e2059c0078076801b06940398d01091e341467c813919ea0a0c8828c950262033402f80e519e200340b9407399f204e467a8283034a11f403985e90cfe39b40c5822f045600541ea418ba20a4422039d105192a04c40668001015e01cc0a58153223201da039d105192a33e409c8cf5034a11f409880cd016602c40008c170b7608dc682848b07ce062c039807719e600fc14f8e0d1f0233fa11bc283026210b411b81ad0477039467842378262033411f4139800202bc09c9125029504e60a98cf9026203348828c9519f608dc67981391d61069600080af02a2449c0d28d01045e33e41419105192a))) (q (q (ReplayFast.packedGroup 6 0x2cdc6b3c7870eb716dc3ad4b1ba09e062a0f2c51d03c9203616e8b1b101a2ce46b385b708fe0cf46b64ab7957e15d455b833d12e9203658d82dd0b4235bc2db880d1ad23d8c2b6857309e613ec6b54d6f82a62c6c0344ab78ae637cc55b4d6d8ada15cc84d8df31ad71d6c582480d82a620326b4c575098626326b3c15300d12c6e16e8cd709ee168458d8f6308fe15d425889889a670cec43f4b2f9f9e135a58dc2dd19ae054c3d1498784ae3a2a41ac7ab08e9203659c8dc916591e9e29180ca8f472ce444184b116311e862588afe8f2b400c3ca4781965e12a458d475596722afc1d38a708e0f042c41a47018a160b4a29dc5d50bb2162c29d42dd85ba2c3c3aa8769101a15d42b689870f422c4216ec2dd0f021c1c3d187a70aea389419e87010799006600c8d3288f3006423c4a31803228c2231c01908c5308e00c8c22861b00641864d658032381a681c0191a05340600c8d0094470064511464f8032193a08ec0190239354600c8d7c865b00641964639803218e20ffc01903fd0c2600c8308831700640c54d2b803239ea691c0191f01346e00c90b899fb006478c4cfb8032346a678c0191d25330600c90ca996f00648384c4180323be2602c0191e5d2ac600c8f948573006415c4a958032412243bc0191b451f1e00c8e4a8f6f00646d947b580323f123d9c0191f151ebe00c8f3e819700640654035803200d23d5c0191bd11e9e3d1910d0e0d1e8e38387a30aea0dec19e856d0e02348a3d1c4b50ae62c023d0c33d0e011e7e8868b388eb7095c3ad47879eaa095c2cd85930ad238740fb85d28f030b743b447778b4639723aac4430ea91d6e03585d28eab137c755875185121c3612b8f5500d6164c2e942dd88861c342b98b0709460b72386ce0b0e19042e087810b10ad1d262a490308e6f0abc18c87e88e3707d47aa446589be119238ac577131d137e2b984de8e1b2ce42518b1888cb119458142898a2204a414485d90b2a159c19590ce8dfb2ce423fc57513290d7e00c8fb30dfa386c222843f082e0d7c23f85648e0f34ac59647018dfa171c00c8b0d0b6e0a5c2e981cd088a105c7c585688dfb00647d7858b0b1a17542e985672186073414a8eba8df70d0c2d186f78eb62a52361ce5f0a2f15d4361450d80323d22035c56900d6159a26fc56d160912ae2b68b3e88ff164c2ea44658ade2cda1c4c02f08c90b9e2ca84df0ba50b767058afe85b343441fe832b0ad10b3612b900901f90a262c9812883eb006476641a5822a030a094c5110ba5030e00c82cc81833ee42ec406d83ee1592035c549218d01a62558d7280cf0c6c1c44027823e3dda012c3bd2141008e1c783b4803336b40948023003201a4012812305120b9c851402580d204a4013806b00ce0064012806d05ba091c0fa82250682030a036c749004d01a609482d90032008c095806900ce32dc0d287550dee1bf403680c0825304a4013833f062a0c5e1c585a31bf904a6013833f0252030e6f980c28253009c18a812921061432173c7f500ce009c62082e7098a12b438042e78df612c43d142dd804e008c00c871485b3009c602831b097a2ac2164c1091ca504a60358067025107d6013806900ce07ac0c040c181821c0425186fc830f13c42e3413389e63da205fc3451aad02ce15784d8812f13340c44027804e025c3d740279b5a009c04b87aa804f061c05981f5017e025c01385730f3d02fe25e8c0481671e1c09980bf016601a4033802300321d440f6871b024604246784027804e168c2da84fb0592171a0fac5451e2e1b4c35a83a90aa615d42b6820f012e1cdc16d87b2830f2ac4099c0270626025c3da80270266025c3bb80970f5615d439b81730ada36aa0b9cf5715f904ce18c8750815702ac0384129843e091a036c2e709fe01a415f8467096a1e9c28b8cb700da01ac011801902521c346a887071a91030625e84b10f8d009e0b980bf016607b4060802705b1030601381cf1b5a1e1c09981f4804f025c013877701820c5a013c027075201ac03488770f6207d2013c7871b5a025c036806b00d2009c17e834502e6061c16e90870f4616a40e78f6685bb061c01382d980d20b646d64187830e05ca16ccc0505b232da0b9c06900ce05ca16cd09f00d201ac43b80970f02128c3d14027812e009c3d54173830205cc55841338f420b9c27f851719f503060828dad0b56047c6578750804f025c0138c0501821e8c3bb878700d2019c16c834505ba04cc5588e3902fe06043a88105039e35ba16ecdad00da01a40338d69096212a42408ab10f4e35ac29e818085b3025c3d18dad00da01ac03482dd0f6e35a46b082d908fe09d43d747b780da01ac2428dd885bb01a46b684851ac9030604b87771b5a1e1c66087b7068e33f417340279b5a025c3bb80c1017e01ac03480270032119c1e38dbd1ace0b746eb836f210639943d0c7a1097212b43e347a18f46128c3d04d6d80da01ac0348dd91ad939b62a28fd09ccb145c1734e61a02216647b94e5d867637ba40cc25d06691f5e22a81008e930c6c18b450d8e922062159c6c905650c5e033806902fd0ace08f823b0fae167423b805b0a1a11d427d8317056620142cb833f1c9a397272fcb370ae2263a72ed047070607a4121817f0022351c2494d338b42404c2378a229463022c6994a2f945e28c451d4e478b86) (ReplayFast.packedGroup 6 0x12fc58c40ef895a2cb480d8b3a801f03bc007486d8b5616fc36986550ada27dc47d90a515a9216e2b6885795c612b455f46ab8b5616fc36986550d551e8e175827c8c9f0aec12983351f5a01ca164c0330c9e0cf46d940b3859202cc74f886c81670b2444f88570b560b243d185bf0da6195442d87f5020a38ec059881290b722d425f888490af0b243d188a911091e8e16484bd09861e8c42b8ad9124a2e340e983a7068a0d1c7858b9e90af1e8c26184c5059216ac42b85bf0dba19cc5988cd7121633045a0485785922b023d1c4c3097a12c416485ab175a2dec27b85a10b7e1b4c32a89310e421cac40942c98592374c26282c90e0d1c5e2b68fd28d5f15b454f42c985921abc2b8856d109d1abe26282c90d851aae082856d1c7627da164c2c90d5e1aac22188d685930b24357856d1b923252357c6af0b5616fc36e86730f461c5c25e8ee303a60e9c7de83450ada28d47858b968d5f1e8c25e86ae8f471c5c164c87505911c5e26184c50e2e16ac2df86dd0ce6241c06081d31f7a2cd238bc4c3098a2af2164c2c910ae1e8c38b8d6f10b51c5e2d585bf0da6195438b8e3a8f473b142d585bf0da60a9c72981050fea15b43d1487b911a12b443d47a38caa3ac425687a290af0b24440885709f6235e2b68e24859328946a988f5096212f416485ab0b7e1b74339891d11ae074c7058fbd1459247625884bd059216ac2df86d10cba1b4c32a82a71ca61c840ac90651c1624a2164c5ab14420b2448e48f5897a16ac4f882c911e9354e51284c5096216ac2df86d30caa354c3fa81050ada38ec5034d538b5616fc36986550ada3ac2512c4c3097a16ac6a98921059228926a9c4c31aa613ec74342c9854e0b22355c56d0d5508363d5859d041a094c1138d931c29215e7318861097e215a762c56d10c5398e2d585bf0da6195471d81050eda383a6a9c4c30b5616fc36986551cc61db40828e3b1aa5398e26184b11cc532660ea897c8167335c3fa8ec517de01cc19d80b291a7326436b8e788f4f14943d347078ada29c2085c10b0e0e234a58ac0c116293ac6519892d0e42229a106c7ab04a6083270fc44b08e92b8613b827d15c2435a6e9c56d10d521d61a1887e907720ec6e9887515dd344e0678f08834b0abc0d24a1b819e286a5f7c1491d610b3619e82cc9677030459d4bc58106344a228c2f717890cb622b8bee81df03bc22842838506387a193c32706590f3e06b83ce9e1301147844a5b8076296a1eac03f07a90f7e0d683de87b705941ed483d81b244b21bdc37b1e491a8641e856d1076374c43a86a0907723ec41d81db12753c9e2d08f1989ee3d8a1bdcfc306f612fc4d6492b925612d4254891c9df3027c36348a9898a12b44544dc78042027c02c8dc69983074c7de49d181022742061c319180a330401780c28477047c3fa401183023be400841a586320cec0d290748237088c08d823a9e1b0d043484ef9830603c40c04e69850639a2774ce8717b113be0c684ee9daf063476984eb0b3a41fa769c18d09d9050e0a1907f0929375e70e81909a8b35146eb4e1d86d243da355c6ab1c393b36018845d20c12a3e55284b5151d1c060e681c909291b36157833b1c221c043668e288e030abc19d8e111ea20cba158c2b10e01055619c81549d8b143c3b04ebf81ba09e23cac4ff0f293aee3fa8eb98452359a758c5190ec13aa622984fb004a04743b64ea59b4e2722715c6530cba38aa72fce5f04ed2dde25684b916ed3a763bb8ede9d3306b474b4e93898a12e444e4e7f81e23f9273dd0130249117e22f8e6486d70dac7ef4e798a423c9a73ac7ab023a20120a4c453029139be22384411e1905060a0836305f9255e1618a110aee255a495c92b124139962dd908a9c9f40cc7274e5f9d7a09e22ebc445087e032a1b6c5b906da14742eb47158e2a2c0a6b5c9d70aee2daa51acd6b146a2dda466c9150aee233272ec9af0aee2d22725c577160538962b7888e915b38bc4564e218aee25fa6d3c57716bd32ae6559075030a369a70ec8b3096a2272277c46309dd2d4e2b98b529c0f095c1a28e149ab30ce46ac4de9a0422cc26f0c0b5017214b26ecc2f516d5375e6f08b889b67094c13b4dad80a209f26d5c36106c6032a3dbccbd0f6d046609081189b4713ec6d1847508e60ef408e4da389f6115c3d5811d077e11ea6bec10903a6350a6b9cb1909462c3a65eccbd08e935be25e84b910ad359e55683c51961155e2ab8d669ad311546b44d6d839a032a08cc119006935ae25884a3113935a62d08fa31da9359e822897e846f088c11b4cf1867a426258dc1d912112ade15783391c420c541118e2920ea29460798124932b100407e4991854e29420aacc4119e104460aa81108ec3114c27b87610fe920362ba899680cf07ac033475589ee386a26fc10f1ca50c1e6bb830680db0a5c2ea85d90b2e164c036833085bb37cc88640c181820ce426f40c181822ce426f8575067a26520f2c4f7100a16540f2423384660a62060c2dd01822ada0f2c1e51635030626f833d0eaa15d475588c3088626344c881d91e2e1b6c36e86b10ce639041a280c08eab137c19e85c51212263c2bb8b0308862cb40ec8755165a12a458c4755901a220c16e829719b20d143aa44df85ba21fc6f9909b1ad23aac6b384de9ad30b7484d8df310fe2c0c2bb856f131e)) (q (ReplayFast.packedGroup 6 0x15d41fd905712cd0fee2b9857512ed072608d8011063209040e48a20845b405412f80728393000c19d82af0392168c1fd85c710fe08b435587c09263125425243fb87f601a2439c335038a01ca1fdc00306760abc36489311f8204842ab81f504ba159408c83fb080221ca47fc87913d223fa498c1c90d5620b42b286d7092a41fc3c684d884bf031412f81c492532cfc58383ed16512256129821f1d951cde27f8e608e2b15cc44a4701843e0b6a0e4d07309b20724198422da0fe08b426c436f865e0dbc0e2c32f038a0cd2366cde715a114be1a1827c8a3f24a441f44ef8aea0dea008c33b002112364e38d4a8613331c49f8d9a819303246dc40c38ada2fca03dc56d17a5004638a8777055e168c3648701034a004478d839f01861c54018873702361c9436680c512620c2427a848d09cd004600887770e29004606187150d921c040d280331c221cdc1578a49023601ec184907f09de090c008430980620abc49884f508c2139c29780c90e4a1b320a1c5450aa501ee3648701149241d40d28031055e1c5471c811b1332164c184807b02d6050c24a84d9126208b428f8cfd14e62a9e05983cc94e7096c47e430982361c0452486c9034a1c544cc907500660c240618031055e050c49884f509ce1244668818081871c543648701034a00c439b82af1492046c06183f90d9a031449849998d9241d40198309055e168c249907f09b208b42e347158e0238e439b8077075e12e44d343af9cba15cc2ba899880ef3aac38a401180ee06fc00843ad875e0eb45ca4a4984463e621d6c3ad07622da21d7c3af07622d32512c5751711288605989dc93d307540e98af293a722ec4c9c57510a11eae2cc8c870f5524a645b81d910f11c06157907512523844111811b0e02049435580f309b241fc3e0c99309491c0638085a30f81264e78a8494927f0f946ce47018d9224fc5c840c79aa2031c380493f9c22088c10e82cf1be6426c08d8031055e21ce819893090e321c428188729263064426c4929a0e63acc1984833906622ea03bc2af06623de403b8180924b321c61148fd87f615aa46dc57316c90cfe4e2857517950c5e78d8498862b32c41cc8d6682370cfc18a83170235127665883951acd046e18a811b067e0e0c3648445087e310208dc11b093a236c85e82390469236e18a849d067e0e2c0f4811b20ea18ec77288ab9a8e1252422c4710781127619f8315071638641824409893a00c42044707865630fa357c845136612ec42842b380620f1a08dc2b302360cfc43f42b382360acc03444af80b60f12034c4af00d10b3e60282ce895f383c25742d589f6108a08dc33f0b460c5408d86af1f6e0b542cb859b009a03848238e7a8d5f090c08d40c3811e0fec061411b82361292158c15f1ac1046e158905903c60cfc348811b062a1abc08a86c9018607d439290c30609155e2b38569011e07d2158c33f11560ac482c831501c20b52158c33f0e0e22ac15890bd062a155a45ac059078d22ae10f8707156d227e6fe839a8e2f105c5f34707867e1a443b446af9c9a1aba36fcd3d177e2e742508b3e8d5f27a40bf46ab8062008409245578dbe0e0a257c4af0982129c45544af916e12bc5d742cf82320b3a202c56d139108ee26284ad114d08360608a0c816702cc1068aa7047615cc2218a80847702cc1068aa1097e29ca106c0b3041a110c38b420d81661abc25f870681df09b41bc40b381de02cc74e8404816710142d5820d0b7e1b7433986d30c4603bc11d80b30aae250c5ec81d906ee0d1418c8caa8aaf0cec2ba8edf139a37cc25a8f32880b03bc202823b01de083440985ab15fa155c4a189d317b209ac51445578aea273425f8992841b155c077c89f047622d446d80ef0886204c15385ab11b616fc36e867315fa394c107820d021e2e340ec8fbd173e12a43558b7a841b249425a893e81df16ac2df86d10cba204c1538e53020a2bf410784fb0eda03bc40285b5077e167419e9081041903be2d585bf0da237ac40980ef15fa13ec15385ab1ca604142df86d30a9e387c36548db90260a9c2d588fd11b6137c56c48db89f60a9c2d58e53020a1db456084ad15c922d644f823b116a16ac2df86d30caa204c69290a51d6d22d6793823b116a08ec5b084bf160922d62b988b517b1216e5b084a916a91aae19e8fb5067a16dc5868e1d209e236c065423b8476216c05986ab088624a448e856d0ae23e2479c49298b5616fc369865512523c8c79c90a51e5124a62d585bf0da6195422984fb08ea041471d8f1e8d5708ec22180b30e6e216c11d86ab0b5616fc36e86730da619546e789310ada288449490a5096a24ea510c33d1f6216dc5868e1d209e032c04e827d041e2bf425a8a44926316ac2df86dd0ce615b4694892303b239047de8345052e2e5a494caf11f7a2952355c55701661cdc355491d89f62602436c45321411aae436885b047613ec22986ab08e908ee76f823b11eb12e4232423b8166247442d88f504763ab248ec5ab0b7e1b4c32a891d1d5a15bc2b68e51214a285a48ecf2711e9241e25f8b0291eb15b42b78b5f116b12fc23248a99492060a44fc7370165223625f84ad175522162278f4a90b7216c440c56d10eb2ddc6b9464f867a4204327811c90b7216c2b685711fda1b0a42dcf2710b616ac2df86d11bd615b4077c0ef1752) (ReplayFast.packedGroup 6 0x32bc1d38431042e084479582750352003a103c31b0d35019e033820705420ce41ab806d1dbd0a8686c88731ba1081e1508067040e241c5af420b8c460754084820b0345081e03382a105f20b6c103831b0fd10be603382a10aee01dc25f89c88543019c1508795040e0c6c46d84c30e290a860338795040e0c3c18d86630da60b6c32a80030ae615b41a142079ba21f9c86c8fa7189220e412382a1040e0be23cac795097e01da3cac57300ce225235ec2db102517f60018a188a2715dc4b640679ab2019a0f3c5750ae6254a033c06721b20d046e88f0d15c23c341a08fb3088e1104051801d0042385c0f382950f6639bc43f81cd1261079e1a090bb10fe14f4768893080cf079c00180c1098a12b482a806710ba212c434884f114d019e1ab8066859300ac164445f8062117a22bc54911f9009622b802488c7000c76a432781160c9a0f3c1e7068a118c2898345133e1af43ca86e48a27267c37285130bfa24fc28189c88bfb23fc2b985031339144e2ba8513127d118e0f3834508c61a440f585c50a8213fc372899e88c7000c37d8ebb08c50e1e2c88dfc83cf0e1c819838703ce3fca1c3c891070d14c622985fc870f0e1c43d45138a06369a1c3c3870a2614f43b084628a270e1c27b85130006110444985311d721db2449d0eb070f22441c3887b9fe621ec0f7438786720e1c2898df500060ce41c38127133e34fc6188dfc8a27224c81984f103ce144c2a048b989e642a2449c87b1122224c0f78ff291270ce443d8c471dbe13c42e3858d0882159c12d80ca91230ce4869487b81ca3fca07fc25701fe32e2439c357049e42ec1d5822f0f5d213e10a8afc90733e9c6248e1901ba1ed23f4cee90fd2130c46b47e9898622e2188c31106a231223aac5a10ea91eae84787a3868a33c23d0c95d0aee285a3a4c08b011e13aa37dc3af097a424a37bc93f0aea40ba35ec3af0d7a12d447f8b5e8d7b15cc1d785771f1117666d88de8861b114c186455789ee3364285452f895a26da086c10d10710be617c817e85cf0b9c2b24463a0d615dc231446d88da12a425f8b2088db11b459a44ed88a61db465e84ec8a171fd4556845309db08a4732812288db12b45d8446390f613143d0442186720d5c036440592a212fc4ad43ff942a12fc4ff43439026245c540872111210c2e423810912a50c1e35e8f0283c30a141b981e08607100465b8463065213b2169c18302fe06f40a8428383f20a0c13342cf860e3fa2165c5730aea259a157c96d0aee29f2156c3990439097e20289cc82330ab4671854b023108d645783ed112508be21b85d8845b0fdc065421d9c1a3c720d2c0b7052a397c2108278826b0d141d3412597b625140ec8af6823f213c25889b880232504493849f1265000e19d80031e1e08742d182af061639341178011023e08b427a85c6823f000c19d8f0f024a0c2c08f412580221ddc092876880070cec00885a30dee004419d85a30b8e13d46f982af0d9208d4001822d026a00cc0d24003800641d211ac33b002237cc3bb846c84470da41b385d682b7095c43940699f5e175a008c06900220abc0ad421f976e2e5424f8bda82b71fa44d341358a1608b2001c2410005048677083990a99004612081210a5e0bac12081210a5e0d0c185801105a6165c0ad85390ba5048603489a6822b159c2b48549080501a608a86fb00d104560348343043e1e8c034821f000501a60908069055a0454364833b1c22087412f82230b76390c1b085d70269088e08a8069055a0cec0908e11043a097c83a8e2901e61b2411180351efa04d43bb822d09ea0fe4231907d09cd04d608a8ede823f08e408f4115822a1d240348121138e047c09a833b10fe383a09ac12100d21d244e3811f022a129208fc223043a0ab42d185bb124a0c0c2a481470d922a5208ac749044608740348121023e045403481350eee1da208ac069026a1d24111821d0242045408fc11f0f560b3a09ac2350d9200c40d241158e9201a4111821d13320ab409085a313d20b2c08a89c70d9206940fa8141026a155c2b2807304b63bd424d83ff0662032c29882fb088e418a4f4c12120e9271e11c8748933f26a46b54237805a0f1c8464235846e0ab42d182350d9208c40fa8c22880300d42008638826b155c04681f5026a00d24cccf7d00d10c662ba88c480d3046c00880b306320cec0348e0b10fe12923a4c1211c210c660908e11023602cc00881210b46088c19d907500d204546fd8441088e155c2ec83690f650b3e85f8e4c83b7076c4cc4121824234cc08d830b00d202ca090c11b061602cc18c801100d2382c51a857520d101a6157833b0d9200442d181211c220874111846d1c720b3c3a4806888db004419d806d06d21b241b385a30b8e175c27e82ab0ed1048618c80110676090400186c90b46171c157899f1f8211b409081f51baa01a24cfc0110d920cec2d185c700da0d9c1b485d709fa0aac18c872c9333074c46546ab93321aaa47fc573112b15d44cf47018aea273a0e4c9e911fe076c4a040118392046c38080b3002222544cccd631a69225605986ab9ac62fb2008c011024b13ec063c33b0b46171a008c1c9043e000c19d827d00a2225438082af0d92004418c811b0b461aac52881250a9a0cc480980c70b7925de03b85750ae612fc4cf493f85262d6a3e0c9a90ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x253c7d2895a84db085c277424d8b4a16ac13641e38b12112c7734155800615b40aa85a1055e02fc27d8e1a82ab0abc17381552122078c12685ab054232ba0aac0bf1f66095c0da84571efe027c21f815485cf0abc40980bf03c60d7c51684b914190b661a084f91eb10b2e2c68f54855f02fc8058217055e15d416542af83c610842ba82ae85973cb44d842af9de226d2136c57512e509364b78ab483c715b4001821704da204c05f824d0cc61b4c32a82af1c762bf410790d920163ecc1a08ea7208e093c0f185d6855f2a8425a900b15150a867868ea6849b000c1264293a14e3efa07ec3fd01fa0b342cc82d884db000c126821704da02fc1a08df3042e05cc5354275950a12d454b426d817e0d046f9876e849b15d410b80bf0cc61b4c32a85a5080a093457e82a71c76153c365810508963b9c1bd424d92d612d48058968842f110c05f420b83b233e205fc0030ae602fc1058217001e083c57e800f041e15d40598a7b11ca29844b38a7f0b023c5c15289870db902fe10580bf0b56264400740bf842e082c2b9800f14f6083c53f85a70ada2a0425a8e9b1e2e29dc16582a50da20bc46f58a790e1a3d4c05f8a82842f15cc105800f041e2bf41658a7f001e083c78b86d30caa0cf4163887f04e9082e10b857304160a8210bc57313ca16ac2df86d30d6a003c1078a190a8a079c2a989ff0762283c32f8f18841715cc1ff8573001e083c2fe8f170a8a079c3aa8a0f0da61ad42a983b113fd079602b8e72823f3b84866406784ae397a007c003001e040c08f8b5f1f96040c007820b142e019c5b581e5023e2d7c25a8b490b423b7c19e83148417040c0078a1700ce2dac0f282db05f1019e0f28067001e040c5658915023e2d7c0ec85a50cc628a436982b5049a2684105826b04da223c1898d1f09b6362a0f2c103001e019c5658915023e2d7c53e85ab01662bf451482db04d6268208fc003001e040c50b811f0206003c0f28b6b042e21fc19e82f8842f1f045a4411f8206003c50b81e50206003c0338a1714fa2dac0598e0b16a2128c5a48ce5020a047c40241e580ce003c0818acb122a07945a884ad1605079610b8a7d0cc60ad436e86730da619542d281e5058e0a4c4d0833d05b621fc47a8b48852709ac2f28379068a074c686888e842f33941a38105021e07945a48b511eee2d6c2838583032630720f2c105021e1fd45a4411f8b320b9a081c1e50aee15bc09a800f0206047c39c8bb509523ba208fc067001e047c10b82db12860c2c7744217801e085a08fcae309522bba081c1e50ade04d408f82db02061c5208fc00f176a3b7c251833d10fe2e4a081c1e50cc61b4c34f81350aee003c16d874313720abc43f811f02060a4c227850706321342081c4f708aa040c7fd8cbd1dc20c0a18cc3eb0aca16646b2880483cb000c03380b30aee04d400781e505b6085e4e484a91371079618c8067001e085c05981350aee0b6c4ae896d137212c4849874319ca04147bb81e50526267c2838708863304d42bb8067055e0b6c05942af801e0ebc25189b8842f019c059800f0aee0b6c4bf41358006085c0338135016615642d0800f0ade3b7c4a1833d055e2f641858dd9062b426c18c89de86170ad412642af8b4213dc1a44135842e0c542ac8577026a0abc29c82f98b921c52157c21707f6003c18a8577026a0c2c16d85771392267c0ec866319f21b4c36d83450c46195434f86b1056a0abc41582c5034606142c3841106623efc29b85c520f624fa157c2b5021234348494135801e0abc18582db139225b40ec8135052d0abe15782db133d0abe00786630dba19cc17c82db001e27247d282ae87f7003c2bb83fa8a7316ec19e85a10b8e174c29c827c862b156400782170aee17dc35e85bb0b420ad418a46bd8fea041400786bd1c76194c6f58cd710fe1d8419e84ff19aa275a35ecf2712d917de793895c8ab31564007856f11ea2e4a2acc55909720b6c03b455985b60eba1fdc2db12b90c2e00782f985b6233210bc067001e0be416d821685f315bc57a421780ce003c710411982321fd2007c003001e0ad418582f90b4215cc033856d042e3b7c5b08acd122e0cf41268b711ec6277c279885b063338744568190849b076419e866319f21b4c1a286231fd209f40c287ea842f0be42fb8575001e0ad4033857306160b6c38a831907f623fc10b81d919f20d1412684a913350936843824d13460f2c11385588bef15b435e81e686170be427b85a106160d267b18ede86170be42b9800f0aea0b6c4c284ad0aae266a10bc6630dba19cc36986550c46211c18581d3058e068c67c8379042e034c04c83490bed0be6001857305f21e542b68b4b0f8312e41a1479585f215cc33186d30d2a19542b6881316960e9c48b42f9801e0be439cc2db0e2b3df44cf418b8b720db47d7818a8687030458442f98ae6198c2ba86d30caa1a5417c834305b60ebc1d3c10f058e154468c434385b6079a17cc2db1189062e1b5818a801f003c03380b305b625da150c9ef13ca285446a81d9074e0d141a38a1f052e12a4508427591ca043c53b400f80ce02cc16d8573001e019c00180b30aea0b2c0f389a913460a9c1448e0b04ea2674227899a801f000c33186dd0ce61b4432e8deb0b4a17241fd87c10aea0b2c0f3834719aa2bf4462873b0e72268c15385cf20ca) (q (ReplayFast.packedGroup 6 0x370204cc09904ca08161958db4827b10bc2158dbf0dae3702058c5f10ca217ac74a85ed1b6e0a1c667805f1b5218cc31e813d04d235242078195053637046bf81d101e633a466e84311b8500666db828701c6333c02f80df1a4200e404080e51b1e03346318df71b7e10bc1f381c30bd217ac2f8867f107a1a2c74a86511b7606b40d381a91b8635fc6b080191b5204f41348704803303e407180e5016200640c18ceb20ee16ec17b85591a45006607c80b1003211f4248848b07a20e34511401981f2038c07280b50162328422882fb1a460e641028e0d003213841c446718f2e305a313c003144d0d7e0e5907c8217042c500433383561a2a164c44d021e35ea061c6cd17d22f841648bf50ae62db433880c285932f844a48333173227643658af90006295c1af856d17e60b2455790a50cb6189c0da80911a9d19c64ec8333173225243658af904ae03f45e7850312062abc15a8e8b0dd21a94815433397d21b344ec833d0d7a1b2c3388bf515f225245f081d90ada2fcc12b80fd19e22f3c1a2850306ee240c3358aaf1bd63e3480f83328ce319c42d089d91ec613ec5b6870d0dd519c62d089d909e63d8a32fc95f0346189631286271c6219c432f82c68a0f0ad468643339776141c19946eb8ade2fca366c4430d791b2e3658353104a0d542eb86bd8d7a2db2365c9d9189209045f482db01851006127827886d3063c20041d582121c840ea83688d7b15cc5f446b7886e35b2359c57310b10f4e2d38e6d1e2d00562ba8840800f01a43d04005885e15540038267002a001441083d28ccf021478042b9806a0ae482d435986b239ba2dac5b51dcd197e13583788cb3173c75745fd889e141c35942e38b620b8c3758e448bef0a9c1a388228b9f1a5432a83a6817f173c58c87d301822c8476087a5163e15d44c4825705b6083c0da8e9b0ae62bf41528aff14da3d4c04e80bf1b5517461a283148b9f000c50145b588b216642da83bf02a9172619e82571c4d004649580108b6721dc19b40dd81ba3af22c1c8ff1d49160610080030449117e1a0827921b215a420c8ea287530c6c7d34215842a000c4f5414397b61c040a1881117b6405c27d8453197a1c6a0a1c0031496114c85083a9203e2f6c08b88b708be250455187210cb21adc0a182150b02273a0a1c14317c1160680f80f301ea2f6c2b686e917c5117e22f845317b613ec65e80251022340480b45598916124470644878da61a7c149442da03e3cea0abc6110cfe121c216902502ad153e5b58a7d068e2b2a29ccd390a7205640b18cb48a7334e46518ca48a5f00c418c42b3803a0aca285c0b71dfd14266978c9d07ca34b2277cac3121a221c6be8a0a89b715d441d44d19b7e10b46e144b184523f8a251cebf1cbd10867a986aa880b13dc68143ff844a433476443fb9676140c592415b8a9226540ad436f84ae3d4c74583450dde3a821b4ce3303450d9e4a5810f17390d7e5cc810f12910d2e467810910a10d26114832c866716cc2e843278006142a18ccee7078a11da18ac2b51ea50c2e0298e9086070f643ee842285f3152441641e38b72078a178c20904ed0b2615a83651ea5096e1648034845b159c12d822d0ac90b9e02b8224856f0fdc6d542a1856e0d2a13ac88d0f01085e27d8cd8841717542e981cd0bad078e1b28cb282e708941008eda82ab1c942b3825d006901a6001806881ff0ea42a940bf87ee15a2034c0bf02aa02cc0f18173067a03fc1b4806882e7078c0aa80b3017e0a84173821704160cf47d88a390b7e1b4436e8deb0ce633c41a2827502e6390416d820f15fa23a44788d5711dd05ce0f182a105ce085c05f815504160cf47d88275016633c41a28a390b7e1b4c32a82f102e629a2178c0b30dca2f942818ae711ee1c8412a8ea910e109d605f8155016613ec51c85bf0da6195412b8457067a0b6c0da820f00a62bf41638877154a2a5c08281390eda2a42105c0b313da16fc36886dd1bd60cf412b8fb108ae082c52689fd11c63a2c43b809f0369082e059825708ae0cf4339827505e20c2c1058e8b068a0c9c19942f1816627cc3d589e284eb0c0c4fa421785ce055415081e3016628e42df86d30da21b746f582f9042e05cc547421782aa28e42df86db0d621b4c32a821704ea0bc410584b503b2380c36642f18da237ac25a891f2032239a13ac5bf0dba19cc368865d1bd61b4c34a865505e2041c13a83a7150e1f345c585cf20ca335482b8fbd1e5615f42bd85070de509d613a90a516fd0bc62df86d311d624d449e892115fa151422685510ccd085e059821705e2140c3d186e485e30bc456942f982aa02cc51c8257017e0be45268a4313fa28b44718a59089a3a2c2a2889a85f319cc059825708ae0cf47d882f906060c2c7458ef910ed0c2e468901911b10c0e1308a3b0ebe1d8c4f38a470b9e335482b8fbd0afa15ec2848e9685f327d425a89f085e3299485288f885cf05540f180bf01fa02ca157c73719a90a8605f81550166078c27c8f5a852f095c1b7421795a2298c85288f683c7078c10b857502aa02cc05f80c1049a09b625f852e849b0a5c70e806986ce01a20f1c0bf042e09b427d81e30aea258c4b98ce5020a1db423641e384da093410b857502aa16fc36e867305421b4405f82af19ca2bf415381050a9e078a157c96b097e2592150c94d117e) (ReplayFast.packedGroup 6 0x35467383db1b8636f47778df11b7e13341f3828c809b069c0098d4901d635840268ccf01aa296c1ed861f1b7a0624048c4cd1be101360e7801302fa35846a480eb0216180c6de8edd0c12184433080ed008b36fc23e83d8804703640ee4013804636fc21a80130046385c6df4013804636fc009804d073e1ec4171403f806241ba01cc03f0385008e0098dbd009a14cc08583e3008a119c27b847301ee008c6b0848521ce1a6433f861102ae42cc0768dc300723702011c04d008a13dc009847301ee3fec65884671b7a0e3c1f185330216006466d8d771b1e35fc1f98dc31fca05ac667803f01aa01c42f585ef0bc218c401181af081a071a022c0451a42024409b8d608123004c6de83e3090a02fc0978019008a348473883cb009a318c24a833d1bf501160098dbd07c60f2c0268533021601146b08485017e125428785190a7a01cc6c7812d1afd0116022804d0026024427c8095084501160098dbd07c6042c00c829f1a4202c46e0840f008a35843f18ccf1a262e8c0b285e908fa120433a8cdb1b86305c6c781cb019901160588dc1084e006414f8d21002636f42078045071e0f8c02685330216121477b868d0d021a1426685e11c2619e417b83b701da132c6bf8069028201ca058c019053e34841e5804d0a66042c04a8d61090a02c4268853d1b1e04b487f8d7e825b22640d74095802636f41f1804d02161f8c6678ba30bd219fc5ba8dc30a7a072c8578d8f012a04b2058c0131b7a0f8c02685330216121477b86851c2619e407684cb1afe003c079813c8027013400984f91089004e0268533021600646fb8dbf00ca2a6c690808105d2370421381e10026333c5d180cf02ca17a42f7847d090212140ac86311b86358421b853d0396363c24681af1afe022c0658dab04fe0ccc6dd401383c237dc6df82e91b82109c54d8d21009a14cc085816901c235846c7848501a2004c05f81951e42125428c80b083c337dc6df8a9b1a420134299810b18c60f9c667816901c2090c6b08d8f1b5236dc0d4804304d207846848dbb032a3d7c6bf42e9872e10546f8900307850b8e0018cee856336d4151ca1b1b6d004e0d48619090a004c315428f9b8a0a1c6db412d9afe0114026853302160fa41408d13174610346e085ef086618c40d78d8f0a7a18ec66d85bb21ea04b424d849285032e8c0678f0684cb36dc6e282870c6904f60018c8e826f03c4001903a81eb103420787e71a41026654d8d20802719fc30883d1002604da026c099027a36f40268ccf07d2030445289f9007e2e443b481050216000c03a876f0be219448428a6b01ea36dc2ba80d7054503d61538e2b1c7501361408099027a2e440b580e11b1e099427f80030ede1da406088a5009a395c53582a705c60d1c55c83390715013604c804d000603d40954281813204f45c8816b01c2363c1328437000636f41f18dbf19de385a132cb910ed236f46e190c50a6a395c4fc806916660ec45c7413d84ca016404c813c84cb026415941c7853e34820acc481090a370c73f8d608133006404c81591b7a071c6e083911dca351c6e18dbf08ce042c1f1848107e602fc2988d8e838f026400c8be682b3026400c8ee51b7e019402c810b2066142c2248d471a5610946e18dc11b8a12046698db71a420a1c0b28ccf01c205a41218d8f1ac236a40d489d0813302646df8df702b106ee6d4810b199e36dc0b1c269060d056663190a10b2a1674229912a813300940ac81631b1e119c085841f082a34846e08393013205a466783e702ca03041f9847d06be370a0b4c16b0c0505961f381ba813310546e08427083e1bc469081631b1e0194206846700323584242816501320f9c13240999b1e35840d480d1021606041218da91b6e010c31e82690bf217d43708615107a0a040768dbb013236d20b2c4850726042c06083f321661a346e18685099a10dc2968e13038e03b46bf41638216058c20f846f082a34846e0816501c205a46678d6107ce12140ddc88b1745059608580190c06333c1f381ef018206ec0e081bd11121f846e18df91145058e0858dbd21423fec2298e0505d2336c6e18d7f1ac2120c6ba8b7482b336f44368ffb07ba36fc1f180bf090a12046b08dc3039614a2085c01902a6058c6c7810b199e0ac40de81ef02c6363c0858ccf056205946a48cdb0032054c0de80f103da046c679410b82a6180c0b18d8f02b214fc085847b009a000c1c4410b82a63b646a4800302161314654415982a6180c0b18d8f18c605646a4804d00060a3c1c4c127024603dc239428f8b8a227c0f881bf070505660b18d8f02b238046b04265851e333a0b3cd8f037a053c00c8d5903d9058e132816702c635220b3c167199e054c02680f105f7000c09142f78006049a04ac19901290a6e02d846284cb05746b0413d800604aa04ac0951a9103360ca84cd016301cc6bf4099865635fa04ac1951afe03cc381403999ba35fa00ccdc5003236f46db828701c6333c02f80df1a4200e404080e51b1e03341f481c30bd202546e18431035a1a2a04ac0cd01c6037c69080e51b1e00646de8ccf00720fa40e180b10bd63a546db80991afe065450d809507b636d41308d4900ae160204cc5eb1d2a17a400c8dbd1b6e0a1c0718ccf00be037c6908039010203946c780cd027a20f43458dbb0352358404c840f215e))) (q (q (ReplayFast.packedGroup 6 0x10429e8019001606f402781ed0026003429f8d490eda0bfc37a8358809f00246c78011001636fc0b78145199e0f9c05f4041802200246c7800b008a37046df83930026352408580191c02333c01d816507ce348485980ad15361a142f08dbd0cf242b4234840d09923af408140118012363c00581bd1b7e004c23e84811b860104702907d1eee00440f180091b1e06f402280131a92006487081511ef200746bf8f3d032e011e0518d20808336fc2408dc3001214f46c740398012059a005cdbf1ac212146df80451b820e4c213800b0072184c34183f10aba371201cc0451b8236fc6b0800b0726109c01c80131a9203a40328087021603b41728d7f1b76090c6d4804700820fc434785df03f60812020c04506563eea01ccd611b7e01146e080131a92042c667803b0082013c01c90b2809f333c1f38dbe808335842428dbe801701146e0840d001636f42078d210fce3a8c12340398d0a1a2470985f30156417a005cd61081a36fc0048d8f00322a6c69080231b8606dc00580d31b6d008e29e8d46801712140098d4901d201146e08427010e042c147860080130a3c0228dc1004636f40048429035a021c0098d490072333c0278d7f008213346bb800a808301146e08009004636f40438429035a0a3c01c8ccf072201041ef86a70d06014a020c47d09020102029c0f507dd013e0758193099e182c4048b268083179c6df4023804637dc6df4023801214d401180451b8210a40d68087021601946db80d91cd60a1c6e24023802635240cc8098801301146e0800908563712005c0131a9211a40e780451b82042c6b0817d01d21b9c0388d20801337140058dbb0356370c0e780451b82021c0098d4902160a440048dbd00a6348402080d10332013c02f8ccf0c0605f47778dbf00ca3d0431580231b6d017e02f806e809f004c6a480531a42066406880091b7a002c6dd82910356370c0228dc1010e013c667805f07ce3a3c6df8a5b1dde3582027c0531a42004c6a480d1001236f40058dbb052206ac6e181cf008a37040438019009e01f40be8eef1b7e01942ff8e95048604f4670406f9cb6070a029c009153636f2004c00b1b760a440d580451b82021c0098d49021611a401c8ccf00a600240328dbf00e201bc6904071881e1dea029c0451b82021c0058dbb03560a4401c8ccf0026352402983e31b7e01bc69080d1081e0d3c2ff406f9b86073c00986e71dda05ea029c00b1b76014c06c8db680a701146e0808703560a4401c8ccf0722004c6a4846900923a3c33d80f5076900e602f83e901aa396c01c400b9b86073c0228dc10026352400c81cd086e1ecc6da80531b7a012423483910016333c0c1805f07d2035401c85eb0bda17841da840f1a4202246e28667034e06a46bf8d6101f236ac782400b9b8a014c6e181cd003210dc3d980451b8236d42af8dbd002635246db82431b5207ec7bd85fb0c923484349800b081a1f9a029cdc300a6333c0e68019086e1ecc6da82431b5236dc6e280d9008a190c6e040539b86073400c84370f6636d40228dc1010e004c6a4810b01aa014c1f38dbf1b8a1f74777828b08fa409c6b040538026352401d8dc3039a006421b87b31b6a070c2f58e95153634840cc82a2809b021c367883d0c9501160268d21008a012c00c8419014501160298dc307d60112029c04d1a4210640268d210032029c0098d49012236f4024843b00e235fc0758083009a348400c8261012a0084025805308063f746678da9099a156c02f83e9051a363c0ff827f04a236d40fd824b0c8a177c1c7806f1b7d02560268d210032028a048c04d025a3482038c04d1a420fac20c80711b861f9c022cccf008a035c6db407189c642aa026c0131a92042c02080711b1e03440cc80951b8610cc0268d7f09c637c46de8469215e358407481110ef614cc206878d03ee16dc661404d80e2363c0098d49033203ac0d380b10c1a182c0268dbd0c5a37c430e809680e3004c6a4810b019a333c06786d71b7e0f9c5d180711afe065c1ed80f7012236f2038c0cd199e042c36b8dbf07ce2e8c2f786790bd617842f4867f07d601c46e180131a92138c6f88e051b7a11f4234838f1fce329c26483b9085e0f4a066c6d7002603346df814d1ac212140098d49071e0f8c09b8fe7085e37120a6c0131a92042c00c81bd02de01f400e804f029a36f44138ec2826f11a402086810bc2104c1da409587d601c40098d49021603440d681990a6a077c04a862f1b7a3a345ba86d71b7d01c666780cf008901be00c8c630832126c21c8449030e0cf464f40459b82333c00c8433008a112421980131a9200ec085801918c6103420c8417082a34846de83e900e20a042f48199032e19946c78d7f1462139413f837106fa36ec0dc834d0b963712022c53300263524667803b021601bc2f485ef0cfe19e40528dbd07d211a45ba8045098d029666781371b52042c00c84431b6e371406b828721f217c43288635053a348413080a4826f004c00c805b0882110c09b83c119fe3b8441a413d9b5209a46db4137883a112427b83c0825b006479d40f7802635240cb80eb0bd217ac30d8e950312004c6a48197003206cc0d88dc31b7610ec3da82b0809b004c6a4819301d6042c0268edd199e033604a8dbc8163004c6a4861f1d9d02561cb804f0ee101360098d49009a) (ReplayFast.packedGroup 6 0x291c00cca4b003201a4522401980a6292c50286d11bd61b6435d8a4d009e018440985790a8e17342b78ded044e28541a28005003216ec517406180a6292c50286dd0ce61b446f58a4d0b5a27d402782610ebe1d8c0308ded1caa3d9c1ba857b0afa3a62030c5d1009d017e19e829680bb0cf42ea81a50415014e5258765148a01a42dc836b041624ba027c95b0aea2912026c20f001d011e00182890a2213c4094859506b9005e0238970802b1034081401390ca218c66680150026219c00b86b28027012c42a80130dca013442f850310c2110c359404d8096215400986e509fe3984359404b9ab201a2022c94b12720fb448c4041846a22f201bc0031415006615a82ce800b001427a80c7003200dc1fe82490b021b8c7d1804c806f001427a80c700321b8c027804107ea270c1d1805d00a6170c01b85210a22011410e804b0b023e8c3b440458b2e0c7c2ea403789ea006400280c70dc6013c02089c300ba00dc27a8019000a031c371804f0082270c02985c300ba0e8c1fa821d00960c840224037803200da029c0530b8d017619c8fcd00a7164471440418032010400284f5018e1b8c11c804d1be611547d18ed31e7a160419182990bad013e002801909ea031c371805d1b02013651f830b084500e60ec8978800b00141248038808313d400d86ff046d00e6002803909ea010419c900b1f9a3b5c3ac85911b1a0d4c2eb4041800a01340598040809b3df427a8443087e111405e8dab1f36063411985d6808f085455440418032277201cc00509ea031c00c808f07ea0fe402e84e300823f340258039003e011c2d9404b811e165c19b8047888a36ac510403989ea0014063805d09c600e4020c5c30b220cd201cc3a509ea031c02e83a300323f342cf8037856a2882002c4f5000a0ff41fc8039006e0e8c02085c3064a011c2cf82090a99011e00c800507fa13d401c80370082170c1908339064a01142dc8a20808b164c1fe8443008a3f2451040458f9641f42de81cb05fa0c4c6ed872c808300141fe84f5007200dc04680190b8e164480a907f04b2175a01bc03709d100e619484e30b8e168c02e403780ba163c395400589ea00142e3832506420ca479e845508c200e42118443087e0f1c00f8036807313d400c80050b8e0ca41908325088a028400f8443087e00de79e85990b2a13d427590110baa3e140628ec6800b023427a84cd081a163c2c58ed309ce00142118443087e11142eb8b1704fe413c83e847d1bee00dc62a8c7718ea318463981f90ce2099a01bc03718d6307c6348c53182e410431e4037806e00e46828c24807307e401c86370c9a099c31a8c2880731a0c74a8c170c7a309a01bcc5f18ba316c217900e800b163c79e832b031e13d42738ed30b16170c2d085a3011a00642f1903b088610fc2228e910bae2a6c58b8021006e413c83e800503e6434c0f7400588fa385c0028c511896310c62686871889001670b8039008231c463b8c0718c231cc1f28161000901060208c85181e32446468c6903560584043842b079d010606c80450082300c1ea8c5c808b30346458c891906319c0b0842f010e06ac1e7404181b2010464983d5182901060328687085e31ac0268c64807330e46198c2b186a1a1c6164019803213d419e85c71f6203f46f98ed70072164419e8fb104f2385404e8443087e36ac6208aa680773aa41a4401980320cf427a84e307ea171c19e859120fe3fa419a84450f6500e612785d68033006427a84dd0e92139c2308039013e096a01cc4f5067a3b5c20085d6803303f4001805c802f005c2dc836b0df2082a00bc86500d2218a009c345068e0c544294011897a2e5a005cb8f001600366948a25135a1f3c12b83150ad22e242b981b5168e027415b400b80d22e22004c00d199e00446de83e9002e00446de80091b1e01146e080131a92209c234800b081e34842068b1301ba04d2005c0170216004c00888271a9236f4234887d001a05fc09f9079008a37040058dc308520e44667803b076a19dc33a83ef07ae13340c88d7e8017005c0088dbd001a333c00580131a92042c247848902fe11dc23483e910f9005e006800b0012363c0098019002e0f8401880410072370c0e0853d20fa07cc0f7835b05a501060088dbd001a0fa46674039802635240068ccf0076042c03a80451b8210a401c800b002e0f8401880111b7a0e440048d8f0bd219d41f783d7099a0b446bf40398016005c1f08021002236f40228dc1003210342078046802f10d40054011801a002c00c8011014a3b92008c01900161c7c69087dd086a00246c78013081a004465d81bb001b002c6fb800c8023407c3fa8304801b002c21a80091b1e01140098d49021636f4234800d1ac206f40b78e011de61b9c7048f211a4220dc6bb81971afd00366de80091b1e318c1218da9001a348402585e319963d8a006c0131a9203a403080451b820e4402480870022003400b4011808a37041c8840f00263524234804900220eec074810b0422044c006860e802319f4006c65104c9002e008800b1b7e00246c780451b82004c6a4810b008214cc29e853f1b86003401c816f199e05941f38d2121662a6c3428dbd0cf23e1a01cc0091b1e06f40228dc100263524085801903da053c0a590730eda3c8407d8d7f0e8a133c086400d8016013c01c80091b1e)) (q (ReplayFast.packedGroup 6 0x1067a78712804300fc01080410c76016c0378cd10929016e0208cb11c9d0156120800e80830154020833d212d015602a802108e2373202ac055004200fc658806700b604942b9808992322b3c0ec8b6280b73fec08b8cb1003a00fc05990330a16172202ac021007e016c04480430ae60152044cfff196210cc22480e30dae0c22037c3951ff9016e6cf80411a2e008400e803f067a016c6ce849d1dca4174071827d1b32331c02b8e891b36103c2a7806907d22c1a02dcd9f0082345c010803f067a3c9c1e5805b1db205ac07188aa80b70f2c2d085c708e2366c184840f00ab010c0348b068043007401f88271eee01540108495011203241ca849b078a016c00782cd0d55008641390dd08a600fc02087f51eee0154819814b03223b8467f801d00de0e5401083c480df0cf40378492811314ac24a406f8b2e136202acf77003a1fd46f08d4680830bac044801d007e0cf422987f500de02447bb88270082025c7708055016a41746f0803503220e542498597066101be3fa87e7007e01bc454882680df1f9c0f88a9b00ce01bc021907500d213ba037c30901be3b92033c0ab00d220ea00ec33d0b423bf42d085b708a6007416d8e0d00ce13cc64b87b71cf1019e3ad801d807e0074059833d1be6003c1ab8d54803b335c001803f067a007403780670eea20443cd87850e62392415381d9068a195c1078fb480430cf40108801061901be2db833d1b4a0d5c724904f0f4e07a47fa4067803a019c6d186aa80cf114c00f803305760c6432784f311a5010621688268063128c1d4401d803a006c02085b71b4a14942918221209e032c04d8dd0803b0cf402085b7000600fc2d080671fea36941ab83ab1c6a148400e87c709620e54766401d8b6e0644018801c80cf1a6c020404589463e9a020ccd70b6e00fc19e8453012207c402290731b9e019c84d80f3081201043f882431575019e19e909b1bad0116033804500ae014419e827c808b019c00d8c9719ae02ac0f8803f012216dc229823f0812367c70e904f008a346c04d840680cf325c66b80ab03e200fc04885b70006114c2d0806f00ce166c8768877057a0d2420480411b3e3874022814b1f56101a037c1f1011233d4203873080cf16842298dd5192e335c01f85b700060cf477e80ab03e2024419e84091b3e24a402281210bba02f42038f1b0159010604881f1016601040558d9e809300d443b90fa807f029c03382b5007e16ec22985a100de338c10e82ad074232c405880030bba090c0f882610472002435083091b36331c6a18d95009239a2058c24100cd029e15a9095210e10f42d08ff11c2d019e05880a7028a0ad42dd833d08a616844138fb504ee019c104811c816309bc053c33d056a029c01f827704fa16ec22985a119c608242a68021065a334a053c0a7056a338c41682b5014e16ec2d08066814f029c01f8ffb018a02c427d8dc6818b051c17d40bd8a9a087417840b1801e1aaa056c6e7061100fe15a803f19c615242a585bb067a168441380ad028e02c47da803500aa1b1a058cfb11a4502b617c8ce2807f16ec0018ce30a96152401f833d08a616847d8811d1f6208a45118dad024500fe22981471f8e16ec01f90c08157072428f40298052029e00180a5824e11c42764029805e00a4018811d0565028e1e3805504f90076017801d1c5e33ea04bc09721b9027604e80a5014613dc2d080a7176a15d47b189ba814f027405180a509ee16842b685711ec626e2052c4ad013a028c27b85a11ec61b0a051c8810dbd027604e84bf095202fa04ec5d90ada027204fc043097e0276802804281330264418884303b2213204cc1db1932230201cc00b0072231a04bc02f0052368c15940959eee1f5c29781908123000c18e408d871211ea03ec4c10976002a011c0e5004501d618982a0807b00f473b40738a3a1432033c45d062d017e08489a480872cec59c8d8700862afc08d8a0700ce29c4153805f0fda0b12033c0431ab22afa021c05f161e010c4c78b3b00ea29c415a8067081a00140398b251672198c61b86d309a615c432a86950d3e0cec7888a070fda10ac1638d1904263f82039c00507f601ca03ac043131e392c2218043165a01d41fd800500ed01d659d8043131e3fe413580031c7a281a039c4431659017e59c805f157e2cec33186db0d62019c0028b2500e62cb458d8e0280e7110c033c04300ed017e021900b00ed010e59c8b3b00be2afc03386630da6195459b811b140e010c538856f1c762c0c80587ec80cf095c22f405f80862ce406083710166017c2cd8f5480bf0b2c7b1833d00be06947a94043856a2ce40218e0700cd010e59c8067068a3fac0c28b3b0b4a16fc369869f067a119402180051be62cb45928fa9161d010e039887f167616942df86d30caa010c59284f1000a031c3f6800f0e22281a039c33d00e3110c03b404396760ad42d285bf027202fc038833100860cba038c2b506c20d8c55840438b76242459d84cd0b4a16fc369869f0d2a195431187a90f5a06141958d7700e22c3c7a284bd11060c0450387ed020e3d8416390f31a32104402183910bb501c60a480730fe9019e0378abf00e22cb419e8443088e019c23240719676169448481d91ecd01be1a88b67102a0c447f9824f01ca28c42208e1880cb292c029804b148901866d5831480a7) (ReplayFast.packedGroup 6 0x3d5206ec5b70ed100ae072802b06360e041bf853a805700ac02a805b006900ae0f58357045e0c1200dc02b00360892051ca3f01450156103805501821a6c18780691d26372c3fa823a80ab081c00181272016015434d40db8d8a00fc55c40d5897e12cc5c240d397662d4c061844304e9034656a80d100d22b6a068c7d915b63bac05a85730da22b146f580d100162b5c7be8315000a2b741a28d5715a1034656a857308862b12063c4bf001502d605a85bf0b4e16a43318bbd016a16fc2d38663018e2faa066ccb1023e003a063c5bf0b4e198c59e84b90aea2e6c01f89da816b031c70580b4818f031c2df85a704e9031e06380cd007e198c06884bf101a010a068c13117b9033633188a4818f031c066800b09720302066c663096a12fc58a40c7818e12fc06040c7807e16fc2d38bd70aea272a05ac18b013900f62d08e0d05360b9c23b4001800200f2058c0010de502860008cac813700047ed40998002181a043c0011d05021626d8098810712d40878cec8103043c25a82c7045639f203fcb2b179a01fc45884c517a901fe03f8bd50ffa12e425f84ad170e2f245d38075080901fe0348bd480df07f4617405f972a12ec021405384ae0da43744035981620cc01a887900a6402c5c84053806a21e441988bb05b2264a01acc0b106600d445084fb0b423d8c4e9404d9fee355a01ac83f009a22bc001801306e2113408788bb0aea173c428866d018615147ae886f062a0d142218034809b001441940419ea6095c1a28e8b0c7d00d643c80ab06ed000602f80010da6031a000c003006a000439985750ed500d600080b10c4601bc1b880031e4e010402940018002013401a85750ae61cea01ac7410aee1efa000c04d057e02c40688081010a000401a83bf02e6160450482411a4d00d605886550002083c16381050586161c02681330069000605884fb01a2013432a8001077e2c7403f83fd006b1a7c0418087006901fe27d8655077e2c7434f8083010e0b540288133006b03342ba84d70e7d0006058802500fe195405880cf009a034c01a84fb00fe0344000825d106900d603f80cf00023a4403f80d104ba00d4079811d0b4201bc1b8808301022f14687856301223454809900707920bcc1ec80b51a150006153807f0002028404d8b0b01e6035401a40a181a201fc0418087010a36142b580f303e9026e068807f07ee036c06a803501e6028472c8337016e026a06dc0dd00bd000627d807f0002036c20d80d508f10376034877c81b7021c0428daf05823532000c081010a3474160800081ab034403f802f0a960552069c0b101a201fc069859908b20552069c0b10caa0b140828ee6819f167415282c5020a0cb411f8876809b02c46e780b1067a426c02f804d0caa02c4037805f06e2008419e869f0586161c06685730f7612a443f87bc819b020c04384d70fe502c606880d3019a033c3dc80fd019e034c06687c901621a7c32a8083010e03a41078d910585033e06980cd0d3e188c041808701023d1406a80dd0006036c06740d58106188c040800301a903a616d80d081bb03f406840db9ec21c8a06ac7531ec21c72066c0dd01aa03742ba80cd0106188c04080da81bb1a7c04180870faa1efc7a280050fe5034e2b980d281b73d8438740d381a6000c3b540d38faa020c311808101a503562ba873c81a3034406a80db0ae61f0a06dc56d01a10356068856d01a203542ba880b0e8e017c03783710166027425a803f0fb5035606d86d301a9036e34f84f901a2020c0438575000a1d1c3fb8f631e8a16843ed40d1902e036c02f80dd0d7e1b5406840dd81b60f2404380850ac2207a06dc05f00de0dc47be80b281ab031c02f40d18cc6207a037c05f00de031e78b83c880df01bc36980d1000622e431180c7010602043b587d501a73d8439340d18da6000c068820f0caa356402f80690efa3bec3b540d18d3e017c025833900be020c04387f31e8a1f546f9800e819f020c04387571e8a1d72063c04b00bd01be38c806f0e6a15d43c8406f80de000c3a780050f1e031c6e7878a819b000c39940c98aea010a063c083010e02040bc40c584aa368a058c0030ead02b6001805280bf017c3cc872f0106021c058880f1e9e188471b80ad0ff2191c7b584d50fde20bc27f8eb4816302c405687f881631cbc0418081099a031435286290342067c08281cf018e1f7c7b080b0818f13dc7048805153637c42a08cc51789031602f8083010e3d1426a84d70fbe13fc225844f09ee1fbc8758bef0ec2306c7b881ec817b00144d340b58aaa344204dc07f01960b5c04180851616360c3d780db05de0bb4360406f8f2215cc3c4405f9036017c2b6882880bf01bc02f82d90135017e0588087010602b43fc805f0fbe3d14352862901023d84397405f815a1fe40418087010202d4417872f00be067c5978621089e38dc05e405f839e017a05ec4d50fde13fc6d2405f816a20bc02f83850e1502d6056880f0ff2020c0438f6b0d461bb405a88291ab21e0c847834519e201ba05ac56f20161f1202fc003101e02b43fc87730102017c417872f03aa0d6c3c1405f8106021c7b586a50c52017c39740b180061dca037c06f0e9502b6002809b8f8a15cc40d406f8aea206a033c2ab0e19016e0a9805b06720e0c1aa839b0715016e19c838306aa0d4c1c583871561)))) (q (q (ReplayFast.packedGroup 6 0x7c0aa401985ae0064034804110ad010e256803680830b5c034801911f616ac00189f7054e008c577804109be0342020d09d0fe9008e25f803680330b5c05980230086093416b80690082010c0018059146612a4221801880b3008c035804305ae02cc67281051f5e16d2021c02300d6010c00e82d70166003c028c787008e21fc13884410229010e00780030dc602a410782d700d2090401b811f1e2a2bf412188dd12ba285c04985088047008c16b80690086003c107800315fa2952021c5ab0006357401182d700d2295402180b30caa3d5c77d404385ae01a4011894713ae38fc36986dd0caa19cc0218efb04d60de40ec844317b9010e0018a548083008c16b806900822bf4672820f020a003c5f5806b09f61db401b84ad01a5010616b800300d2293a011c2d70166156c2d58347004616fc6f686e51ece1b4436e8431035a19743398375050e03642bf86690d52026404d806305c1008e16b8023008233dc82b404180060d1c16b80690b5637b43728f670afa15ec0d680d90886003c1078afd142e1d9c064402380d20d1c2d580b30b7e1b9436986d10dba19546f5867300463e942818937055e03a400188dc804716ac2df86dd0ce60d1c6f6857b0afa24ec7de837503ae07443ff85ab0b7e1b4c32a80ad04f6021a000c041006e00042d08c8118de0a1c0118c7d07c631ec12183c118ae10346828070804700040718051006e008c21a8c7b0486179c6378c57000208f400481f902a616342c585910b8616842c7847d1cae010c0378c3b092e05d409d8e4718f207343d9856704ee31b4059826313aa0ec44d9405180021684252847d1db201ba020c2450001008e00085a12225000603b80231dda0002011c0230886028a000c0771ede00dc02083e90b42008c22183c1187a01dc29e8c4b035202fc645828702be035c21e858b08fa143c6618c89085602840008c6704723162011c58b0b421da42c78077006e01041f38059093227e45c8805100463b940c080df0aea036c1bd4051806e01042c585a10ed2163c03b83e700b2126421b80f307d201442958c3280a300dc020807707ce01641f4858b0b421da42c7849908fa27e42d1803700fa2e442ba837b00a22e0c8888c3d191631ec143817701b6312c20c80eb1911016607985a117221da42478c3502da31f2020c04117fa03c402c844301e62fec0b68c0880b301045fe803700ee16841e08c0d07c63bb46074041806e01dc0978041181a0f8c6078f6f180e04bc60a828700ee10dc2c5847d01ee14f402c850f0886300466180d902ba304421580b11f3e039c0c88bfe81ef07f45fd8c07006e04bc0208c0d182a0a1c60485a10b462e4403e89f900e605dc1d68c010aea0dec02880db08323044075c12b0856039c05840db8b86425a028c5c300a23502020c58b0b42163c1e084430ed203cc24c804117f5028e01b85a1078219ba03bc58b0b42163c01b8077092619bc1e084430ed101de01b80eb01b6168421a807708860f041f485e70b8215042c585a10b46163c23e849703fa05c46198d971c2d01de06d807701d600dc2c585a10b1e0fa45c8876901e6125c0b68c3280ef170c2d08395116a28fc051807701e630aa075c0db18de168401b83e907ce31ec63e83c119761034221807118ae01f40b140db8b82162c2d0858f182603ac5fe8497090603dc0fe8bfb0ed2036c2a040eb81d603c660385c30b42168c07b847d03fa2fec07890291f222fe413e8c0304d21abc01b40f78b421292075cc090b8216840b8816d0a8203ac5fd40f38b4203ae0fe847d0ed1036e0bb8c08819315dc04340c1850e341205fcc0707d231c203bc0370b4201cc537407198f6107c61040598b82442c205404388fa16843f1806e8083016474040378086010401b8069000602d436985170ada204c48585cf162200fc04e4041806e03ac064804101e601dc15a807104ae0c5419e8fd91f5a2ac203bc0430ae600dc05a86db0d62030405f898d12ea230c03b81d9000a380c4c540bf806e02d4369800301ee036c0328b010b9e002c01f82b5067a001405f81391645036e01b80b50dba0ad412b8e8b01b503de4808005062a241452e40f3818200dc0648997121e010c05a86d3000608342e78b15007e15cc1a1844308d9010601b804b008500de01b8d59008611fc079804081db0cf415a8257062a3f646f28ab0808300dc56182b501da2ca4599890d0dfa03040218b430a0612ac02085ad018503d62818040806f00dc07b8a7501822d0c2d880ed16520a9c07a8b13089a162432990a5121903de0218545018503d637e833d05ba010a079c33d008615b459f82cb05b606d46f78ea281db00143cf40eb80d2010a065cc1917c5031e1e6806b818201ac03940b785762062039c4b9018d01ae0358c9b00d60dac003851b06da111c065406b808e001c07685d50a363ebc2e9851d00e6110c03580b70f65001e07980e501d603d400180f70b72001a07bc44301b903ae07a80eb0b7216dc03480f7152624b40878ce481eb03d407bc0eb0942030207ac5b701ba2edc2b9844316ad03ce06e858b01e6225c2dc80ed13b903ce2dc86ab01db015405940eb81d62e5407680e5222903b607580c301ba011c5c285b9151a16dc5be800314562e542a288850ca63c4a075c5b90b6e01a443a40e9801e332447640e58b26) (q (ReplayFast.packedGroup 6 0x16601b84b901a100f62ba80b50da61a5432a8065001a0e9c4654027804e00ae0398036804f00c402a81450b7600fc84a8453038240dc0138d69005500c602a85bb000601ac01f8453007a00ae10b800e803f1cdc024401d894200da003c01d000e0014018401d803e00d400e805117b5007600e801f803e2bdc19c86910056001c02c89f8805700ac00f8af70672269c0008098805700ac0584099a01634da015c00314a62edc00f8af71ab22aa4153802b0092095c0038bf10b5e15a41f58f550a8617f2015c00701fa00c200fc0a1005625140538b95021e007c4ea837117b6049404c40a7803e02bc015c01f0886269a00fc01f012a02cc27b8b94803f007c0158257128a001c053804906e22fc45ed8e23024a240c0ce8aa9030a34c2059c02b000e2fc412b8945014e01246f1864101da0b24554402b805602c65db8bed0ade2da40378bdb00bf129c01b402b800e029c1b88bf10056388c0928c1d155200fc4fc402b80de1aaa00ec00300be294a003c02b0d5602c4003802b16d200743c38d5a803b00744d34007800e02c401580b30ba6087c290833d09fa01f2059c02b134d02c60158047134e1c34355402b8886000c529802b15ee2f6c4a2812501622e54087809913aa001c40e805d012902c627d800314a60254057402b86ae3fd4015900b000e1752018c0a715ee00c401a89a70d560b6c02dc24100b500c60538af70672269c35582570061029e5f880a706e22f6c09280b1068a0d1c55482b50006294c0598005003e269a059c9450132001421089d481630dc40928bdb06ee19b433586230caa1a546f58ea1176e000c1b88125128a294c0028b69134e008400f8b95189e346200fc945021e2e5400f8f2717b5007e4a2810f172a04141b881d9003e196c3588f77009202c45db85010a6d02c680f8020803f25140878b95020a3ddc4a2810f172a0dc400f86ab00420b6c3868bb7041e2fc45ef836e803f25140878b95021222ec40e80cf003d02be5ed894513aa269c80584fb15ee049401b8099020a1db42538bb68133257c3128d4e80bf22ec4a2810900be13dc04c8af703a6025432f89d4814f13c404a80bc80bf017c45d40a3800a012202ccbf11c46029c554805901461ab46f58e4519aa0d1457b8cf10153402c355405997e2029c554894508a62f6c40e89d5134e3aa448e8ee714a604147c18af70ae20ce402c8bec81472fc47118bdb103a00dc05184c11176007c15d8ea8814700dc19e80210a6e13040e79047117502860018a5281370dcc6834001800237ba04cc0011f9902560008f62812700041cc40818002386a03ec0010b8d015603480138026015400c8a6680ab004c0208013003200dc02a84ad1525015601b807d00aa12fc54f405580aa00dc009896d01021314435408181661fd4556877f022e35942bb815514f901f60098055006e006455585a50efe23b40598257095a2a4c01084531e4e13ec16d80fd08ae3dd454f804910ee03d202ac013006e006425c8a88802700dc02a80730886004a02ad00b0027046c040801300d200dc007820f023e024c25684b900aa01f45498cb1151101f66c38efa80ab046c040800f0dc601a402a803700fa359c5dc4093810200dc25f85828103004c03480370102024c007820f097e2bf454f4093810200dc805807281030d043aa8069006e1a44749407d89722e5a009c069023600dc00984bf095a12e40328a33144e110c0664013823600dc1a084c5097e004c348806480ef0a9c1a3865680a3130401b404980a2012419f4051809201440378076809301f404a80930092003c1078081170215cc5a240958002014449b85750ae6232444b89128127000c51e800300a215d42b9895900de284a03fc6550d6a408c16181050b0a03fc704407d88860142024c05109ee110c03e401f9b4600bc00f80250c9e094c0248fad012901f60008f630ded01de69d8bca80e334140d1405180a201dc5748aed096a034457580710aea25ec01f84a915bd01de03b860500ee2f1c03e8051178201c42ba80b513821b4c35a8257056a010c19e8de5066a3e3416d8bc30202083c2a280ff0ef101f6005807b897200da03bc023179601ec0118bcb00ee15d44e2807d00fe020e00e878680fb1fec0018a411272014403e8a9d0d3a3cac5d28035018a008203ec2b5007e0dbc5d24077970a414400089390006290408781d90ff601dc54e8f830ae601fc5ae8f6301ca017203bc315068a1962038c051003201a454c406f8002225a031cddd19be0f946ef40519ab2018c0288bcb00de2f1c06a803680df41442b98b5d05b201ea028c06300a201a454c893717020a9c041406380a2018c0348a9915fa083c805800e80c72f2c82883411be634ea028c003148201a451e4043808201442c9804300060274007820f016a1b4c34f86551eaa267c2c186f70526161c227895680a3000c02180510139015e17a8c7f16d50146028833d04ae397c05c811480a30004020800f016a0ad476f899f0b0601442cf844b090e1bda028c5990079010e000800f0042114c2dd84630536015c23b40419efa00640598041001e01a412680431525010600080b3003201a43bf806b0006014427d8f6300820ffc2ca904f0415014600c8069016601ac53e8513003a014202cc54b005e097415d80b7015e09ca020c54b005e) (ReplayFast.packedGroup 6 0x43547d986b7034a01f200fc341003e0c6c6f980450067095c006401f803e0b6c006401f80b600d200ac5730109004e019803a801f15b4000400d800215b400340018002003c03d84fb012a0032007c573000d000600a80a3001e007c26680010132014c02b801300b201ac0ec84b7006a02a402a849f0142013c2838345009a0dda054c01300b2003c60e801e8003003419e8001002900260048d70800f00240034035801200d2044c0090111005e0048016814f002405540a18012030a04fc00902850276004834a813700244d340998012237a049c0091bfd02360048a36810f00245a640858012287203fc00916ad01ee0048b6e80f30024567407580122d8a039c009123101c600488ce80d700244a54069801227ea031c00913d501860048a2a80b3002457d405780122e7202ac0091565014e0048be2809f00245df404b80122a32023c0091365010e00489ce808300244c1403d8012278201cc0090e9900c60048b72805700245d040298012297a013c00912e1009600489bc804700244b0401f80122fda00dc00911c100660048926802700240098b9d001a005403780ca802b00243554013801202a2008c0090aea001a007cf7d0012000c409894b1566003c5ce8367214a196c34b801117c6011c024846b0012001c1d9844316dd00460078533018d003e0068095001213ec355400d93ba00260098011004a003c02a800d088600246d18075013d002600980150012008c00687290f260764401401580220094007805500260c4c27d8023004e00541de83bf003203840b7809708ea165415c844307390066012801300aa0c4c1238025001e015400980270462007a00ac0150bce015418982df006d0056012800f002213ec00d85e300f20c0c00c4009802200940078055062600dc27d801b1b1633642f38d9d002a0c242f1823d1b42365468b8283001100560128d8b002a006c7428da11b2a030468b4013801a372c02a8037001a004c11d4025804a015400180110aae006c37183dd0486090401b82df088612ba012c055041e00dc0068025097e24ea012c0b50da61b743398025001a006c0088029021212fc2c188b3042e4012014c023097e02b2012c6550c46008c006801b00060b1c46e89f712ba2bc405680ef1a9d006e19e801100aa38b415a80370046006c00780210442086c0068025013a08ec04f883502b639d2012c0230022006c02a84f709e6010a00fc011006e003425687e51b45006e6e7801080330044012803700aa13ec001908d214211ec046859508b20c4c15c816b05bd004e193801180260034008807b1139004600884bd0b4a00a4006800301a2004c00f801b1faa00644918a8903a602d47b38e530da61b741a282a90c46195433983151fd60b1c1bc8b93030a15bc10c819a802301ac0068010802701ec00f806b001a2e5c3e8801300722b54015803d0b4a007c1308ded0dca3d9c2f28431035a00c201ec345062a01bc7334039803e3c34015401f801a01ec014801f00322a2200fc07b001a01ac5cb803900163ce41d7801f068a0ad4261889d0626201c6a24039801a01ec4d7857708862d22014c07b001a00a46ac8a8880530b5c02a40239ab2015200dc00d00f6189a006c573001a008c00d8029067a01a401f887f00962b1c2548ac880530dc40208029001a006c19e887f0046003400d837100422d645b28069056a16a42df86dd12363a2c12b80568063036401840298052008c006801b06e2008404e402986e2008c006801b004201a418a83450dca095479380290092357c5a74029856a36240298fa3001d00360348003005200342b680230ae600f45a54029805215b40068039102600f6076801a807302d4369820f0079003605a86d300961a5432a8023001a15cc01c89ef074e23ca01cc0230052083c05a86d3001a15cc2b6801b0dba00e401ecb7908d2408a01cc2b500ca204c4c388d4801b012c014820f0ada006c01180d1001a15cc05a86d30caa1b745078b4b05860a9412b8e8b122100a60078023803600dc19e8023000201ca011c01b00d200fc04e80690036185c6c4843f00c1007e05a86d11bd639546af801e8037012c011801b005202142b98069016a1b7433986d30c4615d44be88cb109a0ddc1bc82850006013c0848071204500c61438086805301a415a801b007216ec01887f5155a32c4014812301261b2408c8e9c8063006c37d803d081a006c3bb857500d202d436e86730da61954311906d00b20344424895503a60b1c018837680b3173c6b7403d803615d446384bd106100e62ba801b20d500c604d83788037006c007844300f600c4068800300d202d436e8673056a15d401e88c71c8212a41a28d0d135500c6034801b001e085c221857504da00da00dc5750072000c1078069016a1b4c2b9801b00fe110c4a9401b8036000c1078069016a1b4c0f390231fae010a00dc06900061b8c0188217006e0f7400d8313008200142938059048608e40318141088a2f441164059809226fc281904c8073000c03480b50db61ac403d806b0aea26d41d780050092110c01e80391c0500c676f8037088615d425f825e804f015401380b50da237ac18982b5100e0d140188e5509fe42540f586dd0ce6073c1bb8058806301541898031004e0ad4403834500ea07ac05a86dd0ce6073c1bb879d080a))) (q (q (ReplayFast.packedGroup 4 0x6e04d801f004100562798048802700b4009400d8062008c00a806f00d20034002802900ca00ac00d890300c6002418a40318076008e0088022802b0054003402b89fe140c282804908b6023200cc07103b20102002c0330032001404d4019803200cc04d8223006600aa00cc00d0032175403685930b8a15946f88030806700340728faf003202543c3805d00cd00c62ca847301b900ae003857500710066003800f001601bc3a8800b8886026a004c00d001201140418009067a37cc00480450076002c15a803f000e15cc03c8075006201fc1b78072801700cc01d905d067a397a004c003001201141a2803b000e15cc043808500f2022432c80728013000c0038037000a01240228345007615b400080a10a8a00ac00582db041e154c35c869709660024235400b8076002c068801900c207641bb866d1eae2de2015c3450762154400580d1003201840ec83770cae19ac1538deb0096355c1b2802a801300240324045867a01bc01984471cbd00ee01d806f0076011485d853f0101011601d83411f6611042238e5f052a1ed473783410076111c72f8441008a007c08d8f0d048a00d40938538808b31243da8fa6807700ec00f8b90807700ec18d90d5075206fc1a09117003e3ecc03e81a50e2e175c02284fd0e0e1da201dc341222e) (ReplayFast.packedGroup 3 0x2f445568581000e15b42b38000800b004c10780070046001400180150aea00340208027007a010c00c8076802b000c00986e320160ce408f801f104e005401582e6802f014404f4013800600b400d84fb000e008c0028443002600d40f88091014e362c03e833d002e15d40068093013a010c2fb803c802710fc2218005002613ec003886d082a15b40008f15005e321c0148d78805f21b404b845309f632f4754825d0c7100b6805801a805700bc15d82030402071487440298116023c05d8ec68047000c01184fb007e026a011c76d004632c405290950a2a421a011c011007e010c66c80510069007e2298cbd197d)) (q (ReplayFast.packedGroup 2 0xc00085750049000e00180050135000e00484f9012a001c2ba8047000600740124009800e15d41bd8005800e003c0048cf08007002c000801106f50006000803b000a00d40018001002e0082002c0130002086c19e8fb11b46006a001cf270003004c00287f50002000c0f240018026001427b89811962) (ReplayFast.packedGroup 0 0x50136001422180070002004402f80428003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24907 : (runProg 6 (evenMask 217) (s24907,get4 s24907 0) p24907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h84 h93 h104 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24907 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4650 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z5353 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,Z5970,Z1914,Z1914⟩,Z3385⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4842 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5460,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2194 44),(R (R Z6566 u28 28) u119 119),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3644⟩,⟨⟨(R u65 Z431 65),(R (R Z4991 u78 78) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,(R Z5656 u100 100),Z1390,Z1390⟩,⟨Z2402,Z6894,Z2402,Z2402⟩,Z4014⟩,⟨⟨(R Z597 u108 108),Z5243,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1644,(R Z5762 u114 114),Z1644,Z1644⟩,⟨Z2851,(R Z7332 u88 88),Z2851,Z2851⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4695 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),Z5373,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1965 104),(R Z6062 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3451⟩,⟨⟨(R Z294 u78 78),(R Z4866 u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5490,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u44 Z2244 44),Z6724,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3737⟩,⟨⟨Z486,(R Z5014 u78 78),Z486,Z486⟩,⟨(R u93 Z1475 93),(R Z5679 u100 100),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2439,(R Z6961 u28 28),Z2439,Z2439⟩,(R Z4084 u78 78)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5262 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5788 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7452 u28 28) u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4768,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5395 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6234,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3517⟩,⟨⟨(R u71 Z328 71),(R Z4924 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1296,(R Z5594 u100 100),Z1296,Z1296⟩,⟨(R u44 Z2260 44),Z6764,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3823⟩,⟨⟨Z525,(R (R Z5040 u78 78) u124 124),Z525,Z525⟩,⟨(R u126 Z1541 126),(R Z5704 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7061,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,(R Z4231 u114 114)⟩,⟨⟨(R u71 Z740 71),Z5285,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5817 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z3205 126),(R Z7591 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4535 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5432,Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R Z6406 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3577⟩,⟨⟨(R u71 Z365 71),(R (R Z4950 u78 78) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1362 u28 28),Z5618,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2334,Z6849,Z2334,Z2334⟩,Z3868⟩,⟨⟨Z557,(R Z5206 u124 124),Z557,Z557⟩,⟨(R u93 Z1590 93),Z5734,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2745 u61 61),(R Z7217 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4286⟩,⟨⟨Z783,(R Z5312 u124 124),Z783,Z783⟩,⟨(R Z1817 u115 115),(R (R Z5845 u115 115) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z3325,Z7769,Z3325,Z3325⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4658,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z5359 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1922,(R Z5990 u28 28),Z1922,Z1922⟩,Z3412⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4848 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5467 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2226,Z6606,Z2226,Z2226⟩,Z3651⟩,⟨⟨Z452,(R (R (R Z4996 u78 78) u100 100) u114 114),Z452,Z452⟩,⟨Z1421,(R Z5662 u100 100),Z1421,Z1421⟩,⟨Z2417,Z6910,Z2417,Z2417⟩,(R Z4042 u124 124)⟩,⟨⟨Z621,(R Z5249 u100 100),Z621,Z621⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5768 u114 114),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7370,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4427⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4715 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),Z5378,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1992 7),(R Z6098 u119 119),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3458⟩,⟨⟨(R Z298 u78 78),Z4872,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1244 57),(R (R Z5497 u114 114) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 Z2248 44),(R Z6738 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3754⟩,⟨⟨Z490,(R Z5020 u78 78),Z490,Z490⟩,⟨(R u93 Z1481 93),(R (R Z5685 u100 100) u124 124),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2449,Z6975,Z2449,Z2449⟩,(R (R Z4100 u78 78) u114 114)⟩,⟨⟨(R u7 Z710 7),Z5267,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5796 u114 114),Z1712,Z1712⟩,⟨(R u57 Z3021 57),(R Z7491 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4489 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u29 29),Z5399,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6314,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3525⟩,⟨⟨(R u71 Z332 71),(R Z4929 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1326,Z5601,Z1326,Z1326⟩,⟨(R u44 Z2266 44),Z6785,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3833⟩,⟨⟨Z538,(R (R (R Z5049 u78 78) u115 115) u124 124),Z538,Z538⟩,⟨Z1562,(R Z5711 u114 114),Z1562,Z1562⟩,⟨(R u121 Z2550 121),(R Z7097 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4246 u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z5292 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5822,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z3211,Z7612,Z3211,Z3211⟩,Z4559⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4804,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5442,Z1088,Z1088⟩,⟨(R u44 Z2151 44),Z6422,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3613⟩,⟨⟨(R u1 Z389 1),(R Z4958 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,Z5625,Z1369,Z1369⟩,⟨(R Z2344 u125 125),Z6866,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3882⟩,⟨⟨Z573,Z5212,Z573,Z573⟩,⟨(R u93 Z1595 93),(R (R Z5741 u114 114) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z7250 u28 28),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,(R Z4290 u114 114)⟩,⟨⟨Z801,Z5323,Z801,Z801⟩,⟨(R u44 Z1833 44),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z3351,(R Z4603 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4668 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z5364,Z873,Z873⟩,⟨(R u54 Z1934 54),Z6006,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3422⟩,⟨⟨Z247,Z4855,Z247,Z247⟩,⟨(R u7 Z1149 7),Z5474,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2234,(R Z6650 u119 119),Z2234,Z2234⟩,Z3668⟩,⟨⟨Z462,(R Z5002 u78 78),Z462,Z462⟩,⟨Z1426,(R Z5668 u100 100),Z1426,Z1426⟩,⟨Z2430,Z6925,Z2430,Z2430⟩,(R Z4058 u78 78)⟩,⟨⟨(R Z647 u78 78),(R (R Z5253 u100 100) u115 115),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1666 1),Z5773,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2953 121),Z7416,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4734 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),Z5383,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1997 7),Z6134,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3472⟩,⟨⟨(R u71 Z318 71),Z4882,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),(R Z5502 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2252 44),(R Z6747 u119 119),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3762⟩,⟨⟨Z499,(R Z5025 u78 78),Z499,Z499⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5689 u100 100),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2453,Z7002,Z2453,Z2453⟩,(R (R Z4116 u78 78) u124 124)⟩,⟨⟨(R u7 Z719 7),Z5273,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z5801,Z1726,Z1726⟩,⟨(R u57 Z3031 57),(R Z7515 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4495 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4782 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,(R Z5404 u114 114),Z1053,Z1053⟩,⟨(R u57 Z2097 57),(R Z6346 u119 119),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3550⟩,⟨⟨(R u7 Z336 7),(R Z4937 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1338,Z5609,Z1338,Z1338⟩,⟨(R (R Z2316 u46 46) u61 61),Z6810,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3858⟩,⟨⟨Z545,(R Z5196 u100 100),Z545,Z545⟩,⟨(R u93 Z1580 93),(R Z5719 u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u54 Z2579 54),(R Z7130 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z4266 u100 100)⟩,⟨⟨Z761,Z5297,Z761,Z761⟩,⟨Z1787,(R Z5831 u115 115),Z1787,Z1787⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7698 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4565 u114 114)⟩⟩,⟨⟨⟨Z163,Z4830,Z163,Z163⟩,⟨Z1107,(R (R Z5448 u100 100) u114 114),Z1107,Z1107⟩,⟨Z2180,(R Z6502 u88 88),Z2180,Z2180⟩,Z3618⟩,⟨⟨(R u65 Z415 65),(R Z4965 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5634,Z1375,Z1375⟩,⟨(R u126 Z2377 126),Z6886,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3931⟩,⟨⟨Z578,(R Z5220 u124 124),Z578,Z578⟩,⟨Z1606,Z5749,Z1606,Z1606⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7275,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4306 u124 124)⟩,⟨⟨(R Z807 u78 78),Z5342,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1894,(R (R Z5862 u114 114) u124 124),Z1894,Z1894⟩,Z3357,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4686 u114 114) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R Z5368 u115 115),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1954 104),Z6034,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3428⟩,⟨⟨Z270,Z4860,Z270,Z270⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5482 u114 114),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R Z2239 u108 108),Z6715,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3725⟩,⟨⟨Z476,(R (R Z5010 u78 78) u124 124),Z476,Z476⟩,⟨(R u84 Z1434 84),(R (R Z5674 u100 100) u114 114),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2434,Z6939,Z2434,Z2434⟩,(R Z4071 u78 78)⟩,⟨⟨Z663,Z5258,Z663,Z663⟩,⟨(R u65 Z1694 65),(R (R Z5781 u115 115) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2961 121),(R Z7444 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4743 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5389,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2016 71),(R Z6166 u119 119),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3501⟩,⟨⟨(R u71 Z322 71),(R Z4890 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5588 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2256 44),Z6756,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3782⟩,⟨⟨Z518,(R (R Z5034 u78 78) u124 124),Z518,Z518⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u104 Z2482 104),Z7038,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z4209⟩,⟨⟨(R u7 Z725 7),(R Z5279 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,(R Z5806 u114 114),Z1736,Z1736⟩,⟨(R u121 Z3057 121),(R Z7581 u88 88),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4515⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4788,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1060 93),(R Z5411 u115 115),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2119 121),Z6370,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3568⟩,⟨⟨(R u7 Z342 7),(R Z4944 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1352,Z5613,Z1352,Z1352⟩,⟨(R Z2321 u61 61),(R Z6832 u88 88),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3862⟩,⟨⟨(R u44 Z550 44),Z5200,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1584,Z5724,Z1584,Z1584⟩,⟨(R Z2637 u52 52),Z7181,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4276⟩,⟨⟨Z774,(R (R Z5305 u115 115) u124 124),Z774,Z774⟩,⟨(R Z1813 u100 100),(R Z5839 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7734 u28 28),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,Z4574⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4836 u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5456,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2187,(R Z6534 u28 28),Z2187,Z2187⟩,Z3633⟩,⟨⟨(R u65 Z424 65),(R Z4984 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z5645 u115 115) u124 124),Z1384,Z1384⟩,⟨(R u126 Z2388 126),(R Z6890 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3988⟩,⟨⟨Z593,Z5237,Z593,Z593⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5756 u115 115),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2836,Z7304,Z2836,Z2836⟩,Z4334⟩,⟨⟨(R u1 Z814 1),Z5348,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1902,Z5954,Z1902,Z1902⟩,Z3375,(R Z4643 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4652 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z5354 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,Z5974,Z1919,Z1919⟩,Z3386⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4843 u100 100) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5463,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2196 44),Z6570,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3645⟩,⟨⟨Z436,(R (R Z4992 u78 78) u100 100),Z436,Z436⟩,⟨Z1391,(R (R Z5657 u100 100) u114 114),Z1391,Z1391⟩,⟨Z2404,Z6895,Z2404,Z2404⟩,Z4022⟩,⟨⟨(R Z598 u108 108),(R Z5245 u124 124),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5764,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u57 Z2941 57),(R Z7333 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4363 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4703 u115 115) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),Z5374,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1975 u118 118),Z6066,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3452⟩,⟨⟨(R Z295 u78 78),Z4868,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5492 u124 124),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u44 Z2245 44),Z6731,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3739⟩,⟨⟨(R Z487 u78 78),(R (R Z5015 u78 78) u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u93 Z1476 93),(R Z5680 u100 100),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2444,Z6964,Z2444,Z2444⟩,(R Z4091 u78 78)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5263 u115 115),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5791 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7454,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4771,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5396,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6294,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3519⟩,⟨⟨(R u71 Z329 71),(R (R Z4925 u78 78) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5596 u100 100) u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2261 44),Z6767,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3824⟩,⟨⟨Z526,(R (R Z5043 u78 78) u114 114),Z526,Z526⟩,⟨(R u126 Z1544 126),(R (R Z5707 u100 100) u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,(R Z7072 u28 28),Z2507,Z2507⟩,(R Z4232 u114 114)⟩,⟨⟨(R u71 Z742 71),(R Z5286 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),(R Z5818 u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z3206 126),(R Z7594 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4539⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4793 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5435,Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R Z6410 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3579⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4951 u78 78),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1363 u28 28),(R Z5619 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,Z6856,Z2336,Z2336⟩,Z3875⟩,⟨⟨(R u44 Z559 44),Z5207,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u93 Z1591 93),(R Z5736 u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2764,(R Z7241 u88 88),Z2764,Z2764⟩,Z4287⟩,⟨⟨Z790,Z5314,Z790,Z790⟩,⟨(R u44 Z1820 44),(R Z5848 u124 124),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z3326,Z7797,Z3326,Z3326⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4659,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z5361 u100 100) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,Z5994,Z1923,Z1923⟩,Z3413⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4849,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z5469,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2228,(R Z6626 u119 119),Z2228,Z2228⟩,Z3661⟩,⟨⟨Z453,(R (R Z4998 u78 78) u100 100),Z453,Z453⟩,⟨(R u84 Z1422 84),(R Z5663 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2423,Z6919,Z2423,Z2423⟩,(R Z4043 u124 124)⟩,⟨⟨(R Z625 u29 29),(R Z5250 u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z5769 u115 115),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u121 Z2949 121),(R Z7401 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4431⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R Z5380 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1993 7),Z6114,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3469⟩,⟨⟨(R u7 Z304 7),(R Z4874 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1245 57),(R Z5498 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2249 44),Z6740,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3756⟩,⟨⟨(R Z491 u78 78),(R Z5022 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u93 Z1487 93),(R Z5686 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2450,(R Z6985 u88 88),Z2450,Z2450⟩,(R (R Z4103 u78 78) u115 115)⟩,⟨⟨(R u7 Z713 7),Z5268,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1714,(R Z5797 u115 115),Z1714,Z1714⟩,⟨(R u57 Z3022 57),Z7494,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4775,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5401 u124 124),Z1046,Z1046⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,Z3545⟩,⟨⟨(R u71 Z333 71),(R Z4930 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1331,(R Z5602 u114 114),Z1331,Z1331⟩,⟨(R u44 Z2267 44),Z6786,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3835⟩,⟨⟨Z540,(R (R Z5052 u78 78) u124 124),Z540,Z540⟩,⟨(R Z1574 u29 29),Z5713,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2551 121),Z7100,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4247 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5293 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R Z5826 u114 114) u124 124),Z1765,Z1765⟩,⟨Z3231,(R Z7617 u119 119),Z3231,Z3231⟩,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4807 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 Z1089 54),(R Z5444 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6426,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3614⟩,⟨⟨(R u1 Z392 1),(R Z4959 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,(R Z5626 u114 114),Z1370,Z1370⟩,⟨(R Z2345 u125 125),(R Z6868 u119 119),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3883⟩,⟨⟨Z574,Z5215,Z574,Z574⟩,⟨Z1597,(R Z5742 u114 114),Z1597,Z1597⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7254 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4291 u114 114)⟩,⟨⟨Z803,(R Z5325 u124 124),Z803,Z803⟩,⟨Z1871,(R (R Z5856 u114 114) u115 115),Z1871,Z1871⟩,Z3352,Z4606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z881,Z5365,Z881,Z881⟩,⟨(R u54 Z1943 54),Z6018,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3424⟩,⟨⟨Z267,(R Z4857 u124 124),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5475 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2236 u108 108),(R Z6670 u119 119),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3670⟩,⟨⟨Z464,(R Z5004 u78 78),Z464,Z464⟩,⟨(R u84 Z1428 84),(R (R Z5670 u100 100) u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2431,Z6926,Z2431,Z2431⟩,(R Z4059 u78 78)⟩,⟨⟨Z653,(R Z5254 u100 100),Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5775 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2955 121),Z7427,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4735 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z948 84),(R Z5384 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6138,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3491⟩,⟨⟨(R u71 Z319 71),(R Z4883 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),(R Z5504 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2253 44),Z6748,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3763⟩,⟨⟨Z503,(R (R Z5027 u78 78) u124 124),Z503,Z503⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5691 u100 100) u124 124),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2454,Z7009,Z2454,Z2454⟩,Z4191⟩,⟨⟨(R u7 Z720 7),(R Z5275 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R (R Z5802 u114 114) u115 115),Z1729,Z1729⟩,⟨(R u57 Z3032 57),Z7532,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1054 93),(R (R Z5406 u114 114) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2112 121),Z6350,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3563⟩,⟨⟨(R u7 Z337 7),(R (R Z4940 u78 78) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1339,Z5610,Z1339,Z1339⟩,⟨(R (R Z2318 u46 46) u61 61),Z6811,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3859⟩,⟨⟨Z546,Z5197,Z546,Z546⟩,⟨(R u93 Z1581 93),(R Z5720 u115 115),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7145,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4271⟩,⟨⟨Z770,(R Z5299 u114 114),Z770,Z770⟩,⟨Z1788,(R Z5833 u124 124),Z1788,Z1788⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7705 u88 88),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4831,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5450 u100 100),Z1108,Z1108⟩,⟨(R Z2183 u108 108),(R Z6506 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3619⟩,⟨⟨(R u65 Z418 65),(R Z4980 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z5636 u124 124),Z1376,Z1376⟩,⟨(R u126 Z2380 126),Z6887,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R Z3974 u78 78)⟩,⟨⟨Z580,Z5221,Z580,Z580⟩,⟨Z1614,(R Z5752 u124 124),Z1614,Z1614⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7295,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4307 u124 124)⟩,⟨⟨(R Z808 u78 78),Z5344,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1897,(R (R Z5864 u115 115) u124 124),Z1897,Z1897⟩,Z3359,(R Z4627 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4687 u114 114) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),Z5369,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1957,Z6038,Z1957,Z1957⟩,Z3441⟩,⟨⟨Z285,Z4861,Z285,Z285⟩,⟨(R Z1203 u20 20),(R Z5483 u115 115),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2240 u108 108),Z6716,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3729⟩,⟨⟨Z480,(R Z5011 u78 78),Z480,Z480⟩,⟨(R u84 Z1437 84),(R (R Z5675 u100 100) u115 115),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2435,Z6943,Z2435,Z2435⟩,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨(R Z673 u30 30),Z5259,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1695 65),(R Z5782 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2962 121),(R Z7445 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4745 u78 78) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5390,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2018 71),(R Z6194 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3503⟩,⟨⟨(R u71 Z324 71),(R (R Z4892 u114 114) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5589 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u44 Z2257 44),Z6757,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3784⟩,⟨⟨Z519,(R (R Z5036 u78 78) u114 114),Z519,Z519⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5697 u100 100) u114 114),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2484,(R Z7043 u28 28),Z2484,Z2484⟩,Z4211⟩,⟨⟨(R u71 Z733 71),Z5281,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1737,(R (R Z5809 u115 115) u124 124),Z1737,Z1737⟩,⟨(R u121 Z3060 121),(R Z7588 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1064 93),(R Z5413 u124 124),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2121 121),Z6374,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3569⟩,⟨⟨(R u71 Z361 71),(R Z4945 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,(R Z5615 u124 124),Z1355,Z1355⟩,⟨Z2325,(R Z6840 u28 28),Z2325,Z2325⟩,Z3863⟩,⟨⟨Z551,Z5201,Z551,Z551⟩,⟨Z1586,(R Z5726 u114 114),Z1586,Z1586⟩,⟨Z2719,(R Z7192 u28 28),Z2719,Z2719⟩,Z4278⟩,⟨⟨Z777,(R Z5306 u115 115),Z777,Z777⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5841 u114 114) u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z3317,(R Z7741 u28 28),Z3317,Z3317⟩,Z4575⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4838 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1127 u118 118),Z5457,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2188 u108 108),(R Z6538 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3635⟩,⟨⟨(R u65 Z427 65),(R (R Z4985 u78 78) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R Z5648 u124 124),Z1386,Z1386⟩,⟨(R u126 Z2391 126),(R Z6891 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z4002 u100 100)⟩,⟨⟨(R Z594 u108 108),Z5239,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1633,Z5757,Z1633,Z1633⟩,⟨Z2842,Z7313,Z2842,Z2842⟩,Z4342⟩,⟨⟨(R u1 Z817 1),(R Z5350 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1903,Z5958,Z1903,Z1903⟩,Z3378,(R Z4644 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4654 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z5356 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1920,Z5978,Z1920,Z1920⟩,Z3388⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4845 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5465,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2198 44),Z6574,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3647⟩,⟨⟨Z440,(R (R Z4994 u78 78) u100 100),Z440,Z440⟩,⟨Z1392,(R Z5659 u100 100),Z1392,Z1392⟩,⟨Z2407,Z6898,Z2407,Z2407⟩,(R Z4026 u114 114)⟩,⟨⟨Z599,(R Z5247 u100 100),Z599,Z599⟩,⟨(R Z1655 u128 128),(R Z5766 u124 124),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2946 57),Z7337,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4704 u115 115) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u114 114),Z5375,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1977,Z6074,Z1977,Z1977⟩,Z3454⟩,⟨⟨Z296,Z4869,Z296,Z296⟩,⟨Z1235,Z5493,Z1235,Z1235⟩,⟨(R u44 Z2246 44),Z6733,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3741⟩,⟨⟨(R Z488 u78 78),(R Z5017 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u93 Z1478 93),(R (R Z5681 u100 100) u114 114),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2446,Z6965,Z2446,Z2446⟩,(R (R Z4098 u78 78) u114 114)⟩,⟨⟨Z705,Z5264,Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5794 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3019 57),Z7461,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4480 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4772 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5397 u114 114),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6298,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3521⟩,⟨⟨(R u71 Z330 71),(R Z4926 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5598,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2262 44),Z6772,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3825⟩,⟨⟨Z529,(R (R (R Z5045 u78 78) u114 114) u124 124),Z529,Z529⟩,⟨Z1553,Z5709,Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7075,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4235 u115 115)⟩,⟨⟨(R u71 Z745 71),(R Z5290 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5819,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u126 Z3209 126),(R (R Z7596 u28 28) u119 119),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4797 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5436,Z1079,Z1079⟩,⟨Z2131,Z6414,Z2131,Z2131⟩,Z3606⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4955 u78 78),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1364 u28 28),Z5621,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,Z6860,Z2339,Z2339⟩,Z3880⟩,⟨⟨(R u44 Z561 44),(R Z5210 u100 100),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u93 Z1592 93),Z5737,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7248 u28 28),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,Z4288⟩,⟨⟨Z791,Z5316,Z791,Z791⟩,⟨Z1822,Z5849,Z1822,Z1822⟩,⟨Z3333,Z7800,Z3333,Z3333⟩,(R Z4600 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4666 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z5362 u100 100),Z859,Z859⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,Z3415⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4850,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5471 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2232,Z6630,Z2232,Z2232⟩,Z3663⟩,⟨⟨Z456,(R (R (R Z5000 u78 78) u100 100) u124 124),Z456,Z456⟩,⟨Z1423,(R Z5665 u100 100),Z1423,Z1423⟩,⟨Z2427,Z6920,Z2427,Z2427⟩,Z4046⟩,⟨⟨(R u93 Z641 93),(R Z5251 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1659,Z5770,Z1659,Z1659⟩,⟨(R u121 Z2951 121),Z7404,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4730 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),Z5381,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1995 7),Z6118,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3470⟩,⟨⟨(R u7 Z306 7),Z4876,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1265 121),(R Z5499 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2250 44),Z6741,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3758⟩,⟨⟨(R Z492 u78 78),(R (R Z5023 u78 78) u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u93 Z1490 93),(R (R Z5687 u100 100) u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2451,(R Z6993 u28 28),Z2451,Z2451⟩,(R Z4106 u78 78)⟩,⟨⟨(R u7 Z714 7),Z5270,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z5798,Z1723,Z1723⟩,⟨(R u57 Z3029 57),Z7505,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4777,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u29 29),Z5402,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2089 57),Z6322,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3546⟩,⟨⟨Z334,(R (R Z4931 u78 78) u114 114),Z334,Z334⟩,⟨Z1336,Z5604,Z1336,Z1336⟩,⟨Z2295,Z6799,Z2295,Z2295⟩,Z3837⟩,⟨⟨Z541,Z5193,Z541,Z541⟩,⟨(R Z1577 u29 29),(R Z5715 u124 124),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7112,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u71 Z751 71),Z5294,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,(R Z5827 u114 114),Z1771,Z1771⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7636 u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u54 Z1092 54),(R Z5445 u100 100),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2169,(R Z6454 u28 28),Z2169,Z2169⟩,Z3615⟩,⟨⟨(R u1 Z398 1),(R (R Z4960 u78 78) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R Z5630 u124 124),Z1372,Z1372⟩,⟨(R Z2346 u125 125),Z6884,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3885⟩,⟨⟨Z575,(R Z5216 u114 114),Z575,Z575⟩,⟨Z1598,(R (R Z5745 u115 115) u124 124),Z1598,Z1598⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7258,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4295 u115 115)⟩,⟨⟨(R Z805 u78 78),Z5326,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1879,(R (R Z5858 u114 114) u124 124),Z1879,Z1879⟩,Z3353,(R Z4614 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4675 u114 114) u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z5366,Z882,Z882⟩,⟨(R u104 Z1951 104),(R Z6026 u119 119),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3425⟩,⟨⟨Z268,Z4858,Z268,Z268⟩,⟨(R u71 Z1169 71),Z5477,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2237 u108 108),Z6713,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3708⟩,⟨⟨Z469,(R (R Z5006 u78 78) u114 114),Z469,Z469⟩,⟨(R u84 Z1431 84),(R Z5671 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2432,(R Z6931 u119 119),Z2432,Z2432⟩,(R Z4060 u78 78)⟩,⟨⟨Z654,(R (R Z5256 u100 100) u124 124),Z654,Z654⟩,⟨(R u65 Z1689 65),(R (R Z5777 u114 114) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2956 121),(R (R Z7434 u28 28) u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4451 u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4739 u78 78) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u115 115),(R Z5385 u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6142,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3498⟩,⟨⟨(R u71 Z320 71),Z4885,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5505,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u44 Z2254 44),Z6749,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3776⟩,⟨⟨Z514,(R Z5029 u78 78),Z514,Z514⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5692 u100 100),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u44 Z2461 44),Z7016,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z4203⟩,⟨⟨(R u7 Z722 7),Z5276,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R Z5803 u114 114),Z1734,Z1734⟩,⟨(R u57 Z3033 57),(R Z7568 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4786,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,(R Z5407 u114 114),Z1056,Z1056⟩,⟨(R u121 Z2115 121),(R Z6358 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3564⟩,⟨⟨(R u7 Z339 7),(R Z4941 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1340,(R Z5611 u114 114),Z1340,Z1340⟩,⟨(R (R Z2319 u46 46) u61 61),Z6822,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3860⟩,⟨⟨Z547,Z5198,Z547,Z547⟩,⟨(R u93 Z1582 93),Z5721,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2632,Z7155,Z2632,Z2632⟩,Z4274⟩,⟨⟨Z771,(R (R Z5301 u114 114) u124 124),Z771,Z771⟩,⟨Z1789,(R Z5837 u124 124),Z1789,Z1789⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7712 u88 88),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4832 u114 114),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1119,(R (R Z5452 u100 100) u124 124),Z1119,Z1119⟩,⟨(R Z2185 u108 108),(R Z6510 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3620⟩,⟨⟨(R u65 Z421 65),(R Z4981 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R Z5639 u114 114),Z1377,Z1377⟩,⟨(R u126 Z2382 126),Z6888,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R Z3976 u78 78)⟩,⟨⟨Z583,(R Z5235 u100 100),Z583,Z583⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5754,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7297 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4308 u124 124)⟩,⟨⟨(R Z810 u78 78),Z5345,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1899,(R (R Z5868 u115 115) u124 124),Z1899,Z1899⟩,Z3372,(R Z4631 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4688 u114 114) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z5371 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1961 104),Z6042,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3443⟩,⟨⟨Z289,(R Z4862 u114 114),Z289,Z289⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5486 u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2241,(R Z6721 u28 28),Z2241,Z2241⟩,Z3733⟩,⟨⟨Z481,(R Z5012 u78 78),Z481,Z481⟩,⟨(R Z1443 u124 124),(R Z5676 u100 100),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2437,Z6947,Z2437,Z2437⟩,(R Z4079 u78 78)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5260,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5784 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2963 121),(R Z7446 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4468⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4747 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5391 u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2021 71),Z6202,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3505⟩,⟨⟨(R u71 Z326 71),(R Z4899 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5591 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u44 Z2258 44),Z6758,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3789⟩,⟨⟨Z522,(R (R Z5037 u78 78) u115 115),Z522,Z522⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5701 u100 100) u115 115),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u104 Z2489 104),Z7046,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4215⟩,⟨⟨(R u71 Z736 71),(R Z5283 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,(R Z5810 u115 115),Z1743,Z1743⟩,⟨(R (R Z3069 u115 115) u124 124),(R Z7589 u28 28),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩,Z4527⟩⟩,⟨⟨⟨Z88,Z4790,Z88,Z88⟩,⟨(R u93 Z1067 93),Z5414,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2123 121),Z6378,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3572⟩,⟨⟨(R u71 Z362 71),(R (R Z4946 u78 78) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z5616,Z1358,Z1358⟩,⟨Z2330,(R Z6841 u28 28),Z2330,Z2330⟩,Z3864⟩,⟨⟨(R u44 Z553 44),(R Z5202 u114 114),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1588,(R Z5730 u124 124),Z1588,Z1588⟩,⟨(R u54 Z2722 54),Z7195,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4283⟩,⟨⟨Z779,(R Z5308 u124 124),Z779,Z779⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5842 u114 114),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z3318,(R Z7745 u28 28),Z3318,Z3318⟩,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4839 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5458 u114 114),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2189,(R Z6542 u28 28),Z2189,Z2189⟩,Z3639⟩,⟨⟨(R u65 Z428 65),(R Z4987 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R Z5653 u100 100),Z1388,Z1388⟩,⟨(R Z2396 u78 78),Z6892,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z4010⟩,⟨⟨(R Z595 u108 108),Z5240,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1635,(R Z5759 u124 124),Z1635,Z1635⟩,⟨Z2843,Z7320,Z2843,Z2843⟩,(R Z4347 u114 114)⟩,⟨⟨(R u1 Z823 1),Z5351,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1905,Z5962,Z1905,Z1905⟩,Z3382,Z4648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4655 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5357 u100 100) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1921,(R Z5986 u88 88),Z1921,Z1921⟩,Z3390⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4847 u100 100) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5466,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,Z3649⟩,⟨⟨Z446,(R (R Z4995 u78 78) u100 100),Z446,Z446⟩,⟨Z1393,(R (R Z5661 u100 100) u124 124),Z1393,Z1393⟩,⟨Z2413,(R Z6900 u119 119),Z2413,Z2413⟩,(R Z4030 u115 115)⟩,⟨⟨(R Z620 u29 29),(R Z5248 u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5767,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u57 Z2947 57),(R Z7346 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4707 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z5376 u114 114),Z917,Z917⟩,⟨(R u7 Z1990 7),Z6078,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3456⟩,⟨⟨(R Z297 u78 78),(R Z4870 u114 114),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5495 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2247 44),Z6735,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3752⟩,⟨⟨(R Z489 u78 78),(R (R Z5019 u78 78) u124 124),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u93 Z1479 93),(R (R Z5682 u100 100) u115 115),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2448,(R Z6972 u28 28),Z2448,Z2448⟩,(R (R Z4099 u78 78) u114 114)⟩,⟨⟨(R u7 Z707 7),(R Z5266 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,Z5795,Z1706,Z1706⟩,⟨(R u57 Z3020 57),Z7468,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5398 u115 115),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6302,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3524⟩,⟨⟨(R u71 Z331 71),(R Z4927 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5599,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2264 44),(R Z6783 u28 28),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3830⟩,⟨⟨Z535,(R (R Z5046 u78 78) u114 114),Z535,Z535⟩,⟨Z1560,Z5710,Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z7079,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4239⟩,⟨⟨(R u71 Z746 71),Z5291,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5821 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7605,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,Z4554⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4798,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5437 u114 114),Z1082,Z1082⟩,⟨Z2136,Z6418,Z2136,Z2136⟩,Z3611⟩,⟨⟨Z387,(R Z4956 u78 78),Z387,Z387⟩,⟨(R Z1366 u28 28),(R Z5623 u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2342 u125 125),(R Z6862 u119 119),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3881⟩,⟨⟨(R u44 Z564 44),Z5211,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u93 Z1594 93),(R Z5739 u114 114),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7249 u28 28),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,(R Z4289 u114 114)⟩,⟨⟨Z794,Z5320,Z794,Z794⟩,⟨(R u44 Z1827 44),(R Z5852 u124 124),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z3339,(R Z7802 u119 119),Z3339,Z3339⟩,(R Z4602 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4667 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z5363,Z864,Z864⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,Z3418⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4853 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5472,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2233,Z6642,Z2233,Z2233⟩,Z3665⟩,⟨⟨Z459,(R (R Z5001 u78 78) u100 100),Z459,Z459⟩,⟨(R u84 Z1425 84),(R (R Z5666 u100 100) u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2428,(R Z6922 u28 28),Z2428,Z2428⟩,(R Z4055 u78 78)⟩,⟨⟨(R u93 Z644 93),(R (R Z5252 u100 100) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1663 1),(R Z5772 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2952 121),(R Z7413 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4439⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4731 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5382,Z943,Z943⟩,⟨(R u7 Z1996 7),(R Z6130 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3471⟩,⟨⟨(R u7 Z317 7),(R Z4881 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5501 u115 115) u124 124),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u44 Z2251 44),Z6745,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3759⟩,⟨⟨Z493,(R (R Z5024 u78 78) u115 115),Z493,Z493⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5688 u100 100) u115 115),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2452,(R Z6994 u28 28),Z2452,Z2452⟩,(R (R Z4115 u78 78) u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z5271 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z5800 u124 124),Z1724,Z1724⟩,⟨(R u57 Z3030 57),Z7506,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4494 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4778 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1051 93),(R (R Z5403 u114 114) u115 115),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2095 57),Z6326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3548⟩,⟨⟨(R u7 Z335 7),(R (R Z4935 u78 78) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1337,(R Z5606 u124 124),Z1337,Z1337⟩,⟨Z2310,(R Z6808 u28 28),Z2310,Z2310⟩,Z3854⟩,⟨⟨Z544,Z5195,Z544,Z544⟩,⟨(R Z1579 u29 29),Z5718,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u54 Z2567 54),(R Z7121 u88 88),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z4263⟩,⟨⟨Z758,(R Z5296 u124 124),Z758,Z758⟩,⟨Z1773,(R (R Z5830 u115 115) u124 124),Z1773,Z1773⟩,⟨(R (R Z3233 u61 61) u64 64),Z7660,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4564⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4811 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u54 Z1095 54),(R Z5447 u100 100),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2171,(R (R Z6494 u28 28) u88 88),Z2171,Z2171⟩,Z3616⟩,⟨⟨(R u1 Z402 1),(R (R Z4961 u78 78) u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1373,(R Z5632 u114 114),Z1373,Z1373⟩,⟨(R Z2347 u125 125),Z6885,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3886⟩,⟨⟨Z577,Z5218,Z577,Z577⟩,⟨Z1604,(R Z5748 u124 124),Z1604,Z1604⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7265,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4298⟩,⟨⟨(R Z806 u78 78),Z5341,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1893,(R Z5859 u114 114),Z1893,Z1893⟩,Z3355,(R Z4615 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4679 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R Z5367 u114 114),Z884,Z884⟩,⟨(R u104 Z1952 104),Z6030,(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3427⟩,⟨⟨Z269,Z4859,Z269,Z269⟩,⟨(R u71 Z1172 71),Z5481,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2238 u108 108),Z6714,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3713⟩,⟨⟨Z470,(R Z5008 u78 78),Z470,Z470⟩,⟨Z1432,(R Z5673 u100 100),Z1432,Z1432⟩,⟨Z2433,(R Z6936 u28 28),Z2433,Z2433⟩,(R Z4062 u78 78)⟩,⟨⟨Z657,(R Z5257 u100 100),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z5778 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2957 121),(R Z7437 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4462 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z4741 u78 78),Z35,Z35⟩,⟨(R u84 Z998 84),(R Z5388 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6158,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3500⟩,⟨⟨(R u71 Z321 71),(R Z4887 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5587 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2255 44),(R Z6754 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3780⟩,⟨⟨Z515,(R (R Z5030 u78 78) u114 114),Z515,Z515⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5694 u100 100) u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7019,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,(R Z4206 u100 100)⟩,⟨⟨(R u7 Z723 7),Z5278,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R (R Z5805 u114 114) u124 124),Z1735,Z1735⟩,⟨(R u121 Z3056 121),(R (R Z7578 u28 28) u88 88),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4787 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1058 93),(R (R Z5410 u115 115) u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2117 121),(R Z6362 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3566⟩,⟨⟨(R u7 Z340 7),(R Z4942 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z5612 u115 115),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6831 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3861⟩,⟨⟨Z548,Z5199,Z548,Z548⟩,⟨(R u93 Z1583 93),(R Z5723 u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2635 u52 52),Z7176,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4275⟩,⟨⟨Z772,(R Z5302 u114 114),Z772,Z772⟩,⟨Z1791,(R (R Z5838 u114 114) u115 115),Z1791,Z1791⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7733 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4571 u115 115)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4834,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5454,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2186 u108 108),(R (R Z6530 u88 88) u119 119),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3632⟩,⟨⟨(R u65 Z422 65),(R Z4983 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R (R Z5641 u114 114) u124 124),Z1379,Z1379⟩,⟨(R u126 Z2386 126),Z6889,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3986⟩,⟨⟨Z584,Z5236,Z584,Z584⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5755 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7300,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4322 u100 100)⟩,⟨⟨Z811,(R Z5346 u114 114),Z811,Z811⟩,⟨Z1900,(R Z5871 u124 124),Z1900,Z1900⟩,Z3373,Z4635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4691 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),Z5372,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1963 104),Z6050,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3445⟩,⟨⟨Z292,Z4864,Z292,Z292⟩,⟨(R Z1206 u56 56),(R Z5488 u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 Z2243 44),Z6723,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3735⟩,⟨⟨Z482,(R Z5013 u78 78),Z482,Z482⟩,⟨(R u93 Z1474 93),(R (R Z5678 u100 100) u124 124),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2438,(R Z6949 u28 28),Z2438,Z2438⟩,(R Z4082 u78 78)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5261,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5785,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7447 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4749 u78 78) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),Z5393,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6206,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3506⟩,⟨⟨(R u71 Z327 71),(R Z4921 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1288,(R (R Z5592 u100 100) u114 114),Z1288,Z1288⟩,⟨(R u44 Z2259 44),Z6761,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3805⟩,⟨⟨Z523,(R Z5038 u78 78),Z523,Z523⟩,⟨(R u126 Z1539 126),(R (R Z5703 u100 100) u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u104 Z2495 104),(R Z7058 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4223⟩,⟨⟨(R u71 Z739 71),Z5284,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,(R Z5812 u124 124),Z1756,Z1756⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7590 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4791,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,(R Z5417 u124 124),Z1072,Z1072⟩,⟨(R u121 Z2125 121),(R Z6398 u119 119),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3575⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4948 u78 78),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1361,Z5617,Z1361,Z1361⟩,⟨Z2332,(R Z6845 u28 28),Z2332,Z2332⟩,Z3866⟩,⟨⟨(R u44 Z555 44),Z5204,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1589,(R Z5732 u114 114),Z1589,Z1589⟩,⟨Z2735,Z7208,Z2735,Z2735⟩,Z4285⟩,⟨⟨Z780,Z5309,Z780,Z780⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5843 u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z3321,(R Z7751 u28 28),Z3321,Z3321⟩,(R Z4583 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z4840 u100 100),Z194,Z194⟩,⟨Z1129,(R Z5459 u115 115),Z1129,Z1129⟩,⟨(R u44 Z2191 44),(R Z6558 u28 28),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3642⟩,⟨⟨(R u65 Z430 65),(R (R Z4989 u78 78) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R Z5654 u100 100),Z1389,Z1389⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,Z4012⟩,⟨⟨(R Z596 u108 108),(R Z5241 u114 114),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1638,Z5761,Z1638,Z1638⟩,⟨(R Z2848 u56 56),(R Z7322 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4348 u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z5352 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1909,Z5966,Z1909,Z1909⟩,Z3384,(R Z4649 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24907 ok24907)
